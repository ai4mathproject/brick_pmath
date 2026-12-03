import assert from 'node:assert/strict';
import {createNodeChecker} from './dist/scripts/lean-node.mjs';
import {makeProofChecker} from './dist/proof.js';
import {levels} from './dist/course/levels.js';
import {buildCatalog} from './dist/ui/catalog.js';
import {builtInStep, serializeSteps, restoreDraft} from './dist/ui/model.js';
import {courseMapData} from './dist/ui/world-map.js';

const catalog = buildCatalog(levels);
const map = courseMapData({catalog, levels, drafts:new Map(), lastVisits:new Map(), index:0});
assert.equal(map.worlds.length,42);
assert.equal(map.total,levels.length);
assert.ok(levels.length>0,'课程应至少有一个可玩的关卡');
assert.equal(new Set(levels.map(level=>level.id)).size,levels.length);
const counts = {
  levels:0, referenceSolutions:0, workedRoutes:0, intermediateStates:0,
  rejectedMoves:0, authoredMistakes:0, progressMigrations:0
};
const checker = await createNodeChecker();
const check = makeProofChecker(checker.check);

function optionsFor(block) {
  return (block.args || [{value:''}]).map(choice => {
    const step = builtInStep(block,choice.value);
    assert.ok(step,block.id + ' 空积木');
    return step;
  });
}

function verifyPrintedNumbers() {
  let main = 0, extension = 0;
  for (const level of levels) {
    const label = /^第 (\d+)([A-Z]?) 关 · /u.exec(level.title);
    assert.ok(label,level.id+' 缺少题号');
    if (label[2]) {
      assert.equal(Number(label[1]),main,level.id+' 补充关应紧跟基础题');
      assert.equal(label[2],String.fromCharCode(65+extension++),level.id+' 补充题号');
    } else {
      assert.equal(Number(label[1]),++main,level.id+' 基础题号');
      extension=0;
    }
  }
}

async function verifyLevel(level) {
  assert.ok(level.intro && level.conclusion && level.upstreamTitle && level.hints.length>=2);
  assert.ok(level.fixtures.valid.length && level.fixtures.invalid.length);
  const outcomeCache = new Map();
  async function outcome(lines) {
    const body = lines.join('\n');
    if (!outcomeCache.has(body)) {
      outcomeCache.set(body,await check(level,body,undefined,{steps:lines}));
    }
    return outcomeCache.get(body);
  }

  const reference = level.fixtures.valid[0].split('\n');
  const byText = new Map(level.blocks.flatMap(optionsFor).map(s=>[s.text,s]));
  const stages = reference.map((line,i) => {
    const block = level.blocks.find(b=>b.id==='reason-'+(i+1) || b.id==='move-'+(i+1));
    assert.ok(block && optionsFor(block).some(s=>s.text===line),level.id+' 第 '+(i+1)+' 步缺对应积木');
    return block;
  });

  // Inspect the real palette at each reachable choice in the guided route.
  // A different correct denominator or an equivalent expression must still have
  // a complete route through later menus.
  const completed = new Set();
  async function explore(lines, stages) {
    const block=stages[lines.length];
    let hasContinuation=false;
    for (const step of optionsFor(block)) {
      const next=[...lines,step.text];
      const result=await outcome(next);
      if (result.ok) {
        assert.equal(next.length,stages.length,level.id+' 提前关闭目标');
        completed.add(next.join('\n'));
        hasContinuation=true;
      } else if (result.incomplete) {
        assert.ok(result.goalStates?.length && next.length<stages.length,level.id+' 最后仍有目标');
        counts.intermediateStates++;
        assert.ok(await explore(next, stages),level.id+' 合法选择没有后续积木：'+next.join('\n'));
        hasContinuation=true;
      } else {
        const errors=result.diagnostics.filter(d=>d.severity==='error');
        assert.ok(errors.length,level.id+' 没有获得数学诊断');
        // Every menu value in its proper turn has valid syntax and in-scope names.
        assert.ok(!errors.some(d=>/unexpected token|Unknown identifier|unknown identifier|unknown constant/i.test(d.message)),
          level.id+' 菜单参数不能解析：'+JSON.stringify(errors));
        counts.rejectedMoves++;
      }
    }
    return hasContinuation;
  }
  const paths = new Map([[JSON.stringify(stages.map(b=>b.id)),stages]]);
  const blocksById = new Map(level.blocks.map(block=>[block.id,block]));
  for (const proof of level.fixtures.valid.slice(1)) {
    const lines = proof.split('\n');
    if (lines.length===stages.length && lines.every((line,i)=>optionsFor(stages[i]).some(s=>s.text===line))) continue;
    const route = lines.map(line=>{
      const step=byText.get(line);
      assert.ok(step,level.id+' 备选方法缺少工具箱动作：'+line);
      return blocksById.get(step.id);
    });
    paths.set(JSON.stringify(route.map(b=>b.id)),route);
  }
  for (const route of paths.values()) {
    assert.ok(await explore([],route),level.id+' 没有可通关路径');
  }
  for (const solution of level.fixtures.valid) {
    const cards = solution.split('\n').map(line=>byText.get(line));
    assert.ok(cards.every(Boolean) && serializeSteps(cards)===solution,level.id+' 工具箱缺少参考路径');
    assert.ok(completed.has(solution),level.id+' 参考解未通过：'+solution);
    counts.referenceSolutions++;
  }

  for (const mistake of level.fixtures.invalid) {
    const lines=mistake.split('\n');
    assert.ok(lines.every(line=>byText.has(line)),level.id+' 错例的操作不在工具箱内');
    const result=await outcome(lines);
    assert.ok(!result.ok && !result.incomplete && result.diagnostics.some(d=>d.severity==='error'),
      level.id+' 错误动作没有在当步被拒绝：'+mistake+' '+JSON.stringify(result));
    counts.authoredMistakes++;
  }
  for (const [old,updated] of Object.entries(level.completedDraftUpdates||{})) {
    assert.equal(updated,level.fixtures.valid[0]);
    const migrated=restoreDraft({source:old,passed:true},level);
    assert.ok(migrated.passed && migrated.source===updated,level.id+' 已通关记录');
    assert.equal(restoreDraft({source:old,passed:false},level).source,old,level.id+' 自写草稿');
    counts.progressMigrations++;
  }
  counts.levels++;
  counts.workedRoutes+=completed.size;
}

try {
  verifyPrintedNumbers();
  for (const [i,level] of levels.entries()) {
    await verifyLevel(level);
    if (level.worldId!==levels[i+1]?.worldId) console.log('通过',level.worldTitle,counts.levels);
  }
  console.log(JSON.stringify(counts));
} finally {
  await checker.dispose();
}
