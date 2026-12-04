import test from 'node:test';
import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {parseHTML} from 'linkedom';
import {levels} from '../dist/course/levels.js';
import {builtInStep} from '../dist/ui/model.js';
import {choiceKey,makePlans,expandTrail,numericInput} from '../dist/student/routes.mjs';
import {mountSchool} from '../dist/student/app.mjs';
import {createJudge} from '../dist/student/judge.mjs';
import {createNodeChecker} from '../dist/scripts/lean-node.mjs';

const artifact=path=>readFile(new URL('../dist/'+path,import.meta.url),'utf8');
const catalog=JSON.parse(await artifact('student/lessons.json'));
const get=id=>catalog.lessons.find(l=>l.id===id);
const forbidden=/⊢|:=|\?m\.|\b(?:Lean|Nat|Rat|theorem|axiom|PMath|sorry|rfl|simp|omega|intro|exact|refine|tactic|proof state|unsolved goals|Type mismatch)\b|证明状态|证明编辑器|代码模式|策略箱|工作区/iu;
const key='brick_pmath.student.v1', oldKey='lean4bricks.brick_pmath.v1';
function storage(values={}) {
  const v={...values};
  return {getItem:k=>v[k]??null,setItem:(k,s)=>{v[k]=String(s);}};
}
function routeFor(level,proof) {
  const lines=proof.split('\n');
  for(const [index,plan] of makePlans(level,builtInStep).entries()) {
    const actions=[];let cursor=0;
    for(const turn of plan.turns) {
      cursor+=turn.before.length;
      const text=lines[cursor++], b=level.blocks.find(b=>b.id===turn.id);
      const choice=(b.args??[{value:''}]).find(a=>builtInStep(b,a.value)?.text===text);
      if(!choice)break;
      actions.push({id:b.id,...(b.args?{choice:choiceKey(choice.value)}:{})});
    }
    if(actions.length===plan.turns.length && expandTrail(level,plan,actions,builtInStep)?.join('\n')===proof)
      return {index,actions};
  }
  assert.fail('Missing child route for '+level.id);
}

test('student document and public data contain only classroom content',async()=>{
  const html=await artifact('index.html'),studio=await artifact('studio.html');
  assert.match(html,/student\/start\.mjs/u);
  assert.doesNotMatch(html,/main\.js|ui\/game|textarea/u);
  assert.doesNotMatch(html,forbidden);assert.match(studio,/main\.js/u);
  assert.equal(catalog.lessons.length,577);assert.equal(catalog.units.length,42);
  assert.deepEqual(Object.keys(catalog).sort(),['firstUnit','lessons','notes','units']);
  assert.doesNotMatch(JSON.stringify(catalog),forbidden);
  assert.doesNotMatch(JSON.stringify(catalog),/"(?:code|goalStates|theoremHeader|diagnostics|prelude|fixtures|statement|context|source|argument|value)":/u);
  assert.equal(catalog.lessons.filter(l=>l.routes.length>1).length,8);
  const units=get('pm-07-17').moves.find(m=>m.id==='reason-1').equation;
  assert.match(units,/第一串的个位.+第二串的个位/u);
  assert.ok(get('pm-23-24').givens.includes('2 × 小袋数 ＋ 3 × 大袋数 ＝ 12'));
  assert.ok(catalog.lessons.every(l=>!l.moves.find(m=>m.id==='other')?.equation));
  for(const l of catalog.lessons) {
    assert.ok(l.question&&l.summary&&l.hint&&l.correction&&l.books.some(i=>catalog.notes[i].title.startsWith('概念与例题')),l.id);
    for(const r of l.routes)assert.ok(r.turns.length && r.turns.every(id=>l.moves.some(m=>m.id===id)),l.id);
  }
});

test('all published mathematical solutions round-trip through child actions and hidden setup',()=>{
  let total=0;
  for(const l of levels) for(const proof of l.fixtures.valid) {
    const {index,actions}=routeFor(l,proof);
    assert.equal(actions.length,get(l.id).routes[index].turns.length);
    const raw=new Map(l.blocks.map(b=>[b.id,b]));
    assert.ok(actions.every(a=>!raw.get(a.id).code.split(/\s*;\s*/u).every(part=>
      /^(?:(?:intro|rintro|rename_i)\s+.+|constructor|refine ⟨\?_(?:,\s*\?_)+⟩)$/u.test(part))),l.id);
    total++;
  }
  assert.equal(total,598);
  assert.equal(numericInput('1/3','fraction'),'(1,3)');assert.equal(numericInput('exact 1','whole'),null);
});

async function mount(id,extra={}) {
  const {document}=parseHTML('<html><body><main></main></body></html>');
  const root=document.querySelector('main');let current=id,back;
  const env={storage:storage(),readLevel:()=>current,writeLevel:value=>{current=value;},onBack:fn=>{back=fn;},...extra};
  const controls=await mountSchool(root,catalog,env);
  const find=(selector,text)=>[...root.querySelectorAll(selector)].find(b=>b.textContent===text);
  return {root,env,controls,find,document,backTo:async value=>{current=value;await back();}};
}
const action=(id,move,label)=>({id:move,choice:get(id).moves.find(m=>m.id===move).options.find(o=>o.label===label).key});
const beadId='pm-01-1';
async function waitFor(fn) {
  for(let i=0;i<3000;i++){if(fn())return;await new Promise(r=>setTimeout(r,10));}
  assert.fail('Expected interaction did not finish');
}
const settled=root=>!root.querySelector('.answer:disabled')&&!root.textContent.includes('正在核对这一步');

test('real checker drives the ten-frame, fraction strips, methods and saved notebook',{timeout:180000},async()=>{
  const checker=await createNodeChecker();
  const judge=createJudge(checker.check,checker.dispose);
  try {
    const store=storage({[oldKey]:JSON.stringify({brickDisplay:'code',drafts:{'pm-01-2':{passed:true,source:'secret ⊢ Nat'},[beadId]:{source:'secret ⊢ Nat'}}})});
    const h=await mount(beadId,{storage:store,assess:judge.assess,importLegacy:judge.importLegacy});
    assert.equal(h.root.querySelectorAll('.ten-frame .bead').length,9);
    assert.equal(h.root.querySelectorAll('.ten-frame .empty').length,1);
    assert.equal(h.root.querySelectorAll('textarea, [contenteditable], pre').length,0);
    assert.match(h.root.textContent,/已过 1 关/u);assert.doesNotMatch(h.root.textContent,/secret/u);
    h.find('.answer','9').click();
    await waitFor(()=>h.root.querySelector('.message.try'));
    assert.equal(h.root.querySelectorAll('.receipt li').length,0);
    assert.equal(h.root.querySelectorAll('.ten-frame .bead').length,9);
    assert.match(h.root.querySelector('.message').textContent,/空位/u);
    h.root.querySelector('.ten-frame button').click();
    await waitFor(()=>h.root.querySelectorAll('.receipt li').length===1);
    assert.equal(h.root.querySelectorAll('.ten-frame .bead').length,10);
    assert.match(h.root.querySelector('.choice-panel h2').textContent,/一共有几颗/u);
    h.find('.answer','10').click();
    await waitFor(()=>h.root.querySelector('.finished'));
    assert.match(h.root.querySelector('.receipt').textContent,/9 ＋ 1 ＝ 10/u);
    assert.match(h.root.textContent,/已过 2 关/u);
    h.find('button','撤销上一步').click();
    assert.ok(!h.root.querySelector('.finished'));assert.equal(h.root.querySelectorAll('.receipt li').length,1);
    const again=await mount(beadId,{storage:store,assess:judge.assess});
    assert.equal(again.root.querySelectorAll('.receipt li').length,1);
    assert.doesNotMatch(again.root.innerHTML,forbidden);
    // Switch from an old studio save without exposing raw declarations or removing its original.
    const first=levels.find(l=>l.id===beadId);
    const migrated=await mount(beadId,{assess:judge.assess,importLegacy:judge.importLegacy,storage:storage({[oldKey]:
      JSON.stringify({drafts:{[beadId]:{source:first.fixtures.valid[0],passed:true,mode:'code'}}})})});
    assert.ok(migrated.root.querySelector('.finished'));assert.doesNotMatch(migrated.root.innerHTML,forbidden);
    await h.controls.open('pm-14-1');
    await h.controls.play({id:'move-1',number:'18'});
    assert.equal(h.root.querySelector('.ribbon').children.length,18);
    await h.controls.play({id:'move-2',number:'6'});await h.controls.play({id:'move-3',number:'3'});
    await h.controls.play({id:'move-4',number:'1/2'});assert.ok(h.root.querySelector('.finished'));
    const chicken=levels.find(l=>l.id==='pm-23-29'), c=get(chicken.id);
    await h.controls.open(chicken.id);
    assert.equal(h.root.querySelectorAll('.method').length,3);
    assert.doesNotMatch(h.root.querySelector('.question').textContent,/7 只鸡|5 只兔/u);
    for(const [i,proof] of chicken.fixtures.valid.entries()) {
      const path=routeFor(chicken,proof);assert.equal(path.index,i);
      await h.controls.method(i);assert.match(h.root.textContent,new RegExp(c.routes[i].name));
      if(i===0){await h.controls.play({id:'other'});assert.ok(h.root.querySelector('.message.try'));}
      for(const act of path.actions) {
        assert.ok(h.root.querySelectorAll('.answer').length);
        await h.controls.play(act);assert.doesNotMatch(h.root.innerHTML,forbidden);
      }
      assert.ok(h.root.querySelector('.finished'));assert.match(h.root.querySelector('.receipt').textContent,/鸡|兔/u);
      h.controls.chooseMethod();
    }
    await h.controls.method(0);assert.ok(h.root.querySelector('.finished'));
    await h.backTo('pm-03-2');
    const before=h.root.querySelector('.columns');assert.ok(before);
    await h.controls.play(action('pm-03-2','move-1','10'));await h.controls.play(action('pm-03-2','move-2','0'));
    assert.match(h.root.querySelector('.columns .carry:nth-child(5)').textContent,/进 1/u);
    const option=get('pm-03-2').moves.find(m=>m.id==='move-3').options.find(o=>o.label.startsWith('原十位'));
    await h.controls.play({id:'move-3',choice:option.key});assert.ok(h.root.querySelector('.finished'));
    await h.backTo('pm-35-11');
    for(const [i,label] of ['147','21','0','21'].entries())await h.controls.play(action('pm-35-11','move-'+(i+1),label));
    assert.ok(h.root.querySelector('.finished'));assert.match(h.root.querySelector('.remainders').textContent,/147/u);
  } finally {await checker.dispose();}
});

test('map, hints, network retry, stale replies and hostile save text stay in the student interface',async()=>{
  let settle;
  const store=storage({[key]:JSON.stringify({current:beadId,drafts:{[beadId]:{route:0,paths:{0:[{id:'move-1',number:'<script> ⊢ Nat'}]}}}})});
  const h=await mount(beadId,{storage:store,assess:()=>new Promise(resolve=>{settle=resolve;})});
  h.find('button','给我提示').click();assert.match(h.root.querySelector('.hint').textContent,/第二排/u);
  h.find('button','看例子和讲解').click();assert.ok(h.root.querySelector('.readings details'));
  const pending=h.controls.play(action(beadId,'move-1','1'));assert.ok(h.root.querySelector('.answer:disabled'));
  await h.controls.open('pm-01-2');settle('complete');await pending;
  assert.equal(h.root.querySelectorAll('.receipt li').length,0);assert.ok(!h.root.querySelector('.finished'));
  h.find('button','选关').click();assert.equal(h.root.querySelectorAll('select option').length,43);
  h.controls.search('149A');assert.equal(h.root.querySelectorAll('.map-item').length,1);
  assert.match(h.root.querySelector('.map-item').textContent,/鸡兔同笼/u);
  h.controls.unit(41);assert.ok(h.root.querySelectorAll('.map-item').length);h.controls.closeMap();
  await h.controls.open(beadId);const bad=h.controls.play(action(beadId,'move-1','1'));
  settle({ok:false,diagnostics:['secret ⊢ Nat := by sorry']});await bad;
  assert.doesNotMatch(h.root.innerHTML,/secret|<script>|⊢|Nat/u);assert.ok(h.find('button','再试一次'));
  const retry=h.controls.retry();settle('more');await retry;assert.equal(h.root.querySelectorAll('.receipt li').length,1);
  await h.controls.play({id:'move-2',number:'by sorry'});assert.doesNotMatch(h.root.innerHTML,forbidden);
  assert.match(h.root.querySelector('.message').textContent,/写一个数/u);
  assert.ok(settled(h.root));
});


test('all authored routes can be played using the controls shown to students',{timeout:360000},async()=>{
  const {chickenStep}=await import('../dist/student/boards.mjs');
  const checker=await createNodeChecker();
  const judge=createJudge(checker.check,checker.dispose);
  let completed=0;
  try {
    for(const level of levels) {
      const lesson=get(level.id);
      for(const proof of level.fixtures.valid) {
        const path=routeFor(level,proof);
        assert.equal(await judge.assess(level.id,path.index,path.actions),'complete',level.id);
        let count=0;
        const h=await mount(level.id,{assess:async(id,route,actions)=>{
          assert.equal(id,level.id);assert.equal(route,path.index);
          assert.deepEqual(actions,path.actions.slice(0,++count),id);
          return count===path.actions.length?'complete':'more';
        }});
        if(lesson.routes.length>1)await h.controls.method(path.index);
        for(const act of path.actions) {
          const move=lesson.moves.find(m=>m.id===act.id);
          const label=move.options.find(o=>o.key===act.choice)?.label || chickenStep(lesson,move.id)?.[2] || move.label;
          const b=h.find('.answer',label);
          assert.ok(b && !b.disabled,level.id+' missing '+label);
          b.click();await new Promise(resolve=>setImmediate(resolve));
          assert.doesNotMatch(h.root.textContent,forbidden);
        }
        assert.ok(h.root.querySelector('.finished'),level.id);
        completed++;
      }
    }
    assert.equal(completed,598);
  } finally {await checker.dispose();}
});

test('different tabs retain completed levels and separate method drafts',async()=>{
  const shared=storage();
  const a=await mount('pm-01-1',{storage:shared,assess:async()=> 'complete'});
  const b=await mount('pm-01-2',{storage:shared,assess:async()=> 'complete'});
  await a.controls.play(action('pm-01-1','move-1','1'));
  await b.controls.play(action('pm-01-2','move-1','1'));
  assert.deepEqual(JSON.parse(shared.getItem(key)).passed.sort(),['pm-01-1','pm-01-2']);
  const left=await mount('pm-23-29',{storage:shared,assess:async()=> 'more'});
  const right=await mount('pm-23-29',{storage:shared,assess:async()=> 'more'});
  await left.controls.method(0);await right.controls.method(1);
  await left.controls.play({id:'reason-1'});await right.controls.play({id:'method-2-1'});
  const saved=JSON.parse(shared.getItem(key)).drafts['pm-23-29'];
  assert.deepEqual(saved.paths[0],[{id:'reason-1'}]);assert.deepEqual(saved.paths[1],[{id:'method-2-1'}]);
});

const pathIds=catalog.firstUnit.stages.flatMap(stage=>stage.ids);
const firstId='pm-01-33', regroupId='pm-01-30', finalId='pm-11-13';

test('unit and textbook have independent navigation and share unchanged lesson identities',async()=>{
  assert.deepEqual(catalog.firstUnit.stages.map(s=>s.ids.length),[4,4,7,6,5,3]);
  assert.deepEqual(pathIds.slice(0,5),[firstId,'pm-01-34','pm-01-18','pm-01-35',regroupId]);
  assert.equal(pathIds.length,29);
  assert.equal(new Set(pathIds).size,29);
  assert.ok(!pathIds.includes(beadId));
  const store=storage({[key]:JSON.stringify({current:beadId,passed:[beadId]})});
  const h=await mount(null,{storage:store});
  assert.equal(h.root.querySelector('h1').textContent,get(firstId).title);
  assert.match(h.root.querySelector('.crumb').textContent,/第 1 关（共 29 关）/u);
  assert.match(h.root.querySelector('.tally').textContent,/已过 1 关/u);
  assert.ok(!h.root.querySelector('.ten-frame'));
  h.controls.map();
  assert.equal(h.root.querySelectorAll('.stage-title').length,6);
  assert.equal(h.root.querySelectorAll('.map-item').length,29);
  assert.match(h.root.querySelector('.unit-progress').textContent,/0 \/ 29/u);
  h.controls.search('2');
  assert.equal(h.root.querySelectorAll('.map-item').length,1);
  assert.match(h.root.querySelector('.map-item').textContent,/507 中的零/u);
  h.controls.closeMap();
  await h.controls.open('pm-04-2',true,'book');
  assert.match(h.root.querySelector('.crumb').textContent,/教材第 36 关/u);
  h.find('button','下一关 →').click();
  assert.equal(h.root.querySelector('h1').textContent,get('pm-04-3').title);
  await h.controls.open('pm-04-2',true,'unit1');
  assert.match(h.root.querySelector('.crumb').textContent,/第 9 关/u);
  h.find('button','下一关 →').click();
  assert.equal(h.root.querySelector('h1').textContent,get('pm-04-4').title);
  const resume=await mount(null,{storage:store});
  assert.match(resume.root.querySelector('.crumb').textContent,/第 10 关/u);
  const old=await mount(beadId,{storage:store});
  assert.ok(old.root.querySelector('.ten-frame'));
  old.find('button','进入第一单元').click();
  assert.equal(old.root.querySelector('h1').textContent,get(firstId).title);
  const oldOpening=await mount(regroupId,{storage:store,readPath:()=> 'unit1'});
  assert.match(oldOpening.root.querySelector('.crumb').textContent,/第 5 关/u);
  oldOpening.find('button','先学十进制记数').click();
  assert.equal(oldOpening.root.querySelector('h1').textContent,get(firstId).title);
  const link=await mount(null,{storage:store,readPath:()=> 'unit1'});
  assert.match(link.root.querySelector('.crumb').textContent,/第 1 关/u);
});

test('pupils can construct and correct their own records and finish the complete unit with the real checker',{timeout:240000},async()=>{
  const checker=await createNodeChecker(),judge=createJudge(checker.check,checker.dispose);
  try {
    const store=storage();
    const h=await mount(null,{storage:store,assess:judge.assess});
    async function enter(values,accepted) {
      const form=h.root.querySelector('.place-entry');
      assert.ok(form,'entry form');
      const inputs=[...form.querySelectorAll('input')];
      assert.equal(inputs.length,values.length);
      const before=h.root.querySelectorAll('.receipt li').length;
      inputs.forEach((input,i)=>{input.value=values[i];});
      form.dispatchEvent(new h.document.defaultView.Event('submit',{bubbles:true,cancelable:true}));
      await waitFor(()=>accepted?h.root.querySelectorAll('.receipt li').length===before+1:
        h.root.querySelector('.message.try')&&!h.root.querySelector('.place-entry button:disabled'));
    }
    async function checkRegroup() {
      await enter(['4','10'],false);
      assert.match(h.root.querySelector('.message').textContent,/502/u);
      assert.deepEqual([...h.root.querySelectorAll('.place-entry input')].map(e=>e.value),['4','10']);
      assert.equal(h.root.querySelectorAll('.place-ledger tbody tr').length,2);
      await enter(['３','１０'],true);
      assert.equal(h.root.querySelectorAll('.place-ledger tbody tr').length,3);
      await enter(['10','12'],false);
      assert.match(h.root.querySelector('.message').textContent,/412/u);
      await enter(['9','12'],true);
      const resumed=await mount(regroupId,{storage:store,assess:judge.assess});
      assert.equal(resumed.root.querySelectorAll('.receipt li').length,2);
      await h.controls.play(action(regroupId,'move-3','已经拆给个位的一个十'));
      assert.ok(h.root.querySelector('.finished'));
    }
    for(const [i,id] of pathIds.entries()) {
      assert.equal(h.root.querySelector('h1').textContent,get(id).title,id);
      assert.ok(h.root.querySelector('.place-ledger'),id+' has a mathematical work surface');
      assert.match(h.root.querySelector('.crumb').textContent,new RegExp('第 '+(i+1)+' 关'));
      const raw=levels.find(l=>l.id===id), path=routeFor(raw,raw.fixtures.valid[0]);
      if(id===firstId) {
        assert.match(h.root.querySelector('.workmat').textContent,/箱数 × 100/u);
        assert.ok(!h.root.querySelector('math'));
        await enter(['23','16'],false);
        assert.match(h.root.querySelector('.message').textContent,/还可以再换一组/u);
        await enter(['23','6'],false);
        assert.match(h.root.querySelector('.message').textContent,/236/u);
        await enter(['24','6'],true);
        await enter(['1','14'],false);await enter(['2','4'],true);
        await enter(['642'],false);await enter(['246'],true);
        assert.match(h.root.querySelector('.receipt').textContent,/2 箱、4 捆和 6 支/u);
      } else if(id==='pm-01-34') {
        assert.match(h.root.querySelector('.workmat').textContent,/507 ＝ 5 × 100 ＋ 0 × 10 ＋ 7 × 1/u);
        await h.controls.play(action(id,'move-1','6×10 ＋ 8×1'));
        assert.ok(h.root.querySelector('.message.try'));
        await h.controls.play(path.actions[0]);await enter(['68'],false);await enter(['608'],true);
        await enter(['6','6'],false);await enter(['600','60'],true);
      } else if(id==='pm-01-35') {
        const formula=h.root.querySelector('math');
        assert.ok(formula);assert.equal(formula.querySelector('munderover').textContent,'∑i=0k');
        assert.equal(formula.querySelector('msub').textContent,'di');
        assert.equal(formula.querySelector('msup').textContent,'10i');
        assert.match(formula.getAttribute('aria-label'),/每一位/u);
        await h.controls.play(action(id,'move-1','3 × 2'));assert.ok(h.root.querySelector('.message.try'));
        await h.controls.play(path.actions[0]);await enter(['436'],false);await enter(['4306'],true);
        await h.controls.play({id:'other'});assert.ok(h.root.querySelector('.message.try'));
        await h.controls.play(path.actions.at(-1));
      } else if(id===regroupId) {
        assert.ok(!h.find('button','先学十进制记数'));
        await checkRegroup();
      } else if(id!==finalId) {
        for(const a of path.actions) {
          if(id==='pm-01-31'&&a.id==='move-2'){
            await enter(['0402'],false);await enter(['402'],true);
          } else if(id==='pm-01-31'&&a.id==='move-3') {
            await enter(['00'],false);await enter(['0'],true);
          } else await h.controls.play(a);
        }
      }
      if(id===finalId) {
        await enter(['5','7'],false);await enter(['4','7'],true);
        await enter(['118'],false);assert.match(h.root.querySelector('.message').textContent,/每一位|0、1、2、3、4/u);
        await enter(['113'],true);await enter(['302'],true);
      }
      assert.ok(h.root.querySelector('.finished'),id);
      assert.doesNotMatch(h.root.innerHTML,forbidden);
      if(i+1<pathIds.length)h.find('button','去下一关 →').click();
    }
    h.find('button','查看本单元进度').click();
    assert.match(h.root.querySelector('.unit-progress').textContent,/29 \/ 29/u);
    assert.equal(h.root.querySelectorAll('.map-item .flag').length,29);
  } finally {await checker.dispose();}
});

test('the deployed entry encodes the active unit in navigation and handles Back',async()=>{
  const {document}=parseHTML('<html><body><main id="school"></main></body></html>');
  const root=document.querySelector('main');
  const location={href:'https://example.test/brick_pmath/?path=unit1'};
  let previous=null,back;
  const win={location,localStorage:storage(),addEventListener(type,fn){if(type==='popstate')back=fn;},
    history:{state:null,replaceState(state,title,url){location.href=url.href;},
      pushState(state,title,url){previous=location.href;location.href=url.href;}}};
  const saved={document:globalThis.document,window:globalThis.window,fetch:globalThis.fetch};
  try {
    globalThis.document=document;globalThis.window=win;
    globalThis.fetch=async url=>{
      assert.ok(String(url).endsWith('/student/lessons.json'));
      return new Response(JSON.stringify(catalog),{headers:{'Content-Type':'application/json'}});
    };
    await import('../dist/student/start.mjs?unit-entry-test');
    await waitFor(()=>root.querySelector('.place-entry'));
    assert.equal(new URL(location.href).searchParams.get('level'),firstId);
    [...root.querySelectorAll('button')].find(b=>b.textContent==='下一关 →').click();
    assert.equal(new URL(location.href).searchParams.get('level'),'pm-01-34');
    assert.equal(new URL(location.href).searchParams.get('path'),'unit1');
    location.href=previous;await back();
    assert.equal(root.querySelector('h1').textContent,get(firstId).title);
  } finally {
    for(const [name,value] of Object.entries(saved)){
      if(value===undefined)delete globalThis[name];else globalThis[name]=value;
    }
  }
});
