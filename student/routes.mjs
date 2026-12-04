// The renderer only receives public card IDs, never the strings used to compile them.
export function choiceKey(value) {
  let hash = 2166136261;
  for (let i=0; i<value.length; i++) hash=Math.imul(hash^value.charCodeAt(i),16777619);
  return (hash>>>0).toString(36);
}

export function numberText(value) {
  return String(value).trim().replace(/[０-９]/gu,c=>String.fromCharCode(c.charCodeAt(0)-0xfee0))
    .replaceAll('，',',').replaceAll('−','-').replaceAll('－','-').replaceAll('／','/').replaceAll('．','.');
}

export function numericInput(value, kind) {
  const text=numberText(value);
  if(kind==='columns')return /^\d{1,8},\d{1,8}$/u.test(text)?'('+text+')':null;
  if(kind==='digits')return /^\d{1,8}$/u.test(text)?'['+[...text].join(',')+']':null;
  if (!kind || !/^-?\d{1,8}(?:\.\d{1,8}|\/[1-9]\d{0,7})?$/u.test(text)) return null;
  if (kind==='whole' && !/^\d+$/u.test(text)) return null;
  if (kind==='signed' && !/^-?\d+$/u.test(text)) return null;
  if (kind==='fraction') {
    if (!/^\d+\/[1-9]\d*$/u.test(text)) return null;
    return '('+text.replace('/',',')+')';
  }
  return text;
}

const positionFields={
  'pm-01-33':{'move-1':['捆数','散笔支数'],'move-2':['箱数','箱外的捆数'],'move-3':['交接单上的数字']},
  'pm-01-34':{'move-2':['标准数牌'],'move-3':['原来表示的量','擦零后表示的量']},
  'pm-01-35':{'move-2':['标准数牌']},
  'pm-01-30':{'move-1':['百的份数','十的份数'],'move-2':['十的份数','一的份数']},
  'pm-01-31':{'move-2':['标准数牌'],'move-3':['零的数牌']},
  'pm-11-13':{'move-1':['五的份数','一的份数'],'move-2':['五进制的差'],'move-3':['五进制的和']}
};

export function entryFields(id, move) {
  return positionFields[id]?.[move];
}

export function inputKind(block, levelId) {
  const fields=entryFields(levelId,block.id);
  if(fields)return fields.length===2?'columns':'digits';
  const m=/^pm_(?:step|finish)\s+\S+\s*:\s*(Nat × Nat|Nat|Int|Rat)\s+where /u.exec(block.code);
  if (!m) return null;
  if (m[1]==='Nat × Nat') {
    return block.args?.every(a=>/^\d+\/\d+$/u.test(a.label)) ? 'fraction' : null;
  }
  return {Nat:'whole',Int:'signed',Rat:'number'}[m[1]];
}

// Introductions, mechanical branch splitting and internal variable naming need no child action.
function isSetup(code) {
  return code.trim().split(/\s*;\s*/u).every(part=>
    /^(?:intro|rintro|rename_i)\s+[^;]+$/u.test(part) ||
    part==='constructor' || /^refine ⟨\?_(?:,\s*\?_)+⟩$/u.test(part));
}

export function makePlans(level, builtInStep) {
  const byLine=new Map();
  for (const b of level.blocks) {
    for (const arg of b.args||[{value:''}]) {
      const line=builtInStep(b,arg.value)?.text;
      if (!line) throw Error('Invalid course action '+level.id);
      if (!byLine.has(line)) byLine.set(line,[]);
      byLine.get(line).push(b);
    }
  }
  const names=(level.readings||[]).filter(r=>r.title.startsWith('解法 · '));
  const solutions=level.fixtures.valid;
  const unique=new Map();
  for (const [i,proof] of solutions.entries()) {
    const actions=proof.split('\n').map((line,k)=>{
      const entries=byLine.get(line)||[];
      const preferred=entries.find(b=>b.id==='method-'+(i+1)+'-'+(k+1)) ||
        entries.find(b=>b.id==='move-'+(k+1)||b.id==='reason-'+(k+1)) || entries[0];
      if (!preferred) throw Error('Missing classroom card '+level.id);
      return preferred;
    });
    const signature=JSON.stringify(actions.map(b=>b.id));
    if (unique.has(signature)) continue;
    const note=i===0?names[0]:names.at(i-solutions.length);
    const turns=[];
    let before=[];
    for (const b of actions) {
      if (!b.args && isSetup(b.code)) { before.push(b.id); continue; }
      turns.push({id:b.id,before}); before=[];
    }
    if (!turns.length) turns.push({id:before.pop(),before:before.splice(0)});
    unique.set(signature,{name:note?.title.slice('解法 · '.length)||'我的做法',
      tip:note?.body||'',turns,tail:before});
  }
  return [...unique.values()];
}

export function remainingTurns(ids, actions) {
  const remaining=ids.map((id,i)=>({id,i}));
  for (const action of actions) {
    const at=remaining.findIndex(t=>t.id===action.id);
    if (at>=0) remaining.splice(at,1);
  }
  return remaining;
}

// Add only structural operations for the current turn. All mathematical choices
// come from the child. Selecting a different valid card is still checked by Lean.
export function expandTrail(level, plan, actions, builtInStep) {
  const blocks=new Map(level.blocks.map(b=>[b.id,b]));
  const remaining=plan.turns.map((turn,i)=>({id:turn.id,i}));
  const prepared=new Set(), lines=[];
  const insert=ids=>{ for(const id of ids) lines.push(builtInStep(blocks.get(id),'').text); };
  for (const action of actions) {
    const b=blocks.get(action.id);
    if (!b || (!b.args && isSetup(b.code) && !plan.turns.some(t=>t.id===b.id))) return null;
    const current=remaining[0]?.i;
    if (current!==undefined && !prepared.has(current)) {
      insert(plan.turns[current].before);
      prepared.add(current);
    }
    let arg='';
    const free=Object.hasOwn(action,'number');
    if (free) {
      arg=numericInput(action.number,inputKind(b,level.id));
      if (arg===null) return null;
    } else if (b.args) {
      arg=b.args.find(o=>choiceKey(o.value)===action.choice)?.value;
      if (arg===undefined) return null;
    } else if (action.choice!==undefined) return null;
    const step=builtInStep(b,arg,free);
    if (!step) return null;
    lines.push(step.text);
    const at=remaining.findIndex(t=>t.id===b.id);
    if(at>=0) remaining.splice(at,1);
    if(!remaining.length && at>=0) insert(plan.tail);
  }
  return lines;
}
