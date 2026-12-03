import {firstUnit} from './first-unit.mjs';
import {makePlans, inputKind, entryFields, choiceKey} from '../student/routes.mjs';

// Only these classroom fields are serialized. The proof engine has its own data
// path; declarations, hypotheses, diagnostics, proof bodies and option values
// cannot become fallback display text in the student application.
const blocked=/⊢|:=|\?m\.|\b(?:Lean|PMath|Nat|Rat|Fin|List|Prop|theorem|brickChallenge|pm_(?:step|finish|rewrite)|rfl|omega|grind|intro|refine|exact|tactic|unsolved goals|case\s+\w+|Type mismatch)\b|证明状态|策略箱|工作区/u;

function classroomText(text, where) {
  const s=String(text||'').replace(/\[([^\]]+)\]\(https?:\/\/[^)]+\)/gu,'')
    .replaceAll('**','').replaceAll(';','；').trim();
  if(blocked.test(s)) throw Error('Review student wording: '+where+' '+s.slice(0,120));
  return s;
}

// Use a symbol only when the problem already introduces it. Otherwise name
// the quantity in the picture or word problem so a pupil can read it aloud.
const namesByLevel={
  'pm-02-17':{a:'小卡原数',b:'大卡原数'},
  'pm-04-4':{u:'第一个个位数',v:'第二个个位数'},
  'pm-04-12':{u:'第一个数位',v:'第二个数位'},
  'pm-06-4':{a:'每排件数',t:'十位数',u:'个位数'},
  'pm-07-6':{p:'P'},'pm-07-7':{q:'原商',v:'落下一位后待分的数'},
  'pm-07-12':{u:'散珠数'},'pm-07-14':{q:'甲的盒数',r:'甲的散珠数',a:'乙的盒数',b:'乙的散珠数'},
  'pm-07-17':{u:'第一串的个位',v:'第二串的个位'},
  'pm-13-6':{a:'原分子',b:'原分母'},'pm-15-11':{x:'第一张分数牌的值',y:'第二张分数牌的值'},
  'pm-18-17':{x:'总长',d:'每段长'},'pm-21-4':{a:'甲的长度',b:'乙的长度'},
  'pm-23-24':{s:'小袋数',b:'大袋数'},'pm-23-29':{c:'鸡数',r:'兔数'},
  'pm-23-11':{c:'甲方案鸡数',r:'甲方案兔数',d:'乙方案鸡数',s:'乙方案兔数'},
  'pm-26-5':{x:'第一个输入',y:'第二个输入'},'pm-28-4':{a:'第一条的有向长度',b:'第二条的有向长度'},
  'pm-32-15':{h:'百位数',t:'十位数',u:'个位数'},'pm-35-9':{a:'第一张的数',b:'第二张的数'},
  'pm-36-52':{a:'第一个数',b:'第二个数'},'pm-39-11':{a:'第一个原数',b:'第二个原数'},
  'pm-40-28':{m:'ᵐ'},'pm-40-29':{b:'底数'},'pm-41-10':{r:'第一次的余数',s:'第二次的余数'},
  'pm-42-2':{k:'ᵏ'}
};

function simpleRelation(text, names) {
  if(!text || !/[=<>≤≥≠∣]/u.test(text) || !/^[a-zA-Z0-9 +*/%()^.,<>=≤≥≠∣−-]+$/u.test(text) || /[A-Za-z]{2}|[\[\]{},%]/u.test(text)) return '';
  if((text.match(/[A-Za-z]/gu)||[]).some(v=>!names.has(v)))return '';
  return text.replace(/[A-Za-z]/gu,v=>names.get(v)).replace(/\^([ᵐᵏ])/gu,'$1').replaceAll('^2','²').replaceAll('^3','³').replaceAll('*',' × ')
    .replaceAll('=',' ＝ ').replaceAll('+',' ＋ ').replaceAll('-',' − ').replaceAll('∣',' 整除 ')
    .replace(/\s+/gu,' ').trim();
}

function publicNote(reading, where) {
  const body=classroomText(reading.body,where);
  const parts=body.split(/```/u).map((part,i)=>({type:i%2?'diagram':'text',text:part.trim()})).filter(p=>p.text);
  return {title:classroomText(reading.title,where),parts};
}

export function studentCatalog(levels, builtInStep) {
  const units=[], unitMap=new Map(), notes=[], noteIndex=new Map();
  const lessons=levels.map((l,index)=>{
    const clean=s=>classroomText(s,l.id);
    let unit=unitMap.get(l.worldId);
    if(unit===undefined) {
      unit=units.length; unitMap.set(l.worldId,unit);
      units.push({title:clean(l.worldTitle||l.world),group:clean(l.worldGroup)});
    }
    const match=/^第 (\d+[A-Z]?) 关 · (.+)$/u.exec(l.title);
    if(!match) throw Error('Missing school lesson number: '+l.id);
    const symbols=l.intro.match(/(?<![a-zA-Z])[a-zA-Z](?![a-zA-Z])/gu)||[];
    const names=new Map([...symbols.map(v=>[v,v]),...Object.entries(namesByLevel[l.id]||{})]);
    const plans=makePlans(l,builtInStep);
    const visible=new Set([...plans.flatMap(p=>p.turns.map(t=>t.id)),...l.blocks.filter(b=>b.id==='other').map(b=>b.id)]);
    const moves=l.blocks.filter(b=>visible.has(b.id)).map(b=>{
      const options=(b.args||[]).map(a=>({key:choiceKey(a.value),label:clean(a.label).replace(/^-\s*(?=\d)/u,'−')}));
      if(new Set(options.map(a=>a.key)).size!==options.length) throw Error('Duplicate option '+l.id);
      // A short, familiar equation makes a useful notebook entry. Only simple
      // school notation passes; all other steps retain their authored Chinese label.
      const equation=b.id==='other'?'':simpleRelation(/^have\s+\S+\s*:\s*(.+?)\s*:=/u.exec(b.code)?.[1],names);
      return {id:b.id,label:clean(b.label),options,input:inputKind(b,l.id),
        ...(entryFields(l.id,b.id)?{fields:entryFields(l.id,b.id)}:{}),...(equation?{equation}:{})};
    });
    const books=[];
    for(const reading of l.readings||[]) {
      if(reading.lang!=='zh'||reading.title.startsWith('解法 · ')) continue;
      const note=publicNote(reading,l.id);
      const key=JSON.stringify(note);
      if(!noteIndex.has(key)){noteIndex.set(key,notes.length);notes.push(note);}
      books.push(noteIndex.get(key));
    }
    const givens=(l.context||[]).flatMap(row=>{
      const split=row.indexOf(':');
      const relation=split>=0?simpleRelation(row.slice(split+1),names):''; return relation?[relation]:[];
    });
    return {id:l.id,unit,number:match[1],title:clean(match[2]),question:clean(l.intro),
      hint:clean(l.hints.find(h=>h.trigger==='help')?.text),
      correction:clean(l.hints.find(h=>h.trigger==='error')?.text),summary:clean(l.conclusion),
      givens,books,moves,routes:plans.map(p=>{
        // Preserve the mathematical meaning of opening a case or making an
        // assumption even when the child never touches its implementation.
        const leads=Object.fromEntries(p.turns.flatMap((t,i)=>{
          const words=t.before.map(id=>clean(l.blocks.find(b=>b.id===id).label));
          return words.length?[[i,words.join('。')+'。']]:[];
        }));
        return {name:clean(p.name),tip:clean(p.tip),turns:p.turns.map(t=>t.id),leads};
      })};
  });
  // The book's chapter-level worked example is also available in short practice
  // levels. Prefer the example most recently introduced in that chapter.
  for(const [i] of units.entries()) {
    const group=lessons.filter(l=>l.unit===i);
    const isExample=n=>notes[n].title.startsWith('概念与例题');
    let example=group.flatMap(l=>l.books).find(isExample);
    if(example===undefined) throw Error('Missing chapter example '+units[i].title);
    for(const l of group) {
      const own=l.books.find(isExample);
      if(own===undefined) l.books.push(example);
      else example=own;
    }
  }
  const available=new Set(lessons.map(l=>l.id));
  const ids=firstUnit.stages.flatMap(stage=>stage.ids);
  if(new Set(ids).size!==ids.length || ids.some(id=>!available.has(id))) {
    throw Error('第一单元含重复或不存在的关卡');
  }
  return {units,notes,lessons,firstUnit};
}
