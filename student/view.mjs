import {numberText, remainingTurns} from './routes.mjs';
import {workboard, copyFor, chickenStep} from './boards.mjs';

function el(doc,tag,cls,content) {
  const n=doc.createElement(tag);
  if(cls) n.className=cls;
  if(content!==undefined) n.textContent=content;
  return n;
}
function button(doc,text,fn,cls,disabled=false) {
  const b=el(doc,'button',cls,text);b.type='button';b.disabled=disabled;
  b.addEventListener('click',fn);return b;
}
function panelTitle(doc,txt) {return el(doc,'h2','small-title',txt);}
function noteFor(l,move,action) {
  if(l.id==='pm-23-29') return chickenStep(l,move.id)?.[1]||move.label;
  const custom=copyFor(l,move.id)?.[1];
  if(custom) return custom;
  const value=action.number??move.options.find(o=>o.key===action.choice)?.label;
  return value!==undefined?move.label+' → '+value:move.label+(move.equation?'　'+move.equation:'');
}
function header(doc,state,passed,controls) {
  const head=el(doc,'header','mast');
  const word=el(doc,'div','brand'), logo=el(doc,'span','logo');
  logo.setAttribute('aria-hidden','true');for(let i=0;i<4;i++)logo.append(el(doc,'i'));
  word.append(logo,el(doc,'b','','数学积木'));
  const nav=el(doc,'div','top-tools');
  nav.append(el(doc,'span','tally','已过 '+passed.size+' 关'),
    button(doc,state.board==='map'?'回到题目':'选关',state.board==='map'?controls.closeMap:controls.map,'plain map-link'));
  head.append(word,nav);return head;
}
function mapView(doc,catalog,s,passed,c) {
  const wrapper=el(doc,'div','map-page');
  wrapper.append(el(doc,'h1','','选一关'));
  const filter=el(doc,'div','map-filter'), select=el(doc,'select');
  const inUnit=s.mapUnit==='unit1';
  select.setAttribute('aria-label','选择学习单元或教材章节');
  const unitOption=el(doc,'option','','第一单元 · '+catalog.firstUnit.title);
  unitOption.value='unit1';unitOption.selected=inUnit;select.append(unitOption);
  catalog.units.forEach((u,i)=>{const opt=el(doc,'option','',u.title);opt.value=i;if(s.mapUnit===i)opt.selected=true;select.append(opt);});
  select.addEventListener('change',()=>c.unit(select.value==='unit1'?'unit1':Number(select.value)));
  filter.append(select);
  const form=el(doc,'form','find'),input=el(doc,'input');input.type='search';
  input.value=s.search;input.placeholder=inUnit?'本单元关号或题名':'全书题号或题名';input.setAttribute('aria-label',input.placeholder);input.setAttribute('data-find','');
  const find=el(doc,'button','plain','查找');find.type='submit';
  form.append(input,find);form.addEventListener('submit',e=>{e.preventDefault();c.search(input.value.trim());});filter.append(form);
  wrapper.append(filter);
  const query=s.search.toUpperCase(), numeric=/^\d+[A-Z]?$/u.test(query);
  const pool=inUnit?s.unitLessons:catalog.lessons;
  const numberFor=l=>inUnit?String(s.unitLessons.indexOf(l)+1):l.number;
  const visible=pool.filter(l=>query?
    (numeric?numberFor(l)===query:(l.title+' '+l.question).toUpperCase().includes(query)):
    (inUnit||l.unit===s.mapUnit));
  if(inUnit) {
    const count=s.unitLessons.filter(l=>passed.has(l.id)).length;
    wrapper.append(el(doc,'p','unit-progress','本单元已过 '+count+' / '+s.unitLessons.length+' 关'));
  }
  const ul=el(doc,'ul','map-list');
  for(const l of visible) {
    const li=el(doc,'li');
    if(inUnit && !query) {
      const stage=catalog.firstUnit.stages.find(stage=>stage.ids[0]===l.id);
      if(stage)li.append(el(doc,'h2','stage-title',stage.title));
    }
    const item=button(doc,'',()=>c.open(l.id,true,inUnit?'unit1':'book'),'map-item');
    item.append(el(doc,'span','map-num',numberFor(l)),el(doc,'strong','',l.title));
    if(passed.has(l.id))item.append(el(doc,'span','flag','已过关'));
    else if(l.id===s.lesson.id)item.append(el(doc,'span','flag','正在玩'));
    li.append(item);ul.append(li);
  }
  if(!visible.length)wrapper.append(el(doc,'p','','还没有找到这道题。试试更短的题名。'));
  wrapper.append(ul);return wrapper;
}
function helpers(doc,catalog,s,c) {
  const l=s.lesson,box=el(doc,'div','helpers'),bar=el(doc,'div','help-buttons');
  for(const [on,off,hide,fn,show] of [[s.showHint,'给我提示','收起提示',c.hint,!!l.hint],
    [s.showBooks,'看例子和讲解','收起讲解',c.books,!!l.books.length]]) {
    if(!show)continue;
    const b=button(doc,on?hide:off,fn,'text-button');b.setAttribute('aria-expanded',String(on));bar.append(b);
  }
  box.append(bar);
  if(s.showHint) box.append(el(doc,'p','hint',s.lesson.id==='pm-01-1'&&!s.actions.length?'看看第二排，哪一格还没有珠子？':l.hint));
  if(s.showBooks) {
    const list=el(doc,'div','readings');
    for(const [i,book] of l.books.entries()) {
      const note=catalog.notes[book],item=el(doc,'details');
      if(i===0)item.open=true;
      item.append(el(doc,'summary','',note.title));
      for(const part of note.parts)item.append(el(doc,part.type==='diagram'?'pre':'p','',part.text));
      list.append(item);
    }
    box.append(list);
  }
  return box;
}
function placeEntry(doc,move,play,disabled,state) {
  const form=el(doc,'form','place-entry');
  const values=state.entry?.id===move.id?state.entry.number.split(','):[];
  const inputs=move.fields.map((name,i)=>{
    const label=el(doc,'label','place-field');
    const input=el(doc,'input');
    input.type='text';input.inputMode='numeric';input.maxLength=8;input.value=values[i]||'';
    input.setAttribute('aria-label',name);input.autocomplete='off';input.disabled=disabled;
    label.append(el(doc,'span','',name),input);form.append(label);
    return input;
  });
  form.addEventListener('input',()=>{
    const number=numberText(inputs.map(input=>input.value.trim()).join(','));
    if(/^[\d,]{0,17}$/u.test(number))state.entry={id:move.id,number};
  });
  const send=el(doc,'button','solid','核对我的记录');
  send.type='submit';send.disabled=disabled;form.append(send);
  form.addEventListener('submit',event=>{
    event.preventDefault();
    play({id:move.id,number:inputs.map(input=>input.value.trim()).join(',')});
  });
  return form;
}

function choicePanel(doc,s,c,ids) {
  const l=s.lesson, panel=el(doc,'section','choice-panel'), chosen=s.route!==null;
  if(!chosen) {
    panel.append(el(doc,'h2','','你想从哪里开始？'));
    const grid=el(doc,'div','methods');
    l.routes.forEach((r,i)=>{
      const b=button(doc,'',()=>c.method(i),'method',s.busy);
      b.append(el(doc,'strong','',r.name),el(doc,'span','',r.tip));grid.append(b);
    });
    panel.append(grid);return panel;
  }
  const move=l.moves.find(m=>m.id===ids[0]?.id), r=l.routes[s.route];
  if(s.done) {
    panel.classList.add('finished');
    panel.append(el(doc,'span','stamp','✓  过关了'),el(doc,'h2','',l.id==='pm-01-1'?'十格盒正好装满！':'这道题解出来了！'),
      el(doc,'p','conclusion',l.summary));
    return panel;
  }
  const disabled=s.busy||s.restoreError;
  const question=copyFor(l,move?.id)?.[0]||
    (l.id==='pm-23-29'&&chickenStep(l,move?.id)?.[0])||
    (move?.options.length?move.label:move?.equation?'怎样说明 '+move.equation+'？':'哪张理由卡能帮你往下推？');
  const caption='第 '+(s.actions.length+1)+' 步'+(l.routes.length>1?' · '+r.name:'');
  panel.append(el(doc,'p','turn-label',caption));
  const lead=r.leads?.[ids[0]?.i];
  if(lead)panel.append(el(doc,'p','stage-context',l.id==='pm-01-6'?'用 □ 代表盒外剩下的一堆，试试换一堆也成立的办法。':lead));
  panel.append(el(doc,'h2','',question));
  const answers=el(doc,'div','answers');
  if(move?.options.length) {
    for(const o of move.options) {
      const compact=o.label.length<8;
      answers.append(button(doc,o.label,()=>c.play({id:move.id,choice:o.key}),'answer'+(compact?' compact':''),disabled));
    }
  } else {
    const remaining=new Set(ids.map(x=>x.id));
    const candidates=l.moves.filter(m=>!m.options.length && (remaining.has(m.id)||m.id==='other'||!move&&r.turns.includes(m.id)));
    // Keep the present turn available when later cards outnumber the surface.
    const visible=candidates.filter(m=>m.id!==move?.id).slice(0,3);
    if(move) visible.splice(candidates.indexOf(move)% (visible.length+1),0,move);
    for(const m of visible) {
      const label=l.id==='pm-23-29'?(chickenStep(l,m.id)?.[2]||m.label):m.label;
      answers.append(button(doc,label,()=>c.play({id:m.id}),'answer reason',disabled));
    }
  }
  if(move?.fields) {
    panel.append(placeEntry(doc,move,c.play,disabled,s));
    const options=el(doc,'details','free');
    options.append(el(doc,'summary','','看看可选的记录'),answers);panel.append(options);
  } else panel.append(answers);
  if(move?.input && !move.fields) {
    const detail=el(doc,'details','free');detail.append(el(doc,'summary','','自己填一个数'));
    const form=el(doc,'form','number-form'), input=el(doc,'input');
    input.type='text';input.inputMode=move.input==='whole'?'numeric':'text';input.maxLength=18;
    input.setAttribute('aria-label',move.input==='fraction'?'填写分数，例如 1/2':'填写你的数');
    const submit=el(doc,'button','solid','试一试');submit.type='submit';input.disabled=disabled;submit.disabled=disabled;
    form.append(input,submit);form.addEventListener('submit',e=>{e.preventDefault();c.play({id:move.id,number:input.value.trim()});});
    detail.append(form);panel.append(detail);
  }
  return panel;
}
function notebook(doc,s,c) {
  const l=s.lesson,book=el(doc,'aside','notebook');book.setAttribute('aria-label','我的解题本');
  book.append(panelTitle(doc,'我的解题本'));
  if(!s.actions.length)book.append(el(doc,'p','book-empty','你做对的每一步都会记在这里。'));
  else {
    const ol=el(doc,'ol','receipt');
    for(const a of s.actions){
      const move=l.moves.find(m=>m.id===a.id);
      if(move)ol.append(el(doc,'li','',noteFor(l,move,a)));
    }
    book.append(ol);
    book.append(button(doc,'撤销上一步',c.undo,'text-button',s.busy));
  }
  if(s.route!==null && l.routes.length>1)book.append(button(doc,'换一种解法',c.chooseMethod,'text-button'));
  if(s.done) book.append(button(doc,'再玩一次',c.restart,'text-button'));
  return book;
}

export function drawSchool(root,catalog,s,passed,c) {
  const doc=root.ownerDocument,l=s.lesson, focus=doc.activeElement;
  const hadFocus=focus && root.contains(focus);
  const previousButton=focus?.tagName==='BUTTON'?focus.textContent:null;
  let content=root.querySelector('[data-page]'),live=root.querySelector('[data-announce]');
  if(!content) {
    content=el(doc,'div');content.setAttribute('data-page','');
    live=el(doc,'div','screen-reader');live.setAttribute('data-announce','');
    live.setAttribute('role','status');live.setAttribute('aria-live','polite');live.setAttribute('aria-atomic','true');
    root.replaceChildren(content,live);
  }
  const changed=content.dataset.lesson!==l.id || content.dataset.board!==s.board;
  content.dataset.lesson=l.id;content.dataset.board=s.board;
  content.replaceChildren(header(doc,s,passed,c));doc.title=(s.board==='map'?'选关':l.title)+' · 数学积木';
  if(s.board==='map') {
    content.append(mapView(doc,catalog,s,passed,c));live.textContent='';
    if(changed && hadFocus)content.querySelector('select')?.focus();
    return;
  }
  const page=el(doc,'article','lesson-page');
  const inUnit=s.path==='unit1';
  const sequence=inUnit?s.unitLessons:catalog.lessons;
  const index=sequence.indexOf(l), next=sequence[index+1], prev=sequence[index-1];
  const goTo=lesson=>c.open(lesson.id,true,s.path);
  const stage=inUnit && catalog.firstUnit.stages.find(section=>section.ids.includes(l.id));
  const crumb=inUnit?'第一单元 · '+catalog.firstUnit.title+'　/　'+stage.title+'　/　第 '+(index+1)+' 关（共 '+sequence.length+' 关）':
    catalog.units[l.unit].title+'　/　教材第 '+l.number+' 关';
  const hero=el(doc,'header','problem');hero.append(el(doc,'p','crumb',crumb),
    el(doc,'h1','',l.title),el(doc,'p','question',l.question));page.append(hero);
  if(inUnit && l.id==='pm-01-30') {
    const firstStage=catalog.firstUnit.stages[0];
    const missing=s.unitLessons.find(lesson=>firstStage.ids.includes(lesson.id)&&!passed.has(lesson.id));
    if(missing)hero.append(button(doc,'先学十进制记数',()=>goTo(missing),'text-button'));
  }
  const layout=el(doc,'div','bench-layout'), desk=el(doc,'div','desk');
  const remaining=s.route!==null?remainingTurns(l.routes[s.route].turns,s.actions):[];
  const first=l.moves.find(m=>m.id==='move-1');
  const put=!s.busy&&!s.done&&!s.restoreError&&first?.options.find(o=>o.label==='1');
  const surface=workboard(doc,l,s.actions,s.route,put?()=>c.play({id:first.id,choice:put.key}):null);
  if(surface)desk.append(surface);
  else if(l.givens.length) {
    const mat=el(doc,'section','given-card');mat.append(panelTitle(doc,'题目告诉我们'));
    for(const fact of l.givens)mat.append(el(doc,'p','equation',fact));
    desk.append(mat);
  }
  desk.append(choicePanel(doc,s,c,remaining));
  const message=el(doc,'div','message'+(s.tone?' '+s.tone:''));
  if(s.note)message.append(el(doc,'span','',s.note));
  if(s.retry)message.append(button(doc,'再试一次',c.retry,'plain'));
  desk.append(message);
  if(s.done)desk.append(button(doc,next?'去下一关 →':inUnit?'查看本单元进度':'回到选关',
    next?()=>goTo(next):c.map,'solid next'));
  desk.append(helpers(doc,catalog,s,c));
  layout.append(desk,notebook(doc,s,c));page.append(layout);
  const footer=el(doc,'nav','lesson-nav');footer.setAttribute('aria-label','翻关');
  if(prev)footer.append(button(doc,'← 上一关',()=>goTo(prev),'text-button'));
  footer.append(button(doc,inUnit?'本单元选关':'章节选关',c.map,'text-button'));
  if(next&&!s.done)footer.append(button(doc,'下一关 →',()=>goTo(next),'text-button'));
  if(!inUnit)footer.append(button(doc,'进入第一单元',()=>c.open(s.unitLessons[0].id,true,'unit1'),'text-button'));
  if(s.saveTrouble)footer.append(el(doc,'span','','这次进度暂时只能记在当前页面。'));
  page.append(footer);content.append(page);
  const latest=s.actions.at(-1);
  const receipt=latest?noteFor(l,l.moves.find(m=>m.id===latest.id),latest):'';
  const announce=s.note||(s.done?'过关了！'+l.summary:receipt);
  if(live.textContent!==announce)live.textContent=announce;
  if(hadFocus) {
    const toggle=previousButton && [...page.querySelectorAll('.help-buttons button')].find(b=>
      (previousButton.includes('提示')&&b.textContent.includes('提示'))||
      (previousButton.includes('讲解')&&b.textContent.includes('讲解')));
    const target=changed?page.querySelector('h1'):toggle||page.querySelector('.choice-panel h2');
    if(!toggle||changed)target.tabIndex=-1;
    target.focus({preventScroll:!changed});
  }
}
