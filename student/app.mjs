import {numberText, numericInput, remainingTurns} from './routes.mjs';
import {drawSchool} from './view.mjs';
import {copyFor} from './boards.mjs';
import {placeMistake} from './place-value.mjs';

const key='brick_pmath.student.v1', oldKey='lean4bricks.brick_pmath.v1';
function read(storage,name) {
  try {
    const value=JSON.parse(storage?.getItem(name)||'{}');
    return value && typeof value==='object' && !Array.isArray(value)?value:{};
  } catch {return {};}
}

// Only rebuild the documented, mathematical part of a save before showing it.
function safePath(lesson,route,path) {
  if(!Array.isArray(path) || path.length>lesson.moves.length*3+12) return [];
  const result=[];
  for(const a of path) {
    const move=lesson.moves.find(m=>m.id===a?.id);
    if(!move || !lesson.routes[route]?.turns.includes(move.id)) break;
    if(a.number!==undefined) {
      if(typeof a.number!=='string' || numericInput(a.number,move.input)===null) break;
      result.push({id:move.id,number:numberText(a.number)});
    } else if(move.options.length) {
      if(!move.options.some(o=>o.key===a.choice)) break;
      result.push({id:move.id,choice:a.choice});
    } else result.push({id:move.id});
  }
  return result;
}

export async function mountSchool(root,catalog,env) {
  const {lessons}=catalog, byId=new Map(lessons.map(l=>[l.id,l]));
  const unitIds=catalog.firstUnit.stages.flatMap(stage=>stage.ids);
  const unitLessons=unitIds.map(id=>byId.get(id));
  const unitSet=new Set(unitIds);
  const saved=read(env.storage,key), legacy=read(env.storage,oldKey);
  const passed=new Set([...(Array.isArray(saved.passed)?saved.passed:[]).filter(id=>byId.has(id)),
    ...lessons.filter(l=>legacy.drafts?.[l.id]?.passed===true).map(l=>l.id)]);
  const drafts=Object.fromEntries(Object.entries(saved.drafts||{}).filter(([id,d])=>byId.has(id)&&d&&typeof d==='object'));
  const state={lesson:null,route:null,actions:[],done:false,busy:false,board:'lesson',note:'',tone:'',
    retry:null,restoreError:false,showHint:false,showBooks:false,entry:null,mapUnit:'unit1',path:'unit1',unitLessons,search:'',saveTrouble:!env.storage};
  let request=0;
  const draw=()=>drawSchool(root,catalog,state,passed,controls);
  function save(editRoute=false,editPath=false) {
    const id=state.lesson.id, local=drafts[id];
    const latest=read(env.storage,key);
    for(const done of Array.isArray(latest.passed)?latest.passed:[]) if(byId.has(done))passed.add(done);
    for(const [level,draft] of Object.entries(latest.drafts||{})) {
      if(byId.has(level)&&draft&&typeof draft==='object') drafts[level]=draft;
    }
    if(editRoute && local) {
      const paths={...local.paths,...drafts[id]?.paths};
      if(editPath && state.route!==null)paths[state.route]=state.actions;
      drafts[id]={route:local.route,paths};
    }
    try {env.storage?.setItem(key,JSON.stringify({current:id,path:state.path,passed:[...passed],drafts}));}
    catch {state.saveTrouble=true;}
  }
  function record() {
    const {lesson,route,actions}=state, d=drafts[lesson.id]||{};
    const paths={...d.paths};
    if(route!==null) paths[route]=actions;
    drafts[lesson.id]={route,paths};
    save(true,true);
  }
  function clearNotice() {
    Object.assign(state,{note:'',tone:'',retry:null,restoreError:false});
  }
  const validRoute=(n,l)=>Number.isInteger(n)&&n>=0&&n<l.routes.length;
  async function verify(level,route,actions) {
    try {return await env.assess(level,route,actions);} catch {return 'unavailable';}
  }
  async function restore(actions) {
    const serial=++request,l=state.lesson,route=state.route;
    if(!actions.length){draw();return;}
    state.busy=true;state.note='正在翻开上次的解题本…';draw();
    const outcome=await verify(l.id,route,actions);
    if(serial!==request) return;
    state.busy=false;clearNotice();
    if(outcome==='more'||outcome==='complete') {
      state.actions=actions;state.done=outcome==='complete';
      if(state.done) passed.add(l.id);
      record();
    } else if(outcome==='invalid') {
      state.note='这页可以从头再试。';state.tone='try';record();
    } else {
      state.note='还没能读回上次的步骤。看看网络，再试一次。';state.tone='try';
      state.restoreError=true;state.retry=()=>restore(actions);
    }
    draw();
  }
  async function open(id,changeUrl=true,path) {
    const l=byId.get(id)||unitLessons[0],serial=++request;
    state.path=path!=='book' && unitSet.has(l.id)?'unit1':'book';
    Object.assign(state,{lesson:l,route:null,actions:[],done:false,busy:false,board:'lesson',showHint:false,showBooks:false,entry:null});
    clearNotice();
    if(changeUrl) env.writeLevel?.(l.id,changeUrl==='replace',state.path);
    // Warming is independent of the display. A failed warmup gets retried on the move.
    if(env.warm) Promise.resolve().then(()=>env.warm(l.id)).catch(()=>{});
    save();
    let d=drafts[l.id];
    state.route=validRoute(d?.route,l)?d.route:l.routes.length===1?0:null;
    if(!d && legacy.drafts?.[l.id]?.source && env.importLegacy) {
      state.busy=true;draw();
      let converted;
      try {converted=await env.importLegacy(l.id,legacy.drafts[l.id]);} catch { /* The original save is retained. */ }
      if(serial!==request) return;
      if(converted && validRoute(converted.route,l)){
        state.route=converted.route;
        d={route:converted.route,paths:{[converted.route]:converted.actions}};
      }
      state.busy=false;
    }
    const actions=state.route===null?[]:safePath(l,state.route,d?.paths?.[state.route]);
    await restore(actions);
  }
  async function method(index) {
    const l=state.lesson;
    if(!validRoute(index,l)) return;
    ++request;clearNotice();Object.assign(state,{route:index,actions:[],done:false,busy:false,showHint:false,entry:null});
    const actions=safePath(l,index,drafts[l.id]?.paths?.[index]);
    const d=drafts[l.id]||{};drafts[l.id]={route:index,paths:{...d.paths}};save(true);
    await restore(actions);
  }
  async function play(action) {
    const l=state.lesson,route=state.route;
    if(state.busy||state.done||state.restoreError||route===null) return;
    const move=l.moves.find(m=>m.id===action.id);
    if(!move || (!l.routes[route].turns.includes(move.id) && move.id!=='other')) return;
    if(typeof action.number==='string') action={id:action.id,number:numberText(action.number)};
    if(move.fields && typeof action.number==='string' && /^[\d,]{0,17}$/u.test(action.number))
      state.entry={id:move.id,number:action.number};
    if(Object.hasOwn(action,'number')&&numericInput(action.number,move.input)===null) {
      state.note=move.fields?'每一栏都要填，使用 0 到 9 的数字。':
        move.input==='fraction'?'把分数写成 1/2 这样的样子。':'在方框里写一个数。';
      state.tone='try';draw();return;
    }
    const serial=++request, next=[...state.actions,action];
    state.busy=true;clearNotice();state.note='正在核对这一步…';draw();
    const slow=setTimeout(()=>{
      if(serial!==request)return;
      state.note='算题工具还在准备。你可以先看提示或例子。';draw();
    },3200);
    const outcome=await verify(l.id,route,next);
    clearTimeout(slow);
    if(serial!==request) return;
    state.busy=false;clearNotice();
    if(outcome==='more'||outcome==='complete') {
      state.actions=next;state.done=outcome==='complete';state.showHint=false;state.entry=null;
      if(state.done) passed.add(l.id);
      record();
    } else if(outcome==='invalid') {
      const current=remainingTurns(l.routes[route].turns,state.actions)[0]?.id;
      state.note=placeMistake(l,move,action)||copyFor(l,current)?.[2]||l.correction||'再看一眼题目里的条件，换个想法试试。';state.tone='try';
    } else {
      state.note='这一步还没核对好。看看网络，再点一次。';state.tone='try';state.retry=()=>play(action);
    }
    draw();
  }
  function undo(all=false) {
    if(state.route===null) return;
    ++request;clearNotice();
    // Keeping completed badges makes it possible to replay any level freely.
    Object.assign(state,{actions:all?[]:state.actions.slice(0,-1),done:false,busy:false,showHint:false,entry:null});record();draw();
  }
  const controls={open,play,method,
    chooseMethod() {++request;clearNotice();Object.assign(state,{route:null,done:false,busy:false,actions:[],showHint:false});record();draw();},
    undo:()=>undo(),restart:()=>undo(true),
    map() {state.board='map';state.mapUnit=state.path==='unit1'?'unit1':state.lesson.unit;state.search='';draw();},
    closeMap() {state.board='lesson';draw();},
    hint() {state.showHint=!state.showHint;draw();},
    books() {state.showBooks=!state.showBooks;draw();},
    unit(i) {state.mapUnit=i;state.search='';draw();},
    search(text) {state.search=text;draw();const input=root.querySelector('[data-find]');input?.focus();},
    retry() {return state.retry?.();}
  };
  function destination() {
    const requested=env.readLevel?.(), path=env.readPath?.();
    if(byId.has(requested))return {id:requested,path};
    if(path==='unit1')return {id:unitIds[0],path};
    const last=read(env.storage,key);
    const current=byId.has(last.current)?last.current:legacy.current;
    // A returning reader can resume a book chapter. Old introductory drills
    // remain reachable by explicit links, with their own original records.
    if(byId.has(current) && (last.path || byId.get(current).unit!==0)) {
      return {id:current,path:last.path??'book'};
    }
    return {id:unitIds[0],path:'unit1'};
  }
  env.onBack?.(()=>{
    const target=destination();
    return open(target.id,false,target.path);
  });
  const initial=destination();
  await open(initial.id,'replace',initial.path);
  return controls;
}
