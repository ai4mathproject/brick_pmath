import {mountSchool} from './app.mjs';

const root=document.querySelector('#school');
async function openSchool() {
  try {
    const response=await fetch(new URL('lessons.json',import.meta.url));
    if(!response.ok) throw Error();
    const catalog=await response.json();
    let engine;
    function judge() {
      engine??=import('./judge.mjs').then(module=>module.createJudge()).catch(e=>{engine=null;throw e;});
      return engine;
    }
    let storage;
    try {storage=window.localStorage;} catch { /* Keep playing in memory. */ }
    await mountSchool(root,catalog,{
      storage, readLevel:()=>new URL(window.location.href).searchParams.get('level'),
      readPath:()=>new URL(window.location.href).searchParams.get('path'),
      writeLevel(id,replace=false,path) {
        const url=new URL(window.location.href);
        if(url.searchParams.get('level')===id && url.searchParams.get('path')===path) return;
        url.searchParams.set('level',id);
        url.searchParams.set('path',path);
        if(replace)window.history.replaceState(window.history.state,'',url);
        else window.history.pushState(null,'',url);
      },
      onBack:fn=>window.addEventListener('popstate',fn),
      warm:async id=>(await judge()).warm(id),
      assess:async (...args)=>(await judge()).assess(...args),
      importLegacy:async (...args)=>(await judge()).importLegacy(...args)
    });
  } catch {
    root.replaceChildren();
    const note=document.createElement('p');note.className='loading';
    note.textContent='题目还没打开。看看网络，再试一次。';
    const retry=document.createElement('button');retry.type='button';retry.textContent='重新打开';
    retry.addEventListener('click',()=>window.location.reload());
    root.append(note,retry);
  }
}
openSchool();
