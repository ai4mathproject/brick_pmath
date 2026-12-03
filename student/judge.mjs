import {levels} from '../course/levels.js';
import {makeProofChecker} from '../proof.js';
import {check, dispose} from '../runtime/lean.mjs';
import {builtInStep, blocksFromSource} from '../ui/model.js';
import {traceImport} from '../runtime/trace-import.mjs';
import {choiceKey, makePlans, expandTrail, numericInput, inputKind} from './routes.mjs';

const lookup=new Map(levels.map(l=>[l.id,l]));
export function createJudge(compile=check, reset=dispose) {
  const verify=makeProofChecker(compile);
  const plans=new Map();
  let warmup;
  function getPlans(l) {
    if(!plans.has(l.id)) plans.set(l.id,makePlans(l,builtInStep));
    return plans.get(l.id);
  }
  return {
    async warm(id) {
      const level=lookup.get(id);
      if(!level) return;
      warmup??=Promise.resolve().then(()=>compile(traceImport+level.prelude+'\nexample : True := True.intro\n',
        {levelId:id,trustedPreludeLength:level.prelude.length})).catch(()=>{warmup=null;});
      await warmup;
    },
    async assess(id, route, actions) {
      try {
        const level=lookup.get(id), plan=level && getPlans(level)[route];
        if(!plan || !actions.length) return 'invalid';
        const lines=expandTrail(level,plan,actions,builtInStep);
        if(!lines) return 'invalid';
        const result=await verify(level,lines.join('\n'),undefined,{steps:lines});
        if(result.ok) return 'complete';
        if(result.incomplete) return 'more';
        return result.diagnostics?.some(d=>d.severity==='error') ? 'invalid' : 'unavailable';
      } catch { return 'unavailable'; }
    },
    // Only recognized mathematical cards are imported. Free-form studio code
    // stays intact in the original save and is never passed to the renderer.
    importLegacy(id,saved) {
      const level=lookup.get(id);
      if(!level || typeof saved?.source!=='string' || !saved.source) return null;
      const old=saved.source;
      const source=(saved.passed && level.completedDraftUpdates?.[old]) || old;
      const steps=blocksFromSource(source,level.blocks), paths=getPlans(level);
      if(steps.some(s=>s.kind!=='brick')) return null;
      for(const [route,plan] of paths.entries()) {
        const visible=new Set(plan.turns.map(t=>t.id));
        const actions=[];
        let valid=true;
        for(const s of steps.filter(s=>visible.has(s.id))) {
          const b=level.blocks.find(b=>b.id===s.id);
          if(!b.args) {actions.push({id:s.id});continue;}
          if(b.args.some(a=>a.value===s.argument)) actions.push({id:s.id,choice:choiceKey(s.argument)});
          else if(numericInput(s.argument,inputKind(b,id))===s.argument) actions.push({id:s.id,number:s.argument});
          else {valid=false;break;}
        }
        if(valid && actions.length && expandTrail(level,plan,actions,builtInStep)?.join('\n')===source)
          return {route,actions};
      }
      return null;
    },
    reset
  };
}
