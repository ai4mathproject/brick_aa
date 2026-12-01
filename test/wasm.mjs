import assert from 'node:assert/strict';
import {verifyTacticPolicy} from './tactic-policy.mjs';
import {checkTraceRecovery} from './trace.test-release.mjs';
import {courseChecker} from './course-checker.mjs';
import {levels} from '../dist/course/levels.js';
import {makeProofChecker} from '../dist/proof.js';
import {blocksFromSource,serializeSteps} from '../dist/ui/model.js';

// Each range starts at a new teaching world and a change of environment. Within
// a range, the same worker grades successive submissions just as in the studio.
async function verifyRange(lessons, verifyRecovery) {
  const kernel=await courseChecker({stackSizeMb:0.5});
  let loadedPack, count=0;
  const grade=makeProofChecker(async (...args)=>{
    const result=await kernel.check(...args);
    loadedPack=result.precompiled;
    return result;
  });
  try {
    for (const level of lessons) {
      const steps=blocksFromSource(level.fixtures.valid[0],level.blocks);
      assert.ok(steps.every(step=>step.kind==='brick'),level.id);
      const result=await grade(level,serializeSteps(steps),undefined,{steps:steps.map(s=>s.text)});
      if (level.packPrelude) assert.ok(loadedPack,level.id+' did not load its verified course pack');
      assert.equal(result.completion,'proof',level.id+' '+JSON.stringify(result.diagnostics));
      assert.equal(result.stepGoals?.length,steps.length+1,level.id+' missing goal boundaries');
      assert.ok(result.stepGoals.every(Array.isArray),level.id+' missing an observed branch state');
      count++;
      for (const [kind,samples] of Object.entries(level.fixtures)) for(const proof of samples) {
        const judged=await grade(level,proof);
        assert.equal(judged.ok,kind==='valid',level.id+' '+proof+' '+JSON.stringify(judged.diagnostics));
        count++;
      }
      const shortcut=await grade(level,'omega');
      assert.equal(shortcut.ok,false,level.id);
      assert.ok(shortcut.diagnostics.some(d=>/Available tactics|First give your chosen witness/u.test(d.message)),level.id+' did not enforce its policy');
      count++;
      console.log(level.id+' ✓');
    }
    if (verifyRecovery) {await checkTraceRecovery(kernel,levels);await verifyTacticPolicy(kernel,levels);}
    return count;
  } finally {await kernel.dispose();}
}
const split1=levels.findIndex(l=>l.worldId==='aa-cosets');
const split2=levels.findIndex(l=>l.worldId==='aa-semidirect');
assert.ok(split1>0 && split2>split1);
const ranges=[levels.slice(0,split1),levels.slice(split1,split2),levels.slice(split2)];
const results=await Promise.allSettled(ranges.map((range,i)=>verifyRange(range,i===0)));
for(const result of results) if(result.status==='rejected') throw result.reason;
console.log(levels.length+' levels, '+results.reduce((n,r)=>n+r.value,0)+' Wasm checks passed with 512 KiB workers.');
