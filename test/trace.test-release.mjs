import assert from 'node:assert/strict';
import {makeProofChecker} from '../dist/proof.js';

export async function checkTraceRecovery(kernel, levels) {
  const lesson=levels.find(l=>l.worldId==='aa-tools' && l.fixtures.valid[0]==='constructor\nexact hq\nexact hp');
  assert.ok(lesson);
  let trigger=true, uninstrumented=0;
  const grade=makeProofChecker((source,opts)=>{
    if (trigger && source.includes('brick_steps "start"')) {
      trigger=false;
      throw new RangeError('Maximum call stack size exceeded');
    }
    if (source.includes('brick_start {')) uninstrumented++;
    return kernel.check(source,opts);
  });
  const proof=lesson.fixtures.valid[0], steps=proof.split('\n');
  const ok=await grade(lesson,proof,undefined,{steps});
  assert.equal(ok.completion,'proof');assert.deepEqual(ok.stepGoals.map(x=>x.length),[1,2,1,0]);
  assert.equal(ok.stepGoals[1][1].id,ok.stepGoals[2][0].id,'the pending second goal must keep its Lean ID');
  const partial=await grade(lesson,'constructor',undefined,{steps:['constructor']});
  assert.ok(partial.incomplete && !partial.ok);assert.equal(partial.goalStates.length,2);
  for(const bad of ['constructor\nexact hp','sorry','constructor\nexact hq\nexact unknownName']) {
    assert.equal((await grade(lesson,bad,undefined,{steps:bad.split('\n')})).ok,false);
  }
  assert.equal(uninstrumented,5,'each separate verdict needs its own full kernel check');
  let calls=0;
  const brokenObserver=makeProofChecker((source,opts)=>{
    calls++;
    if (calls===1) throw new RangeError('Maximum call stack size exceeded');
    if (calls===3) throw Error('Observer worker timed out');
    return kernel.check(source,opts);
  });
  assert.equal((await brokenObserver(lesson,proof,undefined,{steps})).completion,'proof');
  assert.equal(calls,3,'stop passive probing after the observer fails');
}
