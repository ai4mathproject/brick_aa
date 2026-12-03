import assert from 'node:assert/strict';
import {parseArgs} from 'node:util';
import {verifyTacticPolicy} from './tactic-policy.mjs';
import {checkTraceRecovery} from './trace.test-release.mjs';
import {courseChecker} from './course-checker.mjs';
import {levels} from '../dist/course/levels.js';
import {makeProofChecker} from '../dist/proof.js';
import {blocksFromSource,serializeSteps} from '../dist/ui/model.js';

// Reuse each worker across submissions, including changes of lesson environment.
async function verifyRange(lessons, verifyRecovery) {
  const kernel=await courseChecker({stackSizeMb:0.5});
  let loadedPack, count=0, current='course regressions';
  const grade=makeProofChecker(async (...args)=>{
    const result=await kernel.check(...args);
    loadedPack=result.precompiled;
    return result;
  });
  try {
    for (const level of lessons) {
      for (const proof of level.fixtures.valid) {
        current=level.id+' sidebar proof '+proof;
        const steps=blocksFromSource(proof,level.blocks);
        assert.ok(steps.every(step=>step.kind==='brick'),level.id);
        const result=await grade(level,serializeSteps(steps),undefined,{steps:steps.map(s=>s.text)});
        if (level.packPrelude) assert.ok(loadedPack,level.id+' did not load its verified course pack');
        assert.equal(result.completion,'proof',level.id+' '+JSON.stringify(result.diagnostics));
        assert.equal(result.stepGoals?.length,steps.length+1,level.id+' missing goal boundaries');
        assert.ok(result.stepGoals.every(Array.isArray),level.id+' missing an observed branch state');
        count++;
      }
      for (const [kind,samples] of Object.entries(level.fixtures)) for(const proof of samples) {
        current=level.id+' '+kind+' '+proof;
        const judged=await grade(level,proof);
        assert.equal(judged.ok,kind==='valid',level.id+' '+proof+' '+JSON.stringify(judged.diagnostics));
        count++;
      }
      current=level.id+' shortcut policy';
      const shortcut=await grade(level,'omega');
      assert.equal(shortcut.ok,false,level.id);
      assert.ok(shortcut.diagnostics.some(d=>/Available tactics|First give your chosen witness/u.test(d.message)),level.id+' did not enforce its policy');
      count++;
    }
    current='goal-trace recovery and tactic policy';
    if (verifyRecovery) {await checkTraceRecovery(kernel,levels);await verifyTacticPolicy(kernel,levels);}
    return count;
  } catch (error) {
    throw new Error(current, {cause:error});
  } finally {await kernel.dispose();}
}
const {values:{world:requested=[]}}=parseArgs({options:{world:{type:'string',multiple:true}}});
const worlds=Map.groupBy(levels, level=>level.worldId);
for (const id of requested) assert.ok(worlds.has(id),'Unknown world '+id);
const selected=levels.filter(l=>!requested.length || requested.includes(l.worldId));
const batches=[];
const target=Math.ceil(selected.length/3);
let current=[];
for (const lessons of Map.groupBy(selected,l=>l.worldId).values()) {
  if (current.length && batches.length<2 && current.length+lessons.length/2>target) {
    batches.push(current);current=[];
  }
  current.push(...lessons);
}
if(current.length) batches.push(current);
const results=await Promise.allSettled(batches.map((batch,i)=>verifyRange(batch,!requested.length && i===0)));
for(const result of results) if(result.status==='rejected') throw result.reason;
console.log(selected.length+' levels, '+results.reduce((n,r)=>n+r.value,0)+' Wasm checks passed with 512 KiB workers.');
