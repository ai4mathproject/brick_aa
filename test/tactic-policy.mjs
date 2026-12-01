import assert from 'node:assert/strict';
import {makeProofChecker} from '../dist/proof.js';

export async function verifyTacticPolicy(kernel,levels) {
  const grade=makeProofChecker(kernel.check);
  const integer=levels.find(l=>l.id==='algebra-group-examples-1');
  const check=(l,source,trace=false)=>grade(l,source,undefined,trace?{steps:source.split('\n')}:{});
  const witness=await check(integer,'use Int.neg a',true);
  assert.ok(witness.incomplete && !witness.ok && witness.goalStates.length===1);
  assert.match(witness.goalStates[0].target,/∧/u);
  const wrongChoice=await check(integer,'use 0',true);
  assert.ok(wrongChoice.incomplete);assert.match(wrongChoice.goalStates[0].target,/a \+ 0/u);
  const laws='constructor\n· exact Int.add_right_neg a\n· exact Int.add_left_neg a';
  for(const text of ['-a','(-a)','Int.neg a']) assert.equal((await check(integer,'use '+text+'\n'+laws)).completion,'proof');
  for(const source of ['omega','refine ⟨-a, Int.add_right_neg a, Int.add_left_neg a⟩',
    'exact ⟨-a, Int.add_right_neg a, Int.add_left_neg a⟩','use -a\nconstructor <;> omega',
    'use -a\nconstructor\n· exact (by omega)\n· exact Int.add_left_neg a','use -a\ngrind']) {
    for(const trace of [false,true]) {
      const r=await check(integer,source,trace);
      assert.equal(r.ok,false,source);assert.ok(r.diagnostics.some(d=>/Available tactics|First give your chosen witness/u.test(d.message)),source);
    }
  }
  const cosets=levels.find(l=>l.id==='algebra-cosets-7');
  assert.ok((await check(cosets,'use 4\nuse 5\ndecide',true)).ok);
  for(const body of ['decide','use 1\ndecide']) assert.equal((await check(cosets,body)).ok,false,body);
}
