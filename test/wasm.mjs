import assert from 'node:assert/strict';
import { createNodeChecker } from 'lean4bricks/scripts/lean-node.mjs';
import { levels } from '../dist/course/levels.js';
import { makeProofChecker } from '../dist/proof.js';
import { blocksFromSource, serializeSteps } from '../dist/ui/model.js';

const kernel = await createNodeChecker();
const grade = makeProofChecker(kernel.check);
let count = 0;
try {
  for (const level of levels) {
    const steps = blocksFromSource(level.fixtures.valid[0], level.blocks);
    assert.ok(steps.every(step => step.kind === 'brick'), level.id);
    const result = await grade(level, serializeSteps(steps), undefined, {steps:steps.map(step => step.text)});
    assert.equal(result.completion, 'proof', level.id + ' ' + JSON.stringify(result.diagnostics));
    count++;
    for (const [kind, samples] of Object.entries(level.fixtures)) {
      for (const proof of samples) {
        const judged = await grade(level, proof);
        assert.equal(judged.ok, kind === 'valid', level.id + '\n' + proof + '\n' + JSON.stringify(judged.diagnostics));
        count++;
      }
    }
    console.log(level.id + ' ✓');
  }
  console.log(levels.length + ' levels, ' + count + ' Wasm checks passed.');
} finally {
  await kernel.dispose();
}
