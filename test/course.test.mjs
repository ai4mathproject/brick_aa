import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import test from 'node:test';
import { levels } from '../dist/course/levels.js';
import { appliesCourseHint, localizeLevel } from '../dist/i18n/courses/index.js';
import { buildCatalog } from '../dist/ui/catalog.js';
import { blocksFromSource, serializeSteps } from '../dist/ui/model.js';
import { levelReference } from '../dist/ui/reference/index.js';
import { courseMapData } from '../dist/ui/world-map.js';
import { worldGraphs } from '../dist/ui/world-relations.js';

const byId = new Map(levels.map(l => [l.id,l]));
const previousRelease = {
  functions:8, operations:5, group:6, cyclic:8, cosets:7, fibers:7,
  hom:8, isomorphism:8, actions:7, counting:10,
};
const route = [
  ['functions',8], ['operations',5], ['group',6], ['cyclic',9], ['cosets',7],
  ['lagrange',10], ['fibers',7], ['hom',8], ['isomorphism',9], ['actions',7],
  ['orbit',8], ['counting',10], ['conjugation',9],
];

test('all 74 previously published level links still identify an exercise in this course', () => {
  assert.equal(byId.size, levels.length);
  assert.ok(levels.every(l => l.gameId === 'algebra'));
  for (const [world,count] of Object.entries(previousRelease)) {
    for (let i=1; i<=count; i++) assert.ok(byId.has('algebra-' + world + '-' + i));
  }
  assert.equal(levels[0].id, 'algebra-functions-1');
});

test('all worlds and routes rendered by the course map point to existing levels', () => {
  const catalog = buildCatalog(levels);
  assert.equal(catalog.size, 1);
  const map = courseMapData({levels,catalog,drafts:new Map(),lastVisits:new Map(),index:0});
  assert.equal(map.total,levels.length);
  assert.deepEqual(map.worlds.map(w => [w.id, w.entries.length]), route.map(([id,n]) => ['algebra-' + id, n]));
  const worlds = new Set(map.worlds.map(w => w.id));
  assert.deepEqual(new Set(Object.keys(worldGraphs.algebra.nodes)), worlds);
  for (const [from,to] of worldGraphs.algebra.edges) {
    assert.ok(worlds.has(from) && worlds.has(to), from + ' → ' + to);
    assert.ok(worldGraphs.algebra.nodes[from][1] < worldGraphs.algebra.nodes[to][1]);
  }
  const entries = new Map(map.worlds.flatMap(world => world.entries.map(entry => [entry.id, entry])));
  for (const entry of entries.values()) {
    for (const ref of entry.references) assert.ok(byId.has(ref.id));
  }
  const refersTo = (levelId, origin) => entries.get(levelId).references.some(ref => ref.id === origin);
  assert.ok(refersTo('algebra-lagrange-4', 'algebra-cosets-6'));
  assert.ok(refersTo('algebra-isomorphism-4', 'algebra-isomorphism-9'));
  assert.ok(refersTo('algebra-conjugation-9', 'algebra-counting-6'));
});

test('every authored proof has bilingual instructions, guided bricks and a core-only Lean environment', () => {
  for (const l of levels) {
    const en = localizeLevel(l,null,'en'), zh = localizeLevel(l,null,'zh');
    assert.ok(en.title && zh.title && en.title !== zh.title, l.id);
    assert.ok(en.intro && zh.intro && en.conclusion && zh.conclusion,l.id);
    assert.equal(localizeLevel(l,null,'fr').title,en.title,l.id);
    assert.doesNotMatch(l.prelude, /\b(?:Mathlib|axiom|sorry|admit)\b/u,l.id);
    const proof = l.fixtures.valid[0];
    const steps = blocksFromSource(proof, l.blocks);
    assert.ok(steps.every(x => x.kind === 'brick'),l.id);
    assert.equal(serializeSteps(steps),proof,l.id);
    let prefix = '';
    for (const step of steps) {
      const hints = en.hints.filter(h => h.kind === 'example' && appliesCourseHint(h,prefix));
      assert.deepEqual(hints.map(h => h.text), [step.text], l.id);
      prefix = [prefix,step.text].filter(Boolean).join('\n');
    }
    const reference = levelReference(l,levels,undefined,'en');
    for (const fact of reference.theorems) {
      assert.ok(byId.has(fact.origin) && byId.get(fact.origin) !== l, l.id + ' cites ' + fact.origin);
    }
  }
});

test('every authored solution fits in fewer than twenty nonblank proof lines', () => {
  for (const level of levels) {
    for (const source of level.fixtures.valid) {
      const lines = source.split('\n').filter(line => line.trim());
      assert.ok(lines.length > 0 && lines.length < 20, level.id + ' uses ' + lines.length + ' lines');
    }
  }
});

test('the built Pages entry identifies and loads the standalone course', async () => {
  const html = await readFile(new URL('../dist/index.html',import.meta.url),'utf8');
  assert.match(html,/name="lean4bricks-game" content="brick_aa"/);
  assert.match(html,/src="\.\/coi-serviceworker.js"/);
  assert.match(html,/src="\.\/main.js"/);
});
