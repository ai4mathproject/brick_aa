import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import test from 'node:test';
import {levels as catalog} from '../dist/course/levels.js';
import {worlds} from '../dist/course/algebra/map.js';
import {attachCourseLibrary} from '../dist/ui/reference/course-library.js';
import {localizeLevel,appliesCourseHint} from '../dist/i18n/courses/index.js';
import {levelReference} from '../dist/ui/reference/index.js';
import {buildCatalog} from '../dist/ui/catalog.js';
import {blocksFromSource, restoreDraft, serializeSteps} from '../dist/ui/model.js';
import {courseMapData} from '../dist/ui/world-map.js';

const course=catalog[0].authoredCourse;
const levels=attachCourseLibrary(catalog,course.library,course.id);
const byId = new Map(levels.map(l => [l.id,l]));
const legacy = {functions:8,operations:5,group:6,cyclic:9,cosets:7,lagrange:10,fibers:7,hom:8,
  isomorphism:9,actions:7,orbit:8,counting:10,conjugation:9};
test('all 103 previously published IDs and drafts remain usable after moving worlds',()=>{
  assert.equal(byId.size, levels.length);
  for (const [name,n] of Object.entries(legacy)) for(let i=1;i<=n;i++) {
    const l=byId.get('algebra-'+name+'-'+i);
    assert.ok(l,name+' '+i);
    const saved=restoreDraft({source:l.fixtures.valid[0],passed:true},l);
    assert.ok(saved.passed);
    assert.equal(serializeSteps(saved.steps),l.fixtures.valid[0]);
  }
});
test('new games start with tactics; every tactic in a later canonical proof was used in the opening world',()=>{
  assert.equal(levels[0].id,'algebra-tools-1');
  const first=levels.filter(l=>l.worldId==='aa-tools');
  const commands=ls=>new Set(ls.flatMap(l=>l.fixtures.valid[0].split('\n').map(line=>line.split(' ')[0])));
  const taught=commands(first);
  assert.deepEqual([...commands(levels)].filter(op=>!taught.has(op)),[]);
  assert.equal(levels[first.length].worldId,'aa-group');
});
test('native engine map matches the new route and only links to valid prerequisite levels',()=>{
  const c=buildCatalog(levels);
  assert.equal(c.size,1);
  const map=courseMapData({levels,catalog:c,drafts:new Map(),lastVisits:new Map(),index:0});
  assert.equal(map.total,levels.length);
  assert.deepEqual(map.worlds.map(w=>w.id),worlds.map(w=>w.id));assert.equal(map.worlds.length,15);
  for(const [a,b] of map.graph.edges) assert.ok(map.graph.nodes[a][1] < map.graph.nodes[b][1]);
  const entries=map.worlds.flatMap(w=>w.entries);
  for(const e of entries) for(const ref of e.references) assert.ok(byId.has(ref.id));
  assert.ok(entries.find(e=>e.id==='algebra-lagrange-4').references.some(ref=>ref.id==='algebra-cosets-6'));
});
test('bilingual authored levels retain the same proofs, hints and unlocked reference library',()=>{
  const earlier=new Set();
  for(const l of levels) {
    const en=localizeLevel(l,null,'en'),zh=localizeLevel(l,null,'zh');
    assert.equal(en.courseTitle,'Abstract Algebra');assert.equal(zh.courseTitle,'抽象代数');
    assert.notEqual(en.title,zh.title);assert.ok(en.intro && zh.intro && en.conclusion && zh.conclusion,l.id);
    assert.equal(localizeLevel(l,null,'fr').courseLocale,'en');
    assert.doesNotMatch(l.prelude,/^\s*(?:import\s+Mathlib|axiom\s)|\b(?:sorry|admit)\b/mu,l.id);
    for (const body of l.fixtures.valid) {
      const steps=blocksFromSource(body,l.blocks);
      assert.ok(steps.every(s=>s.kind==='brick'),l.id);assert.equal(serializeSteps(steps),body);
      assert.ok(steps.length>0 && steps.length<20,l.id+' uses '+steps.length+' lines');
    }
    let prefix='';
    for(const line of l.fixtures.valid[0].split('\n')){
      assert.deepEqual(en.hints.filter(h=>h.kind==='example'&&appliesCourseHint(h,prefix)).map(h=>h.text),[line]);
      prefix=[prefix,line].filter(Boolean).join('\n');
    }
    const model=levelReference(l,levels,undefined,'en');
    assert.equal(model.theorems.length,l.priorTheorems.length,l.id);
    for(const f of model.theorems) assert.ok(earlier.has(f.origin),l.id+' unlocks '+f.name+' too early');
    earlier.add(l.id);
  }
});
test('deployed entry, current upstream trace module and pack catalog are present',async()=>{
  const html=await readFile(new URL('../dist/index.html',import.meta.url),'utf8');
  assert.match(html,/name="lean4bricks-game" content="brick_aa"/);
  assert.match(html,/<title>Abstract Algebra<\/title>/);assert.match(html,/src="\.\/coi-serviceworker.js"/);
  const {catalog:manifest}=await import('../dist/packs/catalog.mjs');
  const packed=new Set(manifest.packs.flatMap(p=>p.levelIds));
  for(const l of levels.filter(l=>l.packPrelude)) assert.ok(packed.has(l.id),l.id);
  const trace=await readFile(new URL('../dist/runtime/trace-module.mjs',import.meta.url),'utf8');
  assert.ok(trace.length>1000);
});
