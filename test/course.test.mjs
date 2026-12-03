import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {gunzipSync} from 'node:zlib';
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
test('all current lessons have unique IDs and save the learner’s current proof',()=>{
  assert.equal(byId.size,levels.length);
  const lesson=levels[0], source=lesson.fixtures.valid[0];
  const saved=restoreDraft({source,passed:true},lesson);
  assert.ok(saved.passed);
  assert.equal(serializeSteps(saved.steps),source);
});
test('new games start with tactics; every tactic in a later canonical proof was used in the opening world',()=>{
  assert.equal(levels[0].id,'algebra-tools-1');
  const first=levels.filter(l=>l.worldId==='aa-tools');
  const commands=ls=>new Set(ls.flatMap(l=>l.fixtures.valid[0].split('\n').map(line=>line.split(' ')[0])));
  const taught=commands(first);
  assert.deepEqual([...commands(levels)].filter(op=>!taught.has(op)),[]);
  assert.equal(levels[first.length].worldId,'aa-group');
});
test('the algebra opening builds from closure to a group and distinguishes the two conjunction goals',()=>{
  const first=levels.filter(l=>l.worldId==='aa-group').slice(0,10);
  assert.deepEqual(first.map(l=>l.id),[
    'algebra-binary-1','algebra-binary-2','algebra-operations-3','algebra-binary-3',
    'algebra-binary-4','algebra-binary-5','algebra-group-examples-2','algebra-group-examples-1',
    'algebra-group-examples-3','algebra-binary-6',
  ]);
  const semigroup=first[3];
  for(const lang of ['en','zh']) assert.match(semigroup.courseText[lang].hints[0].text,/And\.intro/);
  assert.equal(semigroup.fixtures.valid[0].split('\n')[0],'constructor');
});
test('native engine map matches the new route and only links to valid prerequisite levels',()=>{
  const c=buildCatalog(levels);
  assert.equal(c.size,1);
  const map=courseMapData({levels,catalog:c,drafts:new Map(),lastVisits:new Map(),index:0});
  assert.equal(map.total,levels.length);
  assert.deepEqual(map.worlds.map(w=>w.id),worlds.map(w=>w.id));assert.equal(map.worlds.length,50);
  for (const [i,w] of worlds.entries()) {
    for (const peer of worlds.slice(i+1).filter(p=>p.y===w.y))
      assert.ok(Math.abs(peer.x-w.x)>=map.graph.width,w.name+' overlaps '+peer.name);
  }
  for(const [a,b] of map.graph.edges) assert.ok(map.graph.nodes[a][1] < map.graph.nodes[b][1]);
  const entries=map.worlds.flatMap(w=>w.entries);
  for(const e of entries) for(const ref of e.references) assert.ok(byId.has(ref.id));
  assert.ok(entries.find(e=>e.id==='algebra-lagrange-4').references.some(ref=>ref.id==='algebra-cosets-6'));
});
test('all 33 planned ring, field and module worlds are playable in syllabus order',()=>{
  const planned=[
    'rings','domain','modring','ringmaps','factor-ring','prime-ideals','crt','polynomials','irreducible','fractions',
    'vector-spaces','modules','simple-extensions','field-degree','splitting','finite-fields','galois','cyclotomic','radicals',
    'factorization','pid-modules','localization','noetherian','groebner','spectrum','integral-closure','tensor','local-generators',
    'matrix-rings','quaternions','simple-modules','semisimple','representations',
  ];
  assert.deepEqual(worlds.slice(17).map(world=>world.name),planned);
  for (const name of planned) {
    const chapter=levels.filter(level=>level.worldId==='aa-'+name);
    assert.ok(chapter.length,name+' has no playable lessons');
    assert.equal(new Set(chapter.map(level=>level.title)).size,chapter.length,name);
  }
});
test('bilingual authored levels retain the same proofs, hints and unlocked reference library',()=>{
  const earlier=new Set();
  for(const l of levels) {
    const en=localizeLevel(l,null,'en'),zh=localizeLevel(l,null,'zh');
    assert.equal(en.courseTitle,'Abstract Algebra');assert.equal(zh.courseTitle,'抽象代数');
    assert.notEqual(en.title,zh.title);assert.ok(en.intro && zh.intro && en.conclusion && zh.conclusion,l.id);
    for (const solution of l.solutions) {
      assert.ok(solution.title.en && solution.title.zh && solution.note.en && solution.note.zh,l.id);
      assert.ok(l.fixtures.valid.includes(solution.proof),l.id+' displays an unverified solution');
    }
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
    const earned=model.theorems.filter(f=>!f.localHypothesis);
    assert.equal(earned.length,l.priorTheorems.length,l.id);
    for(const f of earned) assert.ok(earlier.has(f.origin),l.id+' unlocks '+f.name+' too early');
    for(const f of model.theorems.filter(f=>f.localHypothesis)) {
      assert.ok(l.context.some(row=>row.split(':')[0].trim()===f.localHypothesis),l.id+' has no hypothesis for '+f.name);
      assert.ok(f.meaning.zh && f.meaning.en,l.id);
    }
    earlier.add(l.id);
  }
});
test('major supplied theorems display their Lean statements and local names in both languages',()=>{
  for(const [id,name,formula] of [
    ['algebra-noetherian-4','hilbert','Noetherian (PolynomialAlgebra R Unit)'],
    ['algebra-local-generators-1','nakayama','FinitelyGenerated R M'],
    ['algebra-radicals-7','rules.radicals','SolvableByRadicals quinticRat ↔ Solvable5 H'],
  ]) {
    const level=byId.get(id);
    for(const lang of ['zh','en']) {
      const card=levelReference(level,levels,undefined,lang).theorems.find(t=>t.name===name);
      assert.ok(card && card.signature.includes(formula),id);
      assert.equal(card.descriptionLang,lang);
      assert.equal(card.description,card.meaning[lang]);
    }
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

test('all deployed Lean import regions fit the wasm32 address space',async()=>{
  const {catalog}=await import('../dist/packs/catalog.mjs');
  const {tracePack}=await import('../dist/runtime/trace-module.mjs');
  function verify(entries,compressed) {
    const data=gunzipSync(compressed);
    for(const {path,offset,bytes} of entries) {
      assert.equal(data.toString('ascii',offset,offset+5),'olean',path);
      const base=data.readUInt32LE(offset+80);
      assert.ok(base+bytes < 2**32,path+' wraps past the end of the wasm32 address space');
    }
  }
  verify(tracePack.entries,Buffer.from(tracePack.gzip,'base64'));
  for(const pack of catalog.packs) {
    verify(pack.entries,await readFile(new URL('../dist/packs/'+pack.name+'.pack.gz',import.meta.url)));
  }
});

test('every toolbox is scoped to its teaching route and witness arguments are learner input',()=>{
  for(const l of levels) {
    const ops=new Set(l.blocks.map(b=>b.code.split(' ')[0]));
    assert.deepEqual(ops,new Set(l.proofPolicy.tactics),l.id);
    for(const op of ['refine','omega','grind','aesop','exact?','native_decide']) assert.ok(!ops.has(op),l.id);
    for(const b of l.blocks.filter(b=>b.code==='use {arg}')) {
      assert.equal(b.inputKind,'witness');assert.equal(b.args.length,0);
    }
    assert.doesNotMatch(l.fixtures.valid[0],/\b(refine|omega|native_decide|aesop|grind)\b/u,l.id);
    assert.doesNotMatch(JSON.stringify(l.courseText),/\b(refine|omega)\b/u,l.id);
  }
  const first=byId.get('algebra-group-examples-1');
  assert.deepEqual(new Set(first.proofPolicy.tactics),new Set(['use','constructor','exact']));
  assert.ok(first.proofPolicy.startWithWitness);
  const [step]=blocksFromSource('use Int.neg a',first.blocks);
  assert.ok(step.free && step.kind==='brick' && step.argument==='Int.neg a');
});

test('the witness field starts blank, previews typed terms, and cannot erase a placed brick by accident',async()=>{
  const {witnessInput}=await import('../dist/course/proof-controls.js');
  class Input extends EventTarget {
    setAttribute(key,value){ this[key]=value; }
    blur(){this.dispatchEvent(new Event('change'));}
  }
  const doc={createElement:()=>new Input()}, entered=[];
  const start=witnessInput(doc,'','use',(v,free)=>entered.push([v,free]),true);
  assert.equal(start.value,'');
  start.value=' -a ';start.dispatchEvent(new Event('input'));
  assert.deepEqual(entered,[['-a',true]]);
  const placed=witnessInput(doc,'-a','use',(v,free)=>entered.push([v,free]),false);
  placed.value='';placed.blur();assert.equal(placed.value,'-a');assert.equal(entered.length,1);
  placed.value='Int.neg a';placed.blur();assert.deepEqual(entered.at(-1),['Int.neg a',true]);
});
