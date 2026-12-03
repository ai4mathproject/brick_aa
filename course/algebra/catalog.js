import {algebraGraph, worlds} from './map.js';
import {givenTheoremCards} from './given-theorems.js';

const tacticNotes = {
  exact:['当 h 的类型恰好是当前目标时，用 exact h 关闭这个目标。','When the type of h matches the current goal, exact h closes that goal.'],
  constructor:['选择当前目标的一个构造子。对合取 P ∧ Q，它应用 And.intro，分别留下证明 P 和证明 Q 的目标。','Select a constructor of the goal. For a conjunction P ∧ Q this applies And.intro and leaves P and Q as separate goals.'],
  use:['输入一个对象作为见证。Lean 会把这个对象代入待证条件；接下来要说明它确实满足条件。','Enter a witness. Lean substitutes it into the goal, then asks you to prove the resulting property.'],
  rintro:['引入前提时直接按模式为分量取名。','Introduce a hypothesis and unpack it using a pattern.'],
  unfold:['展开指定的定义，把后续的改写目标露出来。','Expand the named definition to expose the next expression.'],
  change:['将目标写为按定义相等的表达式。','Restate the goal using definitional equality.'],
  funext:['把函数相等转为对每个输入比较输出。','Prove equality of functions pointwise.'],
  subst:['用等式在目标和假设里代入变量。','Substitute a variable using an equality.'],
  rename_i:['给当前分支的匿名局部证据取名。','Name otherwise inaccessible local hypotheses.'],
  simpa:['化简给定证据和目标，再比较二者。','Simplify the given evidence and the goal, then compare them.'],
  let:['为表达式指定一个局部名字。','Give an expression a local name.'],
};

export function assembleCourse(groups) {
  const ids = new Set(), theorems = new Map(), definitions = new Map(), pages = [], levels = [];
  for (const world of worlds) {
    const lessons=groups[world.name];
    if (!lessons?.length) throw Error('Empty teaching world: '+world.name);
    for(const original of lessons) {
      if (ids.has(original.id)) throw Error('Duplicate course level: '+original.id);
      const prior=original.priorTheorems.filter(fact=>ids.has(fact.origin));
      const defIds=[];
      if(original.librarySource) {
        if (!definitions.has(original.librarySource)) {
          definitions.set(original.librarySource,{id:'environment-'+original.id,name:'Lean',label:'Lean',
            signature:original.librarySource,meaning:{zh:'本关使用的课程定义与引理。',en:'Course definitions and lemmas in this environment.'}});
        }
        defIds.push(definitions.get(original.librarySource).id);
      }
      const text={};
      for (const [lang,label,intro] of [['zh',world.zh,world.zhIntro],['en',world.en,world.enIntro]]) {
        text[lang]={...original.courseText[lang],worldTitle:label,worldDescription:intro};
      }
      const level={...original,...text.zh,courseText:text,world:world.id,worldId:world.id,priorTheorems:prior};
      levels.push(level);
      const given=givenTheoremCards(level);
      for (const card of given) theorems.set(card.id,card);
      pages.push({id:level.id,proves:level.provedTheorem?.name,
        theorems:[...prior.map(f=>f.origin),...given.map(f=>f.id)],definitions:defIds});
      if (level.provedTheorem) {
        const {name,origin,signature,declaration}=level.provedTheorem;
        theorems.set(origin,{id:origin,name,origin,signature,declaration,meaning:{zh:text.zh.conclusion,en:text.en.conclusion}});
      }
      ids.add(original.id);
    }
  }
  const tactics=Object.entries(tacticNotes).map(([name,[zh,en]])=>({id:name,name,meaning:{zh,en}}));
  const authoredCourse={id:'algebra',language:'zh',graph:algebraGraph,library:{
    rewritePractice:'algebra-functions-2',theorems:[...theorems.values()],definitions:[...definitions.values()],
    levels:pages,tactics,examples:[]}};
  return levels.map(level=>({...level,authoredCourse}));
}
