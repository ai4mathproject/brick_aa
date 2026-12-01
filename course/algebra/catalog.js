import {algebraGraph, worlds} from './map.js';

const tacticNotes = {
  rintro:['引入前提时直接按模式为分量取名。','Introduce a hypothesis and unpack it using a pattern.'],
  unfold:['展开指定的定义，把后续的改写目标露出来。','Expand the named definition to expose the next expression.'],
  change:['将目标写为按定义相等的表达式。','Restate the goal using definitional equality.'],
  funext:['把函数相等转为对每个输入比较输出。','Prove equality of functions pointwise.'],
  omega:['使用上下文中的自然数或整数算术关系。','Use natural-number or integer arithmetic in the context.'],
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
      pages.push({id:level.id,proves:level.provedTheorem?.name,theorems:prior.map(f=>f.origin),definitions:defIds});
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
    levels:pages,tactics,examples:[
      {kind:'calc',title:{zh:'连接两段等式',en:'Chain two equalities'},header:'example (a b c : Nat) (h : a = b) (k : b = c) : a = c := by',body:'calc\n  a = b := h\n  _ = c := k'},
    ]}};
  return levels.map(level=>({...level,authoredCourse}));
}
