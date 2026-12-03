import {withWitnessSyntax} from './student-tools.js';
import { theoremBinders } from '../../ui/theorem-binders.js';

const labels = {
  apply: '应用定理', cases: '分情况', constructor: '构造目标', decide: '用判定算法',
  left: '选择左侧', right: '选择右侧', exact: {zh: '恰好是', en: 'Provide evidence'},
  have: '建立中间结论', intro: '引入假设', obtain: '提取见证',
  rfl: '自反', rw: '改写', simp: '化简', symm: '对称',
  change: '展开目标', show: '展开目标', funext: '逐点证明',
  let:'定义局部对象', simpa:'化简并提交', rename_i:'给分支命名', by_cases:'按条件分类',
  induction:'数学归纳', unfold:'展开定义', contradiction:'排除矛盾',
  rintro:'引入并拆开', rcases: '拆开条件', use: '给出见证', subst: '代入等式',
};

function palette(steps, options = {}) {
  const commands = new Set(steps);
  const taught = new Set(steps.map(step => step.split(' ')[0]));
  if (taught.has('omega') || taught.has('refine')) throw Error('Use an explicit mathematical proof step.');
  for (const [op, args] of Object.entries(options)) {
    if (!taught.has(op)) continue;
    for (const arg of args) {
      commands.add(op === 'rw' ? 'rw [' + arg + ']' : [op, arg].filter(Boolean).join(' '));
    }
  }
  const blocks = new Map();
  for (const line of [...commands].sort()) {
    const [op, ...rest] = line.split(' ');
    const argument = rest.join(' ');
    const code = argument ? op + ' {arg}' : op;
    if (!blocks.has(code)) {
      const caption = labels[op] ?? op;
      blocks.set(code, {
        id: 'algebra-' + op + (argument ? '-arg' : ''), code,
        ...(typeof caption === 'string' ? {label: caption} : {label: caption.zh, labels: caption}),
        ...(argument ? {args: []} : {}),
      });
    }
    if (op === 'use') blocks.get(code).inputKind = 'witness';
    else if (argument) blocks.get(code).args.push(argument);
  }
  return [...blocks.values()];
}

const courseTitle = ['抽象代数', 'Abstract Algebra'];
const chapters = {
  'algebra-fibers': ['用函数值划分元素，再把函数定义在等价类上。', 'Group inputs by their image and descend a function to equivalence classes.'],
  'algebra-operations': ['通过运算与反例，辨认结合律和单位元所起的作用。', 'Test operations and counterexamples to identify the roles of associativity and identity.'],
  'algebra-group': ['在乘积中移动括号、消去相邻的逆元，解出群方程。', 'Reassociate products and cancel adjacent inverses to solve group equations.'],
  'algebra-cosets': ['用子群判别法构造子群，再用陪集把群分成等大的部分。', 'Use the subgroup test, then partition a group into cosets of equal size.'],
  'algebra-hom': ['考察同态的核，并把同态分解成经过商的映射。', 'Identify the kernel of a homomorphism and factor the map through a quotient.'],
  'algebra-actions': ['追踪一个点的轨道，找出让它保持原位的群元素。', 'Trace the orbit of a point and identify the group elements that fix it.'],
  'algebra-counting': ['把轨道和 Sylow 子群的计数条件用于具体的有限群。', 'Apply orbit counts and Sylow counting conditions to examples of finite groups.'],
};

export function algebraWorld({ id, title, description = chapters[id], prelude = '', uses = [], afterUses = '', lessons }) {
  const imported = [prelude, ...uses.map(fact => fact.source), afterUses].filter(Boolean).join('\n\n');
  const chapterFacts = [];
  const extensions = [];
  let activePrefix = imported, packedFacts = 0;
  return lessons.map((lesson, index) => {
    if (lesson.extend) {
      activePrefix = [activePrefix, ...chapterFacts.slice(packedFacts).map(f => f.source), lesson.extend].filter(Boolean).join('\n\n');
      packedFacts = chapterFacts.length;
      extensions.push(lesson.extend);
    }
    const levelId = id + '-' + (lesson.number ?? index + 1);
    const signature = [lesson.binders, ':', lesson.goal].filter(Boolean).join(' ');
    const body = lesson.steps.join('\n');
    const alternatives = (lesson.alternatives ?? []).map(route => ({
      title:{zh:route.title[0],en:route.title[1]}, note:{zh:route.note[0],en:route.note[1]}, proof:route.steps.join('\n'),
    }));
    const librarySource = [prelude, afterUses, ...extensions, lesson.prelude].filter(Boolean).join('\n\n');
    const stepHints = lesson.steps.map((step, n) => ({
      trigger: 'help', anchor: 'toolbox', kind: 'example',
      text: step, sourcePrefix: lesson.steps.slice(0, n).join('\n'),
    }));
    const courseText = {};
    for (const [i, lang] of ['zh', 'en'].entries()) {
      courseText[lang] = {
        courseTitle: courseTitle[i], worldTitle: title[i], worldDescription: description[i],
        title: lesson.title[i], intro: lesson.intro[i], conclusion: lesson.takeaway[i],
        hints: [
          {trigger: 'help', anchor: 'stage', kind: 'text', text: lesson.hint[i]},
          ...stepHints,
        ],
      };
    }
    const theoremHeader = 'theorem brickChallenge ' + signature + ' := by';
    const declaration = lesson.name && lesson.name + ' ' + signature;
    const provedTheorem = declaration && {
      name: lesson.name, declaration, signature: declaration, origin: levelId,
      source: 'theorem ' + declaration + ' := by\n' + lesson.steps.map(s => '  ' + s).join('\n'),
    };
    const levelPrelude = [activePrefix, ...chapterFacts.slice(packedFacts).map(fact => fact.source), lesson.prelude].filter(Boolean).join('\n\n');
    const prefix = lesson.prelude || lesson.packFull ? levelPrelude : activePrefix;
    const level = {
      id: levelId, gameId: 'algebra', gameTitle: courseTitle[0], world: title[0],
      courseText, ...courseText.zh, courseLocale: 'zh', context: theoremBinders(theoremHeader),
      statement: lesson.goal, theoremHeader, blocks: palette(lesson.steps, lesson.options),
      proofPolicy: {tactics:[...new Set(lesson.steps.map(step => step.split(' ')[0]))],
        startWithWitness: lesson.steps[0].startsWith('use ')},

      prelude:withWitnessSyntax(levelPrelude), packPrelude: prefix ? withWitnessSyntax(prefix) : '',
      fixtures: {valid: [body, ...alternatives.map(route => route.proof)], invalid: [...new Set(['skip', ...(lesson.invalid ?? [])])]},
      solutions: [{title:{zh:'参考证明', en:'Reference proof'},
        note:{zh:lesson.hint[0], en:lesson.hint[1]}, proof:body}, ...alternatives],
      priorTheorems: [...uses, ...chapterFacts], librarySource, provedTheorem,
    };
    if (provedTheorem) chapterFacts.push(provedTheorem);
    return level;
  });
}
