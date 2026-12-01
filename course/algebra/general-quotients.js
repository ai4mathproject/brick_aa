import {algebraWorld} from './lesson.js';
import {homPrelude} from './theory.js';
import {groupResults} from './foundations.js';
import {subgroupData, sameProductBinders, sameProductGoal, sameProductSteps, quotientOperations} from './quotient-theory.js';

const normal = '{G : Type} [Group G] (N : NormalSub G)';
const chapter = {id:'algebra-quotient-general', title:['正规子群与一般商群','Quotienting by a normal subgroup'],
  description:['用正规性消除代表元的影响，构造自然投影。','Use normality to remove the choice of representatives and construct the projection.'],
  prelude:homPrelude, uses:groupResults, afterUses:subgroupData};

const congruence = algebraWorld({...chapter, lessons:[
  {title:['同一陪集有相同的投影','Project two representatives'], binders:normal+' (a k : G) (hk : N.mem k)',
    goal:'project N a = project N (a * k)', steps:['apply Quotient.sound','use k', 'constructor', 'exact hk', 'rfl'],
    options:{exact:['⟨a, hk, rfl⟩']},invalid:['rfl'],
    intro:['把代表元 a 改为 a*k，k 属于 N。给出商类相等所需的见证。','Replace a representative a by a*k with k in N. Find a witness for equality of their classes.'],
    hint:['SameCoset 的见证记录了右边添上的因子。','The witness in SameCoset is the factor appended on the right.'],
    takeaway:['右乘 N 的元素保持左陪集。','Right multiplication by a member of N preserves the left coset.']},
  {title:['换两个代表元后怎样相乘？','Multiply after changing both representatives'],name:'cosetProductRespects',
    binders:sameProductBinders,goal:sameProductGoal,steps:sameProductSteps,
    options:{exact:['hac','hbd']},invalid:['exact hac'],
    intro:['把 c 写成 a*k，把 d 写成 b*m。为 ab 与 cd 找到同陪集的见证。关键是把 k 移过 b。','Write c as a*k and d as b*m. To compare ab and cd, find the factor produced when moving k past b.'],
    hint:['把 k 移到 b 的右边得到 b⁻¹*k*b。用正规性，再乘上 m。','The factor on the right of b is b⁻¹*k*b. Use normality, then multiply it by m.'],
    takeaway:['正规性让乘积 (aN)(bN)=(ab)N 与两个代表元的选择无关。','Normality makes multiplication on classes independent of both representatives.']},
]});
const congruenceFacts=congruence.map(l=>l.provedTheorem).filter(Boolean);
const projection=algebraWorld({...chapter, uses:[...groupResults], afterUses:[subgroupData,...congruenceFacts.map(f=>f.source),quotientOperations].join('\n\n'),lessons:[
  {number:3,title:['自然投影保持乘法','The projection preserves products'],binders:normal,
    goal:'PreservesMul (project N)',steps:['intro a b','rfl'],options:{exact:['N.unit']},invalid:['exact N.unit'],
    intro:['商群的乘法由代表元计算。证明发送 g 到 gN 的投影是同态。','Evaluate the product on representatives and prove the quotient projection is multiplicative.'],
    hint:['展开保持乘法的目标后，比较两边使用的代表元。','Introduce the two inputs and compare their representatives.'],
    takeaway:['从 G 到 G/N 得到了保持乘法的映射。','The projection from G onto G/N preserves the operation.']},
  {number:4,title:['每个类都有原像','Every class has a preimage'],name:'projectOnto',binders:normal,
    goal:'Function.Surjective (project N)',steps:['intro q','apply onRepresentatives q','intro x','use x', 'rfl'],
    options:{exact:['⟨1, rfl⟩']},invalid:['intro q\nexact ⟨1, rfl⟩'],
    intro:['给定任意商类，要在 G 中选一个原像。','Choose an element of G lying above an arbitrary coset.'],
    hint:['商归纳允许在 q 的一个代表元上证明目标。','Use quotient induction to work with a representative.'],
    takeaway:['商投影是满同态。','The quotient projection is surjective.']},
  {number:5,title:['求自然投影的核','Compute the kernel of the projection'],name:'projectKernel',binders:normal+' (a : G)',
    goal:'project N a = 1 ↔ N.mem a',steps:['constructor','intro h','have e : project N 1 = project N a := h.symm',
      'obtain ⟨k, hk, eq⟩ := (project_eq N 1 a).mp e','rw [one_mul] at eq','exact eq ▸ hk','intro ha',
      'symm','apply (project_eq N 1 a).mpr','use a', 'constructor', 'exact ha', 'exact one_mul a'],
    options:{exact:['h','N.unit']},invalid:['constructor\nintro h\nexact h'],
    intro:['单位元所在的陪集就是 N。由投影等式取出成员见证，再建立逆向蕴含。','The identity coset is N. Recover membership from equality of classes, then prove the converse.'],
    hint:['从 1 到 a 的关系给出 k∈N 和 1*k=a。','Relating 1 to a gives k in N with 1*k=a.'],
    takeaway:['每个正规子群都是某个同态的核。','Every normal subgroup occurs as a kernel.']},
]});
export const generalQuotientLevels=[...congruence,...projection];
export const quotientFoundation=[homPrelude,...groupResults.map(f=>f.source),subgroupData,...congruenceFacts.map(f=>f.source),quotientOperations].join('\n\n');
