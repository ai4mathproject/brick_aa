import {extensionWorld,exercise,factsOf} from './extension-world.js';
import {projectionLesson} from './prime-ideals.js';
import {moduleLaws} from './module-theory.js';
import {integerAction,submoduleRelation,quotientModule} from './module-quotient-theory.js';
import {unitLaws} from './ring-laws.js';
import {coreRingBridge} from './fraction-theory.js';
import {moduleWorld} from './modules.js';
import {idealDefinitions} from './prime-ideal-theory.js';
import {idealProducts} from './tensor-theory.js';
import {equipCoreRing} from './coefficient-rings.js';
import {finiteGenerators,polynomialExpressions} from './noether-theory.js';
import {localizationWorld} from './localization.js';
import {generatorsModulo,localizationRing,linearTerms,tangentBasis,localPlaneUnits,rankObstruction} from './local-generators-theory.js';
import {localizationPairs,localizationMaps,crossForLocalization} from './localization-theory.js';
const localization=[localizationPairs,crossForLocalization,...factsOf(localizationWorld,'localTransitivity').map(f=>f.source),localizationMaps].join('\n\n');
const plane=[finiteGenerators,equipCoreRing,polynomialExpressions,localization,localizationRing,linearTerms,tangentBasis,localPlaneUnits].join('\n\n');
export const localGeneratorsWorld=extensionWorld({key:'local-generators',title:['局部生成元与 Nakayama 引理','Local generators and Nakayama’s lemma'],description:['把生成问题移到剩余域上，用平面原点的两个一次方向算出最少生成元数。','Reduce generation to the residue field and count the two independent first-order directions at the origin.'],
  position:[395,23],requires:['tensor','localization','noetherian'],prelude:[projectionLesson.prelude,projectionLesson.provedTheorem.source,unitLaws,coreRingBridge,moduleLaws,integerAction,submoduleRelation,...factsOf(moduleWorld,'scalarRespectsSub').map(f=>f.source),quotientModule,idealDefinitions,idealProducts,...factsOf(moduleWorld,'moduleQuotientZero').map(f=>f.source),generatorsModulo].join('\n\n'),lessons:[
    exercise(['怎样把生成元从剩余域提升回来？','设 M 为局部环 (R,m) 上的有限生成模，N 由选中的候选向量生成。它们的像张成 M/mM，等价于 M=N+mM。对 Q=M/N，这表示 Q=mQ。Nakayama 引理说明满足这个等式的有限生成 Q 为零。用它证明 N=M。'],
      ['Lift generators from the residue field','Let M be finitely generated over a local ring (R,m), with candidates generating N. Spanning modulo m means M=N+mM, hence Q=mQ for Q=M/N. Nakayama’s lemma forces a finitely generated Q with this property to vanish. Prove N=M.'],
      {name:'liftLocalGenerators',binders:'{R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M] (m : Ideal R) (localRing : IsLocalAt m) (N : Submodule R M) (fin : FinitelyGenerated R M) (spansModulo : ∀ x,∃ a b,N.mem a ∧ IMem m b ∧ x=a+b) (nakayama : NakayamaAt m)',goal:'∀ x,N.mem x',
        hint:['引理用在商模。先交出商模有限生成的证据，再用每个商类等于零读回成员关系。','Apply the lemma to the quotient, prove it is finitely generated, then translate zero classes back into membership.'],takeaway:['M/mM 在剩余域上需要多少个基向量，M 最少就需要多少个生成元。有限生成是应用引理的条件。','The dimension of M/mM over the residue field gives the minimum number of module generators. Finite generation is essential to the lemma.'],
        steps:['have zero := nakayama localRing (ModuleQuotient N) (finiteQuotient N fin) (quotientSurvives N m spansModulo)','intro x','exact (moduleQuotientZero N x).mp (zero (modClass N x))'],invalid:['intro x\nexact fin']}),
    exercise(['原点的局部环','在 k[X,Y] 中倒入所有在 (0,0) 处不为零的分母。所得环中，一个分数若常数项非零，则它的分子也是合法分母，可以求逆。说明在原点消失的理想 m 给出局部环结构。'],
      ['The local ring at the origin','Invert polynomial denominators nonzero at (0,0). A fraction with nonzero constant term has an admissible numerator and hence an inverse. Verify that the ideal m of fractions vanishing at the origin makes the ring local.'],
      {extend:plane,binders:'(K : Type) [Field K]',goal:'IsLocalAt (maximalAt K)',hint:['分开证明 m 是真理想，和 m 外的元素可逆。','Show m is proper and every element outside m is invertible.'],takeaway:['在这个环中，剩余域是 k；用常数项、X 与 Y 的一次项可以在保留商信息的同时做分式运算。','The residue field is k. Constant and linear terms can be computed even for fractions with admissible denominator.'],
        steps:['constructor','exact planeProper','exact planeUnits'],invalid:['exact planeProper']}),
    exercise(['哪些一次项会在 m² 中消失？','把常数项与两个一次系数记录为三元组。两个常数项为零的分数相乘时，乘积的一次系数都为零。若 cX+dY∈m²，分别读回两个系数。'],
      ['Can a linear relation lie in m²?','Record the constant and the two first-order coefficients of a fraction. Products of two fractions with zero constant have no linear term. If cX+dY belongs to m², read both coefficients.'],
      {binders:'{K : Type} [Field K] (c d : K) (h : (idealSquared (maximalAt K)).mem (localScalar K c*localAxis K false+localScalar K d*localAxis K true))',
        goal:'c=0 ∧ d=0',hint:['把一次系数映射应用于给定关系，然后分别读取 dx 与 dy。','Use the linear-term map on m² and submit the two resulting coordinate equations.'],takeaway:['X,Y 在 m/m² 中的类线性无关。乘积失去全部一次项是独立性的原因。','The classes of X and Y are independent in m/m² because products lose both first-order coefficients.'],
        steps:['have zero := squaredVanish h','have jet := (firstOrderCombination c d).symm.trans zero','constructor','exact congrArg Jet.dx jet','exact congrArg Jet.dy jet'],invalid:['constructor\nexact h']}),
    exercise(['为什么这两类也张成？','在原点消失的分子 p 可写成 AX+BY，对多项式表达式逐项验证即可。除以合法分母后仍有这样的表达式。在 m/m² 中，A 与 B 可换成它们在原点的值，因为误差再乘 X 或 Y 就落入 m²。给出这两个标量。'],
      ['Why do these two classes span?','Any polynomial vanishing at the origin has form AX+BY, by induction on polynomial expressions. Division by an admissible denominator preserves such a representation. Modulo m² replace both coefficients by their values at the origin: their differences are in m and are multiplied by X or Y. Give the two scalars.'],
      {binders:'{K : Type} [Field K] (z : PlaneLocal K) (inside : (maximalAt K).mem z)',goal:'∃ c d : K, (idealSquared (maximalAt K)).mem (z + -(localScalar K c*localAxis K false+localScalar K d*localAxis K true))',
        hint:['从 AX+BY 的分解中选择 A、B 的常数项。replaceLocalCoefficients 使用 m·m⊆m² 检查剩余误差。','Choose the constant terms of A and B. The remaining products of two maximal-ideal elements lie in m².'],takeaway:['m/m² 有基 [X],[Y]，维数恰为二。','The classes [X],[Y] form a basis of m/m², of dimension exactly two.'],
        steps:['obtain ⟨a, b, eq⟩ := axesGenerate z inside','use ((firstOrder K).toFun a).val','use ((firstOrder K).toFun b).val','rw [eq]','exact replaceLocalCoefficients a b'],invalid:['use 0\nuse 0\nexact inside']}),
    exercise(['极大理想最少需要几个生成元？','若 m 由单个 t 生成，则 X 和 Y 的一次系数向量都落在 t 的一次系数所张成的一条直线上。这和 (1,0)、(0,1) 独立冲突。另一方面，提升两个基向量得到 X,Y；检验它们确实生成 m。'],
      ['How many generators does the maximal ideal require?','If one t generated m, the linear parts of X and Y would both be multiples of the linear part of t. The vectors (1,0) and (0,1) are independent. Lift the two basis vectors and verify that X,Y do generate m.'],
      {extend:rankObstruction,binders:'(K : Type) [Field K]',goal:'ListGenerates [localAxis K false,localAxis K true] (maximalAt K) ∧ ¬∃ t : PlaneLocal K,(maximalAt K).mem t ∧ ∀ z,(maximalAt K).mem z → ∃ r,z=r*t',
        hint:['上界用有限生成列表，证明下界时拆开假想生成元及其性质。','Use the finite generating list for the upper bound. Unpack the supposed single generator for the lower bound.'],takeaway:['k[X,Y]₍ₓ,ᵧ₎ 的极大理想的最小生成元数为二。Nakayama 还保证 [X],[Y] 的任意两份提升都生成。','The maximal ideal in k[X,Y] localized at (X,Y) needs exactly two generators. Nakayama also allows any lifts of these residue classes.'],
        steps:['constructor','exact planeIdealFinite K','rintro ⟨t, member, generates⟩','exact notOneGenerator t member generates'],invalid:['constructor\nexact planeIdealFinite K']}),
  ],
});
