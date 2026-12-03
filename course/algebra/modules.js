import {extensionWorld,exercise} from './extension-world.js';
import {ringLaws,unitLaws} from './ring-laws.js';
import {ringMapping} from './ring-mapping-theory.js';
import {coreRingBridge} from './fraction-theory.js';
import {moduleLaws} from './module-theory.js';
import {integerAction,submoduleRelation,quotientModule,paritySequence} from './module-quotient-theory.js';
import {residueTheory} from './residues.js';

export const moduleEnvironment=[ringLaws,unitLaws,ringMapping,coreRingBridge,moduleLaws].join('\n\n');
const moduleBinders='{R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]';
export const moduleWorld=extensionWorld({
  key:'modules',title:['模、商模与正合列','Modules, quotients and exact sequences'],
  description:['把标量从域换成环，检验生成与自由，再亲证整数短正合列为何不分裂。','Replace field scalars with ring scalars, distinguish generation from freeness, and test splitting of an integer exact sequence.'],
  position:[395,19],requires:['vector-spaces','ringmaps'],prelude:moduleEnvironment+'\n\n'+integerAction+'\n\n'+submoduleRelation,lessons:[
    exercise(['把标量从域换成环','左 R 模是一个加法阿贝尔群，环元素从左边作用。单位元保持向量，作用对两种加法都分配，并满足 (rs)x=r(sx)。比较 r 作用于 x+y 与 (r+s) 作用于 x 的结果。','拆开目标后，分别选择对向量相加与对标量相加的分配律。','保留了向量空间的线性法则。环里的非零标量可以没有逆元。'],
      ['Replace field scalars by ring scalars','A left R-module is an additive abelian group with a left scalar action. One fixes every vector, scalars distribute over both additions, and (rs)x=r(sx). Expand r acting on x+y and r+s acting on x.','Split the goal and choose vector or scalar distributivity for each part.','The linear laws remain, while nonzero ring scalars can lack inverses.'],
      {binders:moduleBinders+' (r s : R) (x y : M)',goal:'r • (x+y)=r • x+r • y ∧ (r+s) • x=r • x+s • x',
        steps:['constructor','exact LeftModule.smul_add r x y','exact LeftModule.add_smul r s x'],invalid:['constructor\nexact LeftModule.add_smul r s x']}),
    exercise(['负的整数倍从哪里来？','一个加法阿贝尔群自动带有整数标量作用。signedCopies 用重复加法定义正倍数，用相反数定义负倍数。现在计算 (−2)·x。','先展开为两个 x 之和的相反数，再消去加法单位元。','重复加法与取负给出整数模的结构，整数乘法对应重复缩放。'],
      ['Where do negative scalar multiples come from?','Any additive abelian group carries an integer action. signedCopies uses repeated addition for positive scalars and an additive inverse for negative ones. Compute (−2)·x.','Expand the two copies and simplify the initial zero.','Repeated addition and negation define the integer module structure; multiplication of integers corresponds to repeated scaling.'],
      {binders:'{M : Type} [AdditiveGroup M] (x : M)',goal:'signedCopies (-2) x = -(x+x)',
        steps:['change -((0+x)+x) = -(x+x)','rw [AdditiveGroup.zero_add]'],invalid:['exact AdditiveGroup.neg_add x']}),
    exercise(['左作用与右作用的顺序','在 R 自己身上，左标量作用由左乘给出。先作用 s，再作用 r，合成的是哪个标量？从右边作用时先右乘 r 再右乘 s，则得到右乘 rs。写出这两条式子。','左作用用 mul_smul 的反方向。右正则作用直接使用乘法结合律。','当环不交换时必须指明使用左模还是右模。'],
      ['Track the side of a scalar action','On R itself, left scalars act by left multiplication. Which scalar results from first acting by s and then by r? Acting on the right by r and then s gives right multiplication by rs. Verify both orders.','Reverse mul_smul on the left and use associativity for the right regular action.','The side matters for modules over noncommutative rings.'],
      {binders:moduleBinders+' (r s a : R) (x : M)',goal:'r • (s • x)=(r*s) • x ∧ (a*r)*s=a*(r*s)',
        steps:['constructor','exact (LeftModule.mul_smul r s x).symm','exact RingLaws.mul_assoc a r s'],invalid:['constructor\nexact LeftModule.mul_smul r s x']}),
    exercise(['商模里的标量乘法良定义吗？','子模 U 对加法、相反数和任意标量作用封闭。若 x=y+u 且 u∈U，则 x 与 y 在 M/U 中相同。缩放两边后，自己选择新的误差。','新的误差是 r·u，使用子模的标量封闭性。','缩放与代表无关，所以 r[x]=[rx] 给出商模的标量乘法。'],
      ['Does scaling descend to a quotient module?','A submodule U is closed under sums, negatives and scalar action. If x=y+u for u∈U, their classes in M/U agree. After scaling, supply a new error.','Use the error r·u and closure under scalars.','Scaling is independent of the representative; r[x]=[rx] defines the quotient module action.'],
      {name:'scalarRespectsSub',binders:moduleBinders+' (U : Submodule R M) (r : R) {x y : M} (h : ModSub U x y)',goal:'ModSub U (r • x) (r • y)',
        steps:['obtain ⟨u, hu, eq⟩ := h','use r • u','constructor','exact U.scalar r hu','rw [eq, LeftModule.smul_add]'],invalid:['obtain ⟨u, hu, eq⟩ := h\nuse u\nconstructor\nexact hu\nrw [eq]']}),
    exercise(['商模的零类是谁？','选择一个代表 x。证明它的类为零正好表示 x 属于 U。这个判别法也说明商投影的核是什么。','从 Quotient.exact 中提取误差。反向用 x 自己作误差。','商投影是满的模同态，核就是 U。'],
      ['Identify the zero class','For a representative x, prove that its quotient class is zero exactly when x belongs to U. This also identifies the kernel of the projection.','Use Quotient.exact to extract the error. In the reverse direction choose x itself.','The quotient projection is a surjective module map with kernel U.'],
      {extend:quotientModule,name:'moduleQuotientZero',binders:moduleBinders+' (U : Submodule R M) (x : M)',goal:'modClass U x=modClass U 0 ↔ U.mem x',
        steps:['constructor','intro eq','obtain ⟨u, hu, close⟩ := Quotient.exact eq','rw [AdditiveGroup.zero_add] at close','rw [close]','exact hu','intro hx','apply Quotient.sound','use x','constructor','exact hx','exact (AdditiveGroup.zero_add x).symm'],invalid:['constructor\nintro h\nexact h']}),
    exercise(['单个生成元也可能有关系','模 2 的数作为整数模，标量 r 先取余数再相乘。任意 x 都由 [1] 生成，但标量 2 和 0 作用在 [1] 上完全相同。分别证明张成与这个关系。','要得到 x，可以取它的标准代表作为整数标量。第二个等式是有限乘法。','生成元 [1] 有关系 2[1]=0。一般模的生成集可以缺少线性无关性。'],
      ['A generator can carry a relation','In the integer module Z/2 a scalar acts by reducing modulo two and multiplying. Show that [1] generates every element, but the two scalars 2 and 0 act identically on [1].','Choose the standard representative of x as the integer scalar. Then check the finite relation.','The generator [1] has the relation 2[1]=0. A generating set of a module can be dependent.'],
      {extend:residueTheory+'\n\n'+paritySequence,goal:'(∀ x : Fin 2, ∃ r : Int, r • (1:Fin 2)=x) ∧ (2:Int) • (1:Fin 2)=(0:Int) • (1:Fin 2)',
        steps:['constructor','intro x','use (x.val:Int)','change parityMap.run x.val * 1=x','rw [readNaturalTwo, Fin.mul_one]','rfl'],invalid:['constructor\nintro x\nuse 0\nrfl']}),
    exercise(['像恰好是下一个映射的核','正合是相邻两箭头在中间满足“前一个像等于后一个核”。对 ℤ 经乘 2 到 ℤ 再取模 2，逐个整数说明“来自乘 2”等价于“取模后为零”。','parityZero 把取余条件改为整除。两个方向都要交出整数见证。','这两个映射在中间项 ℤ 正合。像包含于核只证明了等价式的一半。'],
      ['Image equals the next kernel','Exactness at the middle term means that the image of the incoming map equals the kernel of the outgoing map. For doubling followed by reduction modulo two, prove the two membership conditions equivalent for each integer.','Translate the zero remainder to divisibility with parityZero. Supply a witness in each direction.','Doubling followed by reduction is exact at the middle copy of ℤ. Inclusion in the kernel alone proves only half of exactness.'],
      {name:'doublingExact',binders:'(x : Int)',goal:'(∃ a, doubleMap.run a=x) ↔ parityMap.run x=0',
        steps:['rw [parityZero]','constructor','rintro ⟨a, eq⟩','use a','exact eq.symm','rintro ⟨a, eq⟩','use a','exact eq.symm'],invalid:['constructor\nrintro ⟨a, eq⟩\nexact eq']}),
    exercise(['把两端也接起来','要得到短正合列 0→ℤ→ℤ→ℤ/2→0，还要证明开头的加倍单射，结尾的模 2 映射满射。','整数域中可消去左因子 2。对末端的每个读数仍取它的整数代表。','三处的正合性都已验证。短正合尚未保证存在相反方向的模同态截面。'],
      ['Complete the two ends','For a short exact sequence 0→ℤ→ℤ→ℤ/2→0, verify that doubling is injective and the last map is surjective.','Cancel the nonzero factor 2. For surjectivity use the integer representative of each reading.','All three positions are exact. Splitting additionally requires a module-map section.'],
      {prelude:'theorem doublingFactorNonzero : (2:Int)≠0 := by decide',goal:'Function.Injective doubleMap.run ∧ Function.Surjective parityMap.run',
        steps:['constructor','intro a b eq','exact Int.eq_of_mul_eq_mul_left doublingFactorNonzero eq','intro y','use (y.val:Int)','exact readNaturalTwo y'],invalid:['constructor\nintro a b eq\nexact eq']}),
    exercise(['这条短正合列分裂吗？','若有整数模截面 s，则 s([1])+s([1])=s([0])=0。在整数中这迫使 s([1])=0，再把它投回模 2。哪一条截面条件被破坏？','从线性映射保持加法开始，最后在 [1] 处使用截面的右逆条件。','这条短正合列不分裂。不存在把非零二阶元素按加法规律嵌入 ℤ 的方法。'],
      ['Does the short exact sequence split?','If an integer-module section s existed, s([1])+s([1])=s([0])=0. In the integers this forces s([1])=0. Project back modulo two. Which right-inverse requirement fails?','Start with additivity of s and finish with the section law evaluated at [1].','This short exact sequence does not split. An additive embedding cannot send a nonzero element of order two into ℤ.'],
      {goal:'¬ ∃ s : LinearMap Int (Fin 2) Int, ∀ a, parityMap.run (s.run a)=a',
        steps:['apply Not.intro','rintro ⟨s, sectionLaw⟩','have doubled := s.add 1 1','change s.run 0=s.run 1+s.run 1 at doubled','rw [mapZeroToZero] at doubled','have dies := twoEqualCopies _ doubled.symm','have back := sectionLaw 1','rw [dies] at back','exact zeroNotOneModTwo back'],invalid:['apply Not.intro\nrintro ⟨s, sectionLaw⟩\nexact zeroNotOneModTwo (sectionLaw 1)']}),
  ],
});
