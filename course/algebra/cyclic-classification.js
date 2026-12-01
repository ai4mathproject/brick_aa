import { algebraWorld } from './lesson.js';
import { groupPrelude } from './theory.js';
import { gpowDefinition } from './cyclic.js';
import { integerSubgroupTheory, integerSubgroupResults, residueTheory } from './residues.js';
import { isomorphismLevels, multiplicativeIsoDefinition } from './isomorphism.js';

const signedTheory = gpowDefinition + `

def signedPower {G : Type} [Group G] (g : G) : Int → G
  | .ofNat k => gpow g k
  | .negSucc k => gpow g⁻¹ (k+1)

theorem walkIntegers {P : Int → Prop} (base : P 0)
    (up : ∀ k, P k → P (k+1)) (down : ∀ k, P k → P (k-1)) : ∀ k, P k := by
  intro k
  cases k with
  | ofNat n =>
    induction n with
    | zero => exact base
    | succ n ih => exact up (Int.ofNat n) ih
  | negSucc n =>
    induction n with
    | zero => exact down 0 base
    | succ n ih => exact down (Int.negSucc n) ih

theorem rightCancelP {G : Type} [Group G] (u v c : G) (h : u*c=v*c) : u=v := by
  have e := congrArg (fun z => z*c⁻¹) h
  change (u*c)*c⁻¹ = (v*c)*c⁻¹ at e
  rw [mul_assoc, mul_assoc, mul_inv, mul_one, mul_one] at e
  exact e

theorem powerNext {G : Type} [Group G] (g:G) : ∀ k : Int, signedPower g (k+1) = signedPower g k * g := by
  intro k
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change 1 = (1*g⁻¹)*g
      rw [one_mul,inv_mul]
    | succ n =>
      have e : Int.negSucc (n+1)+1 = Int.negSucc n := by omega
      rw [e]
      change gpow g⁻¹ (n+1) = (gpow g⁻¹ (n+1) * g⁻¹) * g
      rw [mul_assoc,inv_mul,mul_one]`;
const propagate = `theorem propagateStep {G : Type} [Group G] (g : G) (a b t : Int) (c : G)
    (step : ∀ k : Int, signedPower g (k+t) = signedPower g k * c)
    (sum : signedPower g (a+b) = signedPower g a * signedPower g b) :
    signedPower g (a+(b+t)) = signedPower g a * signedPower g (b+t) := by
  rw [← Int.add_assoc, step, sum, step, mul_assoc]`;
const models = `abbrev PowerIso {G A : Type} [Group G] (op : A → A → A) (F : A → G) : Prop :=
  IsMultiplicativeIso op (· * ·) F
def AllPowers {G : Type} [Group G] (g:G) : Prop := Function.Surjective (signedPower g)
def Period {G : Type} [Group G] (g:G) (k:Int) : Prop := signedPower g k = 1

def finiteExponent {G : Type} [Group G] (g:G) {n : Nat} (a : Fin (n+1)) := signedPower g (a.val : Int)`;
const general = '{G : Type} [Group G] (g : G)';
const onto = ' (generates : AllPowers g)';
const period = ' (periods : ∀ k, Period g k ↔ ((n+1:Nat):Int) ∣ k)';
const chapter = {
  id:'algebra-classification', title:['循环群的分类','Classify cyclic groups'],
  description:['从整数幂映射的核识别循环群，得到数轴与有限钟面两种模型。','Use the kernel of the integer-power map to identify a cyclic group with the integer line or a finite clock.'],
};
const facts = algebraWorld({
  ...chapter, prelude:groupPrelude + '\n\n' + signedTheory + '\n\n' + propagate + '\n\n' + residueTheory + '\n\n' + integerSubgroupTheory
    + '\n\n' + multiplicativeIsoDefinition + '\n\n' + models, uses:integerSubgroupResults,
  lessons:[
    {
      name:'powerPrev', title:['让指数后退一步', 'Take one step backwards in the exponent'],
      intro:['负指数用逆元的自然数次幂定义。powerNext 对任何整数 k 都成立。由它推出 k−1 的幂应如何从第 k 次幂得到。','Negative powers use ordinary powers of the inverse. The rule powerNext is valid at every integer. Derive the rule for a backward step.'],
      hint:['在 k−1 处调用前进一步的公式，使等式右端出现 g，然后从右边消去它。','Apply the forward-step rule at k−1, then cancel the g on the right.'],
      takeaway:['整数指数向前、向后都能递推。','Integer powers support recursion in both directions.'],
      binders:general+' (k : Int)',goal:'signedPower g (k-1) = signedPower g k * g⁻¹',
      steps:['have p := powerNext g (k-1)','have e : k-1+1=k := by omega','rw [e] at p','rw [p, mul_assoc, mul_inv, mul_one]'],
      options:{rw:['← mul_assoc','inv_mul']},invalid:['exact powerNext g k'],
    },
    {
      name:'signedPowerAdd', title:['把整数加法送到群乘法', 'Turn addition of integers into multiplication'],
      intro:['对第二个指数作双向归纳。覆盖零、前进一步和后退一步，就覆盖了包含负数在内的全部指数。','Induct in both directions on the second exponent. Zero, a step forward and a step backward cover all integers, including the negative ones.'],
      hint:['用 walkIntegers。propagateStep 需要选定指数的步长和群中的因子：向前用 1 与 g，向后用 −1 与 g⁻¹。','Use walkIntegers. For propagateStep choose the stride and its group factor: one and g going forwards, minus one and g⁻¹ going backwards.'],
      takeaway:['k ↦ gᵏ 是从整数加法群出发的同态。','The map k ↦ gᵏ is a homomorphism out of the additive integers.'],
      binders:general+' (a : Int)',goal:'∀ b : Int, signedPower g (a+b) = signedPower g a * signedPower g b',
      steps:['apply walkIntegers','rw [Int.add_zero]','exact (mul_one _).symm','intro b ih','exact propagateStep g a b 1 g (powerNext g) ih',
        'intro b ih','exact propagateStep g a b (-1) g⁻¹ (powerPrev g) ih'],
      options:{exact:['one_mul _','ih']},invalid:['intro b\nrfl'],
    },
    {
      name:'equalPowerIff',title:['同一落点与周期', 'Recognize periods from equal destinations'],
      intro:['把 a 次幂写成 a−b 次幂再乘 b 次幂。推导两个幂相等恰好表示它们的指数差是一个周期。','Factor the ath power as the (a−b)th power followed by the bth power. Show that two powers agree exactly when the difference is a period.'],
      hint:['正向用右消去律，反向将周期的值换成单位元。','Cancel the right factor in the forward direction. Replace the period by the identity in the reverse direction.'],
      takeaway:['相同的幂可以通过指数之差是否在核中来判断。','Equality of powers is decided by membership of their exponent difference in the kernel.'],
      binders:general+' (a b : Int)',goal:'signedPower g a = signedPower g b ↔ signedPower g (a-b) = 1',
      steps:['have expand := signedPowerAdd g (a-b) b','have restore : a-b+b=a := by omega','rw [restore] at expand','constructor','intro same',
        'apply rightCancelP _ _ (signedPower g b)','exact expand.symm.trans (same.trans (one_mul _).symm)','intro hz',
        'exact expand.trans ((congrArg (fun z => z * signedPower g b) hz).trans (one_mul _))'],
      options:{exact:['expand','restore']},invalid:['exact Iff.rfl'],
    },
    {
      name:'periodIsSubgroup', title:['周期集合是整数子群', 'The periods form an integer subgroup'],
      intro:['Period g k 表示 g 的第 k 次幂回到单位元。证明两个周期之差仍是周期，即可套用整数子群分类。','Period g k means that the kth power returns to the identity. Show that differences of periods are periods so the integer-subgroup theorem applies.'],
      hint:['若两幂均等于单位元，就能拼出它们彼此相等的证据。','Powers both equal to one are equal to each other.'],
      takeaway:['从整数子群分类知道，所有周期恰好组成某个 mℤ。','By the integer-subgroup classification, the complete set of periods is some mℤ.'],
      binders:general,goal:'IntSub (Period g)',
      steps:['constructor','rfl','intro x y hx hy','apply (equalPowerIff g x y).mp','exact hx.trans hy.symm'],
      options:{exact:['hx','hy']},invalid:['constructor\nrfl\nintro x y hx hy\nexact hx'],
    },
    {
      number:6,name:'powerResidueIff',title:['核决定指数的模数', 'The kernel determines the modulus'],
      intro:['已找到周期集合 mℤ。把两个幂相等的判别化为指数对 m 同余。Lean 对 m=0 的余数约定仍保留原整数。','Suppose the periods are mℤ. Translate equality of two powers into congruence of their exponents modulo m. Remainder modulo zero in Lean leaves its input unchanged.'],
      hint:['先用 equalPowerIff，然后将周期换为整除，最后转换成余数语言。','Use equalPowerIff, rewrite periods as divisibility, then interpret divisibility in terms of remainders.'],
      takeaway:['映到同一群元素的整数，正好是同一模类。','The integers mapping to one element are exactly one residue class.'],
      binders:general+' (m : Nat) (periods : ∀ k, Period g k ↔ (m:Int) ∣ k) (a b : Int)',
      goal:'signedPower g a = signedPower g b ↔ a%(m:Int) = b%(m:Int)',
      steps:['rw [equalPowerIff]','change Period g (a-b) ↔ _','rw [periods, Int.dvd_iff_emod_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero]'],
      options:{rw:['Int.emod_emod']},invalid:['exact periods a'],
    },
    {
      number:7,name:'zeroKernelModel',title:['零核给出无限循环群', 'The zero kernel produces the infinite cyclic model'],
      intro:['当周期集合为 0ℤ，整数指数没有碰撞。结合 g 生成整个群的条件，将幂映射识别为整数加法群到 G 的同构。','If the periods are 0ℤ, exponents never collide. Combine this with generation by g to obtain an isomorphism from the additive integers.'],
      hint:['满射和保持乘法已经就绪。将同像条件化为两个整数模零的余数相等。','Surjectivity and preservation of multiplication are already available. Compare the exponents using remainders modulo zero.'],
      takeaway:['零核时，即使任何指数都允许，仍然恰好每个元素一个整数标签。','With zero kernel, every element has exactly one integer label.'],
      binders:general+onto+' (periods : ∀ k, Period g k ↔ (0:Int) ∣ k)',goal:'PowerIso Int.add (signedPower g)',
      steps:['refine ⟨?_, generates, signedPowerAdd g⟩','intro x y same','have h := (powerResidueIff g 0 periods x y).mp same','simpa using h'],
      options:{exact:['same','generates']},invalid:['exact generates'],
    },
    {
      number:13,title:['从周期核读出元素的阶', 'Recover the order from the period kernel'],
      intro:['所有周期恰为正整数 n+1 的倍数。证明 n+1 本身是一个周期，再排除所有更小的正指数。','The periods are precisely the multiples of the positive integer n+1. Verify that n+1 is a period and exclude every smaller positive exponent.'],
      hint:['每个整数整除自身。如果一个正数 k 是周期，它被 n+1 整除，所以不能小于 n+1。','Every integer divides itself. A positive period k is divisible by n+1, forcing k to be at least n+1.'],
      takeaway:['核的正生成元就是 g 的阶。钟面的大小由首次返回确定。','The positive generator of the kernel is exactly the order of g. The first return determines the size of the clock.'],
      binders:general+' (n : Nat)'+period,
      goal:'Period g (n+1:Int) ∧ ∀ k : Int, 0 < k → k < n+1 → ¬ Period g k',
      steps:['constructor','exact (periods _).mpr (Int.dvd_refl _)','intro k pos small returns','have divisor := (periods k).mp returns','have bound := Int.le_of_dvd pos divisor','omega'],
      options:{exact:['returns','small']},invalid:['constructor\nexact (periods _).mpr (Int.dvd_refl _)\nintro k pos small returns\nexact returns'],
    },
    {
      number:8,name:'liftResiduePower',title:['把任意整数指数换成钟面代表', 'Replace any exponent by its clock reading'],
      intro:['正模数为 n+1，将 k 化为 0 到 n 的代表再取幂。证明结果等于原来的整数次幂，包括负 k 的情形。','For modulus n+1, replace k by a representative between zero and n before exponentiating. Prove the result equals the original power, even for negative k.'],
      hint:['用模类判别把目标化为余数相等。归约后的代表非负，第二次取余不会改变它。','Use the residue criterion. The reduced representative is nonnegative, and reducing twice preserves it.'],
      takeaway:['正模数时，有限钟面上的幂映射保留了全部整数次幂。','The finite clock retains all integer powers when the modulus is positive.'],
      binders:general+' (n : Nat)'+period+' (k : Int)',goal:'finiteExponent g (residue n k) = signedPower g k',
      steps:['change signedPower g _ = signedPower g k','apply (powerResidueIff g (n+1) periods _ _).mpr','have lo := Int.emod_nonneg k (by omega : (n+1:Int) ≠ 0)',
        'change (((k%(n+1:Int)).toNat:Int) % (n+1:Int)) = k % (n+1:Int)','have eq : ((k%(n+1:Int)).toNat:Int) = k % (n+1:Int) := by omega','rw [eq, Int.emod_emod]'],
      options:{exact:['lo','rfl']},invalid:['rfl'],
    },
    {
      number:9,name:'finiteInjective',title:['钟面的指数不会重名', 'Distinct clock labels cannot collide'],
      intro:['两个标准标签 a、b 都小于模数。如果它们的幂相同，证明它们是同一个标签。','Both canonical labels a and b are smaller than the modulus. If their powers agree, prove that they are identical.'],
      hint:['用同余判据取得模数相等，再用两个边界说明取余前后均是原值。','Apply the congruence criterion, then use the bounds to recover the original representatives.'],
      takeaway:['每个群元素至多对应一个标准指数，有限钟面上的幂映射因此是单射。','The uniqueness of reduced representatives gives injectivity of the power map on finite labels.'],
      binders:general+' (n : Nat)'+period,goal:'Function.Injective (finiteExponent g (n:=n))',
      steps:['intro a b same','have eq := (powerResidueIff g (n+1) periods a.val b.val).mp same',
        'rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.isLt), Int.emod_eq_of_lt (by omega) (by exact_mod_cast b.isLt)] at eq',
        'exact Fin.ext (Int.ofNat_inj.mp eq)'],
      options:{exact:['same','eq']},invalid:['intro a b same\nexact same'],
    },
    {
      number:10,name:'finiteOnto',title:['为每个群元素选择一个有限标签', 'Choose a finite label for every element'],
      intro:['g 生成 G，所以能先找到任意整数指数 k。把它缩到钟面内，得到满射需要的有限标签。','Generation gives an integer exponent k for any group element. Reduce that exponent to choose a label in the finite clock.'],
      hint:['用 residue n k 作见证，再用已经证明的代表元取幂公式。','Supply residue n k and use the formula for exponentiating the representative.'],
      takeaway:['钟面映射的满射性来自生成性以及对指数的约化。','Generation and exponent reduction provide surjectivity of the clock map.'],
      binders:general+onto+' (n : Nat)'+period,goal:'Function.Surjective (finiteExponent g (n:=n))',
      steps:['intro y','obtain ⟨k, hk⟩ := generates y','refine ⟨residue n k, ?_⟩','rw [liftResiduePower g n periods, hk]'],
      options:{refine:['⟨0, ?_⟩'],exact:['hk']},invalid:['intro y\nrefine ⟨0, ?_⟩\nrfl'],
    },
    {
      number:11,name:'finiteProduct',title:['沿钟面相加就是相乘', 'Clock addition corresponds to multiplication'],
      intro:['在钟面上相加时会绕回零。证明归约妨碍不了指数加法律。','Adding clock labels may wrap through zero. Prove that this wrap preserves the exponent addition law.'],
      hint:['把右边的乘积折回一个指数和，再比较两边的余数。','Combine the powers on the right, then compare the resulting remainders.'],
      takeaway:['在有限标签上，幂映射也是保持群运算的映射。','The power map on finite labels also preserves the group operation.'],
      binders:general+' (n : Nat)'+period+' (a b : Fin (n+1))',goal:'finiteExponent g (a+b) = finiteExponent g a * finiteExponent g b',
      steps:['change signedPower g ((a+b).val:Int) = signedPower g (a.val:Int) * signedPower g (b.val:Int)','rw [← signedPowerAdd]','apply (powerResidueIff g (n+1) periods _ _).mpr','rw [Fin.val_add, Int.natCast_emod, Int.natCast_add, Int.emod_emod]'],
      options:{rw:['signedPowerAdd']},invalid:['rfl'],
    },
    {
      number:12,title:['给任意循环群选出模型', 'Classify an arbitrary cyclic group'],
      intro:['唯一给定的是 g 生成 G。用整数子群分类找出周期的模数，再按它为零还是正数选择同构的模型。','Your only assumption is that g generates G. Apply the integer-subgroup classification to the periods, then choose the integer line or a finite clock according to the modulus.'],
      hint:['周期是整数子群。m=0 时调用零核结果；m=n+1 时组合钟面的单射、满射和保持运算三条结论。','The periods form an integer subgroup. At m=0 use the zero-kernel result. At m=n+1 assemble injectivity, surjectivity and compatibility with clock addition.'],
      takeaway:['每个循环群都同构于整数加法群或某个正模数的剩余类加法群。','Every cyclic group is isomorphic to the additive integers or a residue-class group of positive modulus.'],
      binders:general+onto,goal:'(∃ F : Int → G, PowerIso Int.add F) ∨ ∃ n : Nat, ∃ F : Fin (n+1) → G, PowerIso (· + ·) F',
      steps:['obtain ⟨m, periods⟩ := integerSubgroupsAreMultiples (periodIsSubgroup g)','cases m',
        'exact Or.inl ⟨signedPower g, zeroKernelModel g generates periods⟩','rename_i n','right',
        'refine ⟨n, finiteExponent g, ?_, ?_, ?_⟩','exact finiteInjective g n periods','exact finiteOnto g generates n periods','exact finiteProduct g n periods'],
      options:{exact:['generates','periods']},invalid:['left\nexact ⟨signedPower g, generates⟩'],
    },
  ],
});

// Give the source domain its additive group law without changing multiplication
// on Lean's integers, which arithmetic lemmas continue to use.
const exponentGroup = `structure WholeStep where
  index : Int

instance : Group WholeStep where
  mul a b := ⟨a.index+b.index⟩
  ofNat := ⟨0⟩
  inv a := ⟨-a.index⟩
  mul_assoc a b c := congrArg WholeStep.mk (Int.add_assoc a.index b.index c.index)
  one_mul a := congrArg WholeStep.mk (Int.zero_add a.index)
  mul_one a := congrArg WholeStep.mk (Int.add_zero a.index)
  inv_mul a := congrArg WholeStep.mk (Int.add_left_neg a.index)
  mul_inv a := congrArg WholeStep.mk (Int.add_right_neg a.index)

def exponentMap {G : Type} [Group G] (g : G) (a : WholeStep) := signedPower g a.index

theorem exponentMapMul {G : Type} [Group G] (g : G) : PreservesMul (exponentMap g) := by
  intro a b
  exact signedPowerAdd g a.index b.index

theorem eraseImageInj {A B C : Type} {p : A → B} (F : C → ImageOf p) (hi : Function.Injective F) :
    Function.Injective (fun x => (F x).val) := fun _ _ e => hi (Subtype.ext e)

theorem eraseImageSurj {A B C : Type} {p : A → B} (F : C → ImageOf p) (hi : Function.Surjective F)
    (hp : Function.Surjective p) : Function.Surjective (fun x => (F x).val) := by
  intro b
  obtain ⟨a, h⟩ := hp b
  obtain ⟨c, e⟩ := hi ⟨b,a,h⟩
  exact ⟨c, congrArg Subtype.val e⟩`;

const firstIso = isomorphismLevels.find(level => level.provedTheorem?.name === 'firstIsomorphism');
const quotientModel = algebraWorld({
  ...chapter, prelude:firstIso.prelude + '\n\n' + signedTheory + '\n\n' + propagate,
  uses:[firstIso.provedTheorem, facts[0].provedTheorem, facts[1].provedTheorem],
  afterUses:exponentGroup,
  lessons:[{
    number:5,title:['把第一同构定理用于幂映射', 'Apply the first isomorphism theorem to powers'],
    intro:['把整数看作以加法为群运算的步数。第一同构定理给出到幂映射的像的同构。现在已知 g 生成整个群，把这个像中的值读回 G，并证明得到双射。','View integers as steps with addition. The first isomorphism theorem identifies the kernel quotient of the power map with its image. Since g generates G, read the values in G and prove they give a bijection.'],
    hint:['取出同构 F、证据 iso 和代表元公式 eval。eraseImageSurj 需要幂映射满射：将 generates 给出的整数 k 装进 WholeStep。最后对 eval 施加 Subtype.val。','Unpack F, iso and the evaluation rule eval. For eraseImageSurj, package the exponent k from generates into WholeStep. Finally apply Subtype.val to eval.'],
    takeaway:['第一同构定理给出了分类的抽象模型。接下来用周期集合在整数直线与有限钟面之间选择具体模型。','The first isomorphism theorem gives the abstract quotient model. Its periods will determine whether to use the integer line or a finite clock.'],
    binders:general+' (generates : Function.Surjective (signedPower g))',
    goal:'∃ f : Quotient (kernelClasses (exponentMap g) (exponentMapMul g)) → G, Function.Injective f ∧ Function.Surjective f ∧ ∀ k : Int, f (Quotient.mk _ ⟨k⟩) = signedPower g k',
    steps:['obtain ⟨F, iso, eval⟩ := firstIsomorphism (exponentMap g) (exponentMapMul g)',
      'refine ⟨fun q => (F q).val, eraseImageInj F iso.injective, ?_, ?_⟩','apply eraseImageSurj F iso.surjective',
      'intro y','obtain ⟨k, hk⟩ := generates y','exact ⟨⟨k⟩, hk⟩','intro k','exact congrArg Subtype.val (eval ⟨k⟩)'],
    options:{exact:['iso.injective','hk'],refine:['⟨Quotient.mk _ ⟨0⟩, ?_⟩']},invalid:['exact firstIsomorphism (exponentMap g) (exponentMapMul g)'],
  }],
});
export const classificationLevels = [...facts.slice(0,4), ...quotientModel, ...facts.slice(4)];
