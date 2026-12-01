import { algebraWorld } from './lesson.js';
import { groupPrelude } from './theory.js';
import { groupConstructor } from './group-examples.js';

const chapter = {
  id:'algebra-residues',title:['整数与模 n 加法', 'Integers and addition modulo n'],
  description:['把数轴卷成钟面，用带符号的倍数和最小正元研究生成与周期。','Wrap the integer line onto a clock. Use signed multiples and least positive elements to study generation and periods.'],
};

// n + 1 is the positive modulus; taking the integer remainder before toNat
// retains the meaning of negative representatives.
export const residueTheory = `def residue (n : Nat) (z : Int) : Fin (n+1) :=
  ⟨(z % (n+1:Int)).toNat, by
    have hp : 0 < (n+1:Int) := by omega
    have lo := Int.emod_nonneg z (by omega : (n+1:Int) ≠ 0)
    have hi := Int.emod_lt_of_pos z hp
    omega⟩

theorem residueValue (n : Nat) (z : Int) :
    ((residue n z).val : Int) = z % (n+1:Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero n)))

theorem standardReading (n : Nat) (a : Fin (n+1)) :
    (a.val : Int) % ((n+1:Nat):Int) = a.val :=
  Int.emod_eq_of_lt (Int.ofNat_nonneg _) (Int.ofNat_lt.mpr a.isLt)`;

const infinite = algebraWorld({
  ...chapter,
  lessons:[
    {
      title:['反向一步也能生成整数', 'Generate the integers by stepping backwards'],
      intro:['从 0 出发，每次沿 −1 移动。允许整数倍步数，证明任意位置都能到达。再判断只准自然数倍正向步长 1 时能否到 −1。','Start at zero and take steps of −1. With signed step counts, reach any target. Then test whether a natural number of steps of +1 can reach −1.'],
      hint:['到 x 时选择步数 −x。自然数转为整数后总是非负。','Use −x as the signed count for x. A natural count coerced to an integer is nonnegative.'],
      takeaway:['生成子群要允许取逆。在整数加法群里，整数次幂对应带符号的倍数。','Generated subgroups allow inverses. For additive integers, integer powers become signed multiples.'],
      binders:'', goal:'(∀ x : Int, ∃ k : Int, k * (-1) = x) ∧ ¬ ∃ k : Nat, (k : Int) = -1',
      steps:['constructor','intro x','use -x','rw [Int.mul_neg_one, Int.neg_neg]','intro claimed','obtain ⟨k, hk⟩ := claimed','have nonneg := Int.ofNat_nonneg k','rw [hk] at nonneg','exact (Int.not_le_of_gt (Int.negSucc_lt_zero 0)) nonneg'],
      options:{rw:['Int.neg_one_mul']},invalid:['constructor\nintro x\nuse x\nrw [Int.mul_neg_one]\nrfl'],
    },
    {
      title:['数轴装不进有限名单', 'No finite list covers the integer line'],
      intro:['给任意一张有限整数表，构造比表中所有数都大的整数。这给出了名单之外的一个点。','Given any finite list of integers, build an integer larger than every entry. It witnesses a point missing from the list.'],
      hint:['roof 递归取表项与零的最大值。给它加一，比名单中任一项都大。','The recursive roof takes the maximum of the list entries and zero. Add one to move strictly beyond any listed integer.'],
      takeaway:['与四个旋转的有限枚举不同，每张整数表都遗漏某个元素。','Every list of integers misses an element, unlike the exhaustive list of four square rotations.'],
      prelude:`def roof : List Int → Int
  | [] => 0
  | a :: xs => max a (roof xs)
theorem memberBelowRoof {x : Int} {xs : List Int} (h : x ∈ xs) : x ≤ roof xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with eq | ht
    · exact eq ▸ Int.le_max_left _ _
    · exact Int.le_trans (ih ht) (Int.le_max_right _ _)`,
      binders:'', goal:'∀ xs : List Int, ∃ b : Int, ∀ x ∈ xs, x < b',
      steps:['intro xs','use roof xs + 1','intro x hx','apply Int.lt_add_one_of_le','exact memberBelowRoof hx'],
      options:{exact:['hx']},invalid:['intro xs\nuse 0\nintro x hx\nexact memberBelowRoof hx'],
    },
  ],
});

const modular = algebraWorld({
  ...chapter, prelude:groupPrelude + '\n\n' + groupConstructor + '\n\n' + residueTheory,
  lessons:[
    {
      number:3,title:['把 −7 放上六格钟面', 'Put −7 on the six-hour clock'],
      intro:['residue n 把整数化为模 n+1 的标准代表。选一个 0 到 5 的数，既代表 −7，又与 1 相加回到零。','The function residue n computes the canonical representative modulo n+1. Choose a residue of −7 that also adds to 1 to give zero on the six-hour clock.'],
      hint:['从 −7 加两整圈共 12 步，检查所得读数。','Advance two full turns from −7 and check the resulting reading.'],
      takeaway:['模运算先取非负余数，然后才把余数放入有限类型。','Reduction takes the nonnegative remainder before storing it in a finite type.'],
      binders:'',goal:'∃ a : Fin 6, residue 5 (-7) = a ∧ a + 1 = 0',
      steps:['use 5','constructor','rfl','rfl'],options:{},invalid:['use 0\nconstructor\nrfl'],
    },
    {
      number:4,title:['换代表以后仍能相加', 'Add independently of representatives'],
      intro:['两对整数分别给出同样的模数读数。证明先换代表再相加仍有相同余数。','Two pairs of integers give matching remainders for a common modulus. Show that replacing both representatives preserves the remainder of their sum.'],
      hint:['用 Int.add_emod 展开两个和，然后在展开的表达式中替换代表的余数。','Use Int.add_emod on both sums and substitute equal remainders.'],
      takeaway:['加法尊重同余关系，所以可以在剩余类上定义。','Addition respects congruence, making it well defined on residue classes.'],
      binders:'(n : Nat) (a b c d : Int) (ha : a % (n+1:Int) = c % (n+1:Int)) (hb : b % (n+1:Int) = d % (n+1:Int))',
      goal:'(a+b) % (n+1:Int) = (c+d) % (n+1:Int)',
      steps:['rw [Int.add_emod a b, Int.add_emod c d]','rw [ha, hb]'],options:{rw:['ha','← hb']},invalid:['exact ha'],
    },
    {
      number:5,name:'sameResidueIff',title:['两次读数何时相等？', 'When do two integers have the same reading?'],
      intro:['消去标准代表的包装，把两个类相等翻译成一个整除条件。','Remove the finite-type wrapper and express equality of two residue classes as a divisibility condition.'],
      hint:['差的余数为零正是可整除。余数都非负，所以转为自然数不会丢掉信息。','A zero remainder characterizes divisibility. Both remainders are nonnegative, so converting them to natural numbers preserves equality.'],
      takeaway:['两个整数的差是模数的倍数，恰好等价于它们表示同一类。','Two integers give one class exactly when their difference is a multiple of the modulus.'],
      binders:'(n : Nat) (x y : Int)',goal:'residue n x = residue n y ↔ (n+1:Int) ∣ x-y',
      steps:['rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]','constructor','intro eq',
        'rw [← residueValue n x, ← residueValue n y, eq]','intro eq','apply Fin.ext','exact congrArg Int.toNat eq'],
      options:{apply:['Fin.ext']},invalid:['rfl'],
    },
    {
      number:6,title:['找出投影中读作零的整数', 'Find the zero fiber of reduction'],
      intro:['把零当作第二个代表，找出所有在钟面上显示零的原像。','Use zero as the second representative to identify the entire preimage of the zero class.'],
      hint:['上一关可取 y=0。化简 x−0 即可。','Specialize the previous criterion at y=0 and simplify x−0.'],
      takeaway:['自然投影的核由模数的全部整数倍构成。','The kernel of the natural projection consists of the integer multiples of the modulus.'],
      binders:'(n : Nat) (x : Int)',goal:'residue n x = residue n 0 ↔ (n+1:Int) ∣ x',
      steps:['rw [sameResidueIff]','rw [Int.sub_zero]'],options:{rw:['Int.sub_self']},invalid:['exact sameResidueIff n 0 x'],
    },
    {
      number:7,name:'clockComm',title:['换顺序再取余', 'Swap the summands before reducing'],
      intro:['证明任意正模数的钟面加法交换。Fin.ext 允许比较标准代表。','Prove commutativity of clock addition for any positive modulus by comparing representatives with Fin.ext.'],
      hint:['Fin.val_add 把有限数的和还原为自然数加法后取余。','Fin.val_add computes a finite sum by ordinary addition followed by a remainder.'],
      takeaway:['自然数加法的交换律传给每个钟面。','Commutativity descends from ordinary sums to every clock.'],
      binders:'{n : Nat} (a b : Fin (n+1))',goal:'a + b = b + a',
      steps:['apply Fin.ext','rw [Fin.val_add, Fin.val_add]','rw [Nat.add_comm]'],options:{exact:['rfl']},invalid:['rfl'],
    },
    {
      number:8,name:'clockAssoc',title:['两次折回钟面', 'Remove intermediate reductions'],
      intro:['分别计算 (a+b)+c 与 a+(b+c)。临时的取余并不改变最终读数。','Compare (a+b)+c and a+(b+c). Remove the intermediate reduction in each expression.'],
      hint:['展开各个和的代表，分别消去内部的两种取余，再用自然数结合律。','Expand the representatives, remove the inner remainders, then reassociate the natural sum.'],
      takeaway:['钟面上的加法仍满足结合律。','Clock addition inherits associativity.'],
      binders:'{n : Nat} (a b c : Fin (n+1))',goal:'(a+b)+c = a+(b+c)',
      steps:['apply Fin.ext','simp only [Fin.val_add]','rw [Nat.mod_add_mod, Nat.add_mod_mod]','rw [Nat.add_assoc]'],
      options:{rw:['Nat.add_comm']},invalid:['rfl'],
    },
    {
      number:9,name:'clockInverse',title:['哪个读数可以撤销 a？', 'Which reading cancels a?'],
      intro:['钟面上的负号表示模意义的取负。把加上 −a 写成减去 a，并证明得到零。','Clock negation returns the opposite residue. Express adding −a as a subtraction and establish its value.'],
      hint:['逆向使用 Fin.sub_eq_add_neg 可以看到 a−a。','Read Fin.sub_eq_add_neg backwards to expose a−a.'],
      takeaway:['每个剩余类都有加法逆元。','Every residue has an additive inverse.'],
      binders:'{n : Nat} (a : Fin (n+1))',goal:'a + -a = 0',
      steps:['rw [← Fin.sub_eq_add_neg]','exact Fin.sub_self'],options:{exact:['Fin.add_zero a']},invalid:['exact Fin.add_zero a'],
    },
    {
      number:10,title:['装配一般的剩余类群', 'Assemble the residue-class group'],
      intro:['给任意正模数 n+1 交出一个群结构。选择加法、零和取负，再用先前的结果验证群公理。','For every positive modulus n+1, supply a group structure. Choose addition, zero and negation, then verify the group axioms from your preceding results.'],
      hint:['左逆律可先交换两个加数，再使用 clockInverse。','For the left inverse law, commute the two summands before applying clockInverse.'],
      takeaway:['包括只有一个元素的模 1 情形，每个正模数都给出一个阿贝尔加法群。','Every positive modulus gives an abelian additive group, including the one-element group modulo one.'],
      binders:'(n : Nat)',goal:'∃ s : Group (Fin (n+1)), s.mul = (· + ·) ∧ s.ofNat = 0 ∧ s.inv = Neg.neg ∧ ∀ a b, s.mul a b = s.mul b a',
      steps:['apply assembleCommutativeGroup (· + ·) 0 Neg.neg',
        'exact clockAssoc','exact Fin.zero_add','exact Fin.add_zero','intro a','change -a + a = 0','rw [clockComm (-a) a]','exact clockInverse a','exact clockInverse','exact clockComm'],
      options:{exact:['clockAssoc','clockInverse']},invalid:['apply assembleCommutativeGroup (· + ·) 1 Neg.neg'],
    },
    {
      number:11,title:['模 6 的两个不同周期', 'Two different periods modulo six'],
      intro:['比较沿步长 2 和步长 3 在六格钟上的移动。为它们选择最小正返回次数，同时排除所有更早的返回。','Compare steps of length two and three on a six-hour clock. Choose each first positive return, ruling out smaller positive counts.'],
      hint:['2 的非零读数依次为 2、4，而 3 下一次就从 3 回到零。','For a step of two the nonzero readings are two and four. A step of three returns immediately after reaching three.'],
      prelude:'abbrev firstReturn6 (a d : Nat) : Prop := 0 < d ∧ (a*d)%6 = 0 ∧ ∀ k : Fin d, 0 < k.val → (a*k.val)%6 ≠ 0',
      takeaway:['同一个六阶群里可以有三阶元素和二阶元素。','One group of order six has elements of orders three and two.'],
      binders:'',goal:'∃ d e : Nat, firstReturn6 2 d ∧ firstReturn6 3 e',
      steps:['use 3','use 2','constructor','decide','decide'],options:{},invalid:['use 6\nuse 6\nconstructor\ndecide'],
    },
  ],
});

export const integerSubgroupTheory = `def IntSub (S : Int → Prop) : Prop := S 0 ∧ ∀ x y, S x → S y → S (x-y)
theorem subgroupNeg {S : Int → Prop} (hs : IntSub S) {m : Int} (hm : S m) : S (-m) := by
  have h := hs.2 0 m hs.1 hm
  rw [Int.zero_sub] at h
  exact h
theorem subgroupAdd {S : Int → Prop} (hs : IntSub S) {x y : Int} (hx : S x) (hy : S y) : S (x+y) := by
  have h := hs.2 x (-y) hx (subgroupNeg hs hy)
  rw [Int.sub_neg] at h
  exact h
theorem natMultMem {S : Int → Prop} (hs : IntSub S) {m : Int} (hm : S m) :
    ∀ k : Nat, S (m*(k:Int)) := by
  intro k
  induction k with
  | zero => simpa using hs.1
  | succ k ih =>
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    exact subgroupAdd hs ih hm
theorem signedMultMem {S : Int → Prop} (hs : IntSub S) {m : Int} (hm : S m) (k : Int) :
    S (m*k) := by
  cases k with
  | ofNat n => exact natMultMem hs hm n
  | negSucc n =>
    rw [Int.negSucc_eq, ← Int.natCast_succ, Int.mul_neg]
    exact subgroupNeg hs (natMultMem hs hm (n+1))
theorem leastNat {P : Nat → Prop} (existsP : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, k<n → ¬ P k := by
  classical
  obtain ⟨n, hn⟩ := existsP
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases less : ∃ k, k<n ∧ P k
    · obtain ⟨k, hk, hp⟩ := less
      exact ih k hk hp
    · exact ⟨n, hn, fun k hk hp => less ⟨k, hk, hp⟩⟩

theorem smallMemberIsZero {S : Int → Prop} (m : Nat)
    (least : ∀ k : Nat, k<m → ¬ (0<k ∧ S (k:Int))) {r : Int}
    (member : S r) (lo : 0≤r) (hi : r<m) : r=0 := by
  by_cases eq : r=0
  · exact eq
  · have lift : ((r.toNat:Int)) = r := by omega
    exact False.elim (least r.toNat (by omega) ⟨by omega, lift.symm ▸ member⟩)

theorem nonzeroYieldsPos {S : Int → Prop} (hs : IntSub S) (x : Int) (hx : S x) (hn : x ≠ 0) :
    ∃ k : Nat, 0<k ∧ S (k:Int) := by
  cases x with
  | ofNat k => exact ⟨k, Nat.pos_of_ne_zero (fun e => hn (congrArg Int.ofNat e)), hx⟩
  | negSucc k =>
    refine ⟨k+1, by omega, ?_⟩
    have h := subgroupNeg hs hx
    have e : -(Int.negSucc k) = ((k+1:Nat):Int) := by omega
    exact e ▸ h`;

const subgroups = algebraWorld({
  ...chapter, prelude:integerSubgroupTheory, lessons:[
    {
      number:12,title:['倍数构成整数子群', 'Multiples form an integer subgroup'],
      intro:['固定 m，证明 m 的整数倍包含零并对差封闭。若 x=m*a 且 y=m*b，亲自选择 x−y 对应的倍数。','Fix m. Show that its multiples contain zero and are closed under differences. Given x=m*a and y=m*b, choose the multiplier for x−y.'],
      hint:['零对应乘数 0。让分配律把 m*(a−b) 展开。','Zero has multiplier zero. Expand m*(a−b) by distributivity.'],
      takeaway:['mℤ 是加法群 ℤ 的子群，包含 m=0 的情形。','The multiples mℤ form a subgroup of ℤ, also when m=0.'],
      binders:'(m : Int)',goal:'IntSub (fun x => m ∣ x)',
      steps:['constructor','use 0','exact (Int.mul_zero m).symm','intro x y hx hy','obtain ⟨a, rfl⟩ := hx','obtain ⟨b, rfl⟩ := hy','use a-b','exact (Int.mul_sub m a b).symm'],
      options:{exact:['Int.mul_sub m a b']},invalid:['constructor\nuse 1\nrfl'],
    },
    {
      number:13,name:'remainderMem',title:['子群中也能取余数', 'Keep the remainder in the subgroup'],
      intro:['设 x 与 m 都在整数子群 S 里。将 x 除以 m，证明余数仍在 S 中。','Let x and m belong to an integer subgroup S. Divide x by m and show that the remainder stays in S.'],
      hint:['余数等于 x 减去 m 的一个整数倍。signedMultMem 记录了子群对带符号倍数的封闭性。','The remainder is x minus an integer multiple of m. Use signedMultMem for closure under signed multiples.'],
      takeaway:['如果 m 是子群的最小正元，那么余数也在子群中会强烈限制它的大小。','When m is the least positive member, subgroup membership puts a strong restriction on that remainder.'],
      binders:'{S : Int → Prop} (hs : IntSub S) {m x : Int} (hm : S m) (hx : S x)',goal:'S (x % m)',
      steps:['have h := hs.2 x (m*(x/m)) hx (signedMultMem hs hm (x/m))','rw [← Int.emod_def] at h','exact h'],
      options:{exact:['hx','hm']},invalid:['exact signedMultMem hs hm (x/m)'],
    },
    {
      number:14,name:'leastDivides',title:['最小正元整除所有成员', 'The least positive member divides them all'],
      intro:['m 是 S 的最小正元。若成员 x 除以 m 的余数并非零，能否得到一个更小的正成员？','Let m be the least positive member of S. If the remainder of x modulo m were nonzero, could you find a smaller positive member?'],
      hint:['smallMemberIsZero 用最小正元判据排除小正成员。证明余数属于 S，再检查它的下界和上界。','Use smallMemberIsZero to rule out smaller positive members. Put the remainder in S and check both bounds.'],
      takeaway:['每个子群成员都是最小正元的整数倍。','Every subgroup member is an integer multiple of the least positive member.'],
      binders:'{S : Int → Prop} (hs : IntSub S) (m : Nat) (pos : 0<m) (hm : S (m:Int)) (least : ∀ k : Nat, k<m → ¬ (0<k ∧ S (k:Int))) {x : Int} (hx : S x)',
      goal:'(m:Int) ∣ x',steps:['apply Int.dvd_of_emod_eq_zero','apply smallMemberIsZero m least (remainderMem hs hm hx)',
        'exact Int.emod_nonneg x (Int.natCast_ne_zero_iff_pos.mpr pos)','exact Int.emod_lt_of_pos x (Int.natCast_pos.mpr pos)'],
      options:{exact:['hm','hx']},invalid:['exact hx'],
    },
    {
      number:15,name:'onlyZeroSubgroup', title:['没有正元的整数子群', 'An integer subgroup with no positive member'],
      intro:['如果 S 没有正元，负元也会带来问题。证明这时 S 恰好由 0 的倍数组成。','If S contains no positive integers, negative members cause a problem too. Show that S consists precisely of multiples of zero.'],
      hint:['任何非零成员都会产生一个正元，负数可以取相反数。反方向把零的倍数写成 0*k。','A nonzero member yields a positive one, by negating a negative member. In the other direction write a multiple of zero as 0*k.'],
      takeaway:['零子群对应生成元 m=0，无须对它取最小正元。','The zero subgroup has generator zero and needs no least positive member.'],
      binders:'{S : Int → Prop} (hs : IntSub S) (noPos : ¬ ∃ k : Nat, 0<k ∧ S (k:Int)) (x : Int)',
      goal:'S x ↔ (0:Int) ∣ x',steps:['constructor','intro hx','by_cases e : x = 0','exact e.symm ▸ (Int.dvd_zero (0:Int))',
        'exact False.elim (noPos (nonzeroYieldsPos hs x hx e))','intro hd','obtain ⟨k, rfl⟩ := hd','rw [Int.zero_mul]','exact hs.1'],
      options:{exact:['hx','hs.1']},invalid:['constructor\nintro hx\nexact hx'],
    },
    {
      number:16,name:'integerSubgroupsAreMultiples', title:['给任意整数子群命名', 'Classify every subgroup of the integers'],
      intro:['现在给你任意整数子群。选择一个非负整数 m，使它的倍数恰好列出这个子群。分清有正元和没有正元两种情形。','Start with an arbitrary integer subgroup. Choose a nonnegative m whose integer multiples give the subgroup exactly. Separate the positive-member and no-positive-member cases.'],
      hint:['leastNat 从正元中选最小值。用 leastDivides 向一个方向，用带符号倍数封闭性向另一个方向。','Apply leastNat to the positive members. Use leastDivides in one direction and closure under signed multiples in the other.'],
      takeaway:['每个整数子群都是 mℤ。以后整数幂映射的核也必有这种形式。','Every subgroup of the integers is mℤ. In particular this will apply to the kernel of an integer-power map.'],
      binders:'{S : Int → Prop} (hs : IntSub S)',goal:'∃ m : Nat, ∀ x : Int, S x ↔ (m:Int) ∣ x',
      steps:['by_cases h : ∃ k : Nat, 0 < k ∧ S (k:Int)','obtain ⟨m, ⟨hm, hin⟩, small⟩ := leastNat h','use m',
        'intro x','constructor','exact leastDivides hs m hm hin small','intro hd','obtain ⟨t, rfl⟩ := hd','exact signedMultMem hs hin t','use 0','exact onlyZeroSubgroup hs h'],
      options:{exact:['onlyZeroSubgroup hs h','hs.1']},invalid:['use 0\nintro x\nexact Iff.rfl'],
    },
  ],
});
export const residueLevels = [...infinite, ...modular, ...subgroups];
export const integerSubgroupResults = subgroups.map(l => l.provedTheorem).filter(Boolean);
