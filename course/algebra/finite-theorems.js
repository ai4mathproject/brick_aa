import { algebraWorld } from './lesson.js';
import { actionPrelude, subgroupSetDefinition } from './theory.js';
import { groupResults } from './foundations.js';

const counts = actionPrelude + `

def rowSizes {X : Type} (rows : List (List X)) := (rows.map List.length).sum

structure OrbitLedger {G X : Type} [Group G] (A : Action G X) where
  states : List X
  distinct : states.Nodup
  covers (x : X) : x ∈ states
  fixed : List X
  is_fixed (x : X) : x ∈ fixed ↔ ∀ g, A.act g x = x
  moving : List (List X)
  whole_orbits (r : List X) (hr : r ∈ moving) : ∃ x, ∀ y, y ∈ r ↔ InOrbit A x y
  partition : (fixed ++ moving.flatten).Perm states

def groupProduct {G : Type} [Group G] : List G → G
  | [] => 1
  | x::xs => x * groupProduct xs

def elementPower {G : Type} [Group G] (a : G) (k : Nat) := groupProduct (List.replicate k a)

theorem appendProduct {G : Type} [Group G] (xs ys : List G) :
    groupProduct (xs++ys)=groupProduct xs*groupProduct ys := by
  induction xs with
  | nil => exact (one_mul _).symm
  | cons x xs ih =>
    change x * groupProduct (xs++ys) = (x*groupProduct xs)*groupProduct ys
    rw [ih, mul_assoc]

theorem otherMember {X : Type} (x : X) (L : List X) (distinct : L.Nodup)
    (many : 1 < L.length) : ∃ y, y∈L ∧ y≠x := by
  cases L with
  | nil => simp at many
  | cons a tail =>
    cases tail with
    | nil => simp at many
    | cons b xs =>
      by_cases h : a=x
      · refine ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        intro eq
        have ab : a=b := h.trans eq.symm
        exact (List.nodup_cons.mp distinct).1 (ab ▸ List.mem_cons_self)
      · exact ⟨a,List.mem_cons_self,h⟩

structure TupleLedger (G : Type) [Group G] (p : Nat) where
  elements : List G
  distinct : elements.Nodup
  all_elements (x : G) : x∈elements
  words : List (List G)
  valid (xs : List G) (h : xs∈words) : xs.length=p ∧ groupProduct xs=1
  complete (xs : List G) (h : xs.length=p) (product_one : groupProduct xs=1) : xs∈words
  word_count : words.length=elements.length^(p-1)
  roots : List G
  roots_distinct : roots.Nodup
  identity_fixed : (1 : G) ∈ roots
  cycles : List (List (List G))
  prime_cycles (c : List (List G)) (hc : c∈cycles) : c.length=p
  partition : (roots.map (List.replicate p) ++ cycles.flatten).Perm words

theorem positivePowerDvd (p n k : Nat) (hk : 0<k) (hd : p∣n) : p∣n^k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left_of_dvd hd _`;

const sylowTheory = subgroupSetDefinition + `

def DivisorPrime (p : Nat) := 1<p ∧ ∀ a b : Nat, p∣a*b → p∣a ∨ p∣b

def LeftFix {G : Type} [Group G] (U : G→Prop) (g : G) := ∀ x, U (g*x) ↔ U x

structure SubsetRow (G : Type) [Group G] where
  representative : G → Prop
  orbitSize : Nat
  stabilizer : List G
  no_repeat : stabilizer.Nodup
  enumerates (g : G) : g ∈ stabilizer ↔ LeftFix representative g

theorem stripFactor (p a o k : Nat) (hp : 0<p)
    (full : p^(a+1) ∣ o*(p*k)) : p^a ∣ o*k := by
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rw [Nat.mul_comm p (p^a), ← Nat.pow_succ]
  rw [← Nat.mul_assoc, Nat.mul_comm p o, Nat.mul_assoc]
  exact full

theorem pFactorOfSuccessor (p a o k : Nat) (full : p^(a+1) ∣ o*k) : p∣o*k := by
  have unit : p∣p^(a+1) := Nat.pow_succ p a ▸ Nat.dvd_mul_left p _
  exact Nat.dvd_trans unit full

theorem restorePFactor (p a o k : Nat) (positive : 0<p)
    (ih : ∀ b, p^a∣o*b → p^a∣b) (full : p^(a+1)∣o*k) (pk : p∣k) : p^(a+1)∣k := by
  obtain ⟨t,ht⟩ := pk
  rw [ht] at full ⊢
  have lower := stripFactor p a o t positive full
  rw [Nat.pow_succ, Nat.mul_comm (p^a) p]
  exact Nat.mul_dvd_mul_left p (ih t lower)

def cosetCarrier {G : Type} [Group G] (P : G→Prop) (g x : G) : Prop :=
  ∃ a, P a ∧ g*a=x

def transported {G : Type} [Group G] (P : G→Prop) (g q : G) : Prop :=
  P (g⁻¹*(q*g))

def fixesCoset {G : Type} [Group G] (Q P : G→Prop) (g : G) : Prop :=
  ∀ q, Q q → ∀ x, cosetCarrier P g x → cosetCarrier P g (q*x)`;

const tuples = '{G : Type} [Group G] (p : Nat) (hp : 1<p) (t : TupleLedger G p) (divides : p∣t.elements.length)';

export const finiteTheoremLevels = algebraWorld({
  id:'algebra-finite-lemmas',
  title:['固定点计数与 Cauchy 定理', 'Fixed-point counting and Cauchy’s theorem'],
  description:['由完整的轨道清单推出类方程和模 p 计数，再对乘积为一的循环元组找到非平凡的常值元组。','Count a certified partition into orbits and find a nonidentity constant tuple among cyclically rotated product-one tuples.'],
  prelude:counts, uses:groupResults,
  lessons:[
    {
      name:'conjFixedCenter',title:['类方程的单点项是谁？','Identify the singleton terms of the class equation'],
      intro:['A 为群的共轭作用，t.fixed 列出全部不动点。证明名单中的元素恰是与所有群元素交换的元素。','The action A is conjugation and t.fixed lists its fixed points. Identify these points with the center.'],
      hint:['从 (g*x)*g⁻¹=x 出发，在等式两侧右乘 g。反方向则先使用交换等式，再消去逆元。','From (g*x)*g⁻¹=x multiply both sides on the right by g. For the converse, commute the factors and cancel the inverse.'],
      takeaway:['单点共轭类恰好贡献中心的各个元素。','The singleton conjugacy classes contribute precisely the elements of the center.'],
      binders:'{G : Type} [Group G] (A : Action G G) (t : OrbitLedger A) (conj : ∀ g x, A.act g x=(g*x)*g⁻¹) (x : G)',
      goal:'x∈t.fixed ↔ ∀ g, g*x=x*g',
      steps:['rw [t.is_fixed]','constructor','intro fixed g','have h := fixed g','rw [conj] at h',
        'have undo := congrArg (fun y => y*g) h','change ((g*x)*g⁻¹)*g=x*g at undo','rw [mul_assoc, inv_mul, mul_one] at undo','exact undo',
        'intro central g','rw [conj]', 'rw [central g]', 'rw [mul_assoc]', 'rw [mul_inv, mul_one]'],
      options:{exact:['fixed','h']},invalid:['exact t.is_fixed x'],
    },
    {
      name:'countParts',title:['逐项读出类方程','Read the class equation one row at a time'],
      intro:['一张划分表把单点逐个列入 fixed，其他轨道逐行列入 moving，拼接结果是 all 的重排。证明总数等于不动点数加上各非单点轨道的长度之和。共轭作用给出类方程。','A partition lists singleton points individually and other orbits in rows. Their concatenation is a permutation of the full enumeration. Derive the sum of their sizes; for conjugation this is the class equation.'],
      hint:['先取重排的长度等式。flatten 拼接各行，它的长度就是各行长度之和。','Take lengths of the permutation certificate. The length of the flattened rows is the sum of their lengths.'],
      takeaway:['对共轭作用，等式写成 |G|=|Z(G)| 加上所有非中心共轭类的大小。','For conjugation, the total is |Z(G)| plus the sizes of the noncentral conjugacy classes.'],
      binders:'{X : Type} (all fixed : List X) (moving : List (List X)) (partition : (fixed++moving.flatten).Perm all)',
      goal:'all.length=fixed.length+rowSizes moving',
      steps:['have count := partition.length_eq','rw [List.length_append, List.length_flatten] at count','exact count.symm'],
      options:{exact:['partition.length_eq','count']},invalid:['exact partition.length_eq'],
    },
    {
      name:'sumDivisible',title:['把各轨道的整除性加起来','Sum the orbit divisibilities'],
      intro:['只要每一行的权重都是 p 的倍数，所有行的总权重也是。沿着名单归纳，并保留每个尾项来自原名单的证据。','If every row has weight divisible by p, its total weight does too. Induct on the list, keeping the membership evidence for its tail.'],
      hint:['空表的和为零。第一项使用 mem_cons_self，剩下的行从 mem_cons_of_mem 回到原清单。','The empty sum is zero. Use mem_cons_self for the first item and mem_cons_of_mem for the remaining rows.'],
      takeaway:['逐轨道的结论已经变成一个关于总数的结论。','A row-by-row divisibility condition now applies to the total.'],
      binders:'{X : Type} (p : Nat) (weight : X → Nat)',goal:'∀ L : List X, (∀ x, x∈L → p∣weight x) → p∣(L.map weight).sum',
      steps:['apply List.rec','intro empty','exact Nat.dvd_zero p','intro x xs ih each','change p∣weight x+(xs.map weight).sum',
        'apply Nat.dvd_add','exact each x List.mem_cons_self','apply ih','intro y hy','exact each y (List.mem_cons_of_mem x hy)'],
      options:{exact:['each','ih']},invalid:['intro L all\nexact Nat.dvd_zero p'],
    },
    {
      name:'modParts',title:['从非单点轨道得到模 p 公式','Obtain the fixed-point congruence'],
      intro:['有限 p 群作用的非单点轨道有正的 p 幂大小，因而长度都是 p 的倍数。现在给出上一条件和完整的轨道划分，证明总点数与固定点数模 p 相同。','Nontrivial orbits of a finite p-group have positive powers of p as sizes. Given the resulting divisibilities and an exhaustive orbit partition, prove the fixed-point congruence.'],
      hint:['使用 countParts 和 sumDivisible，将多行的总贡献化为模 p 的零。','Use countParts and sumDivisible to reduce the moving contribution to zero modulo p.'],
      takeaway:['只要 p 不整除总点数，就必有一个固定点。','If the total is not divisible by p, there must be a fixed point.'],
      binders:'{X : Type} (all fixed : List X) (moving : List (List X)) (partition : (fixed++moving.flatten).Perm all) (p : Nat) (each : ∀ r, r∈moving → p∣r.length)',
      goal:'all.length%p=fixed.length%p',
      steps:['have h := sumDivisible p List.length moving each','have zero := Nat.mod_eq_zero_of_dvd h','rw [countParts all fixed moving partition, Nat.add_mod]',
        'change (fixed.length%p + (moving.map List.length).sum%p)%p=fixed.length%p','rw [zero, Nat.add_zero, Nat.mod_mod]'],
      options:{exact:['zero','h']},invalid:['exact partition.length_eq'],
    },
    {
      name:'fixedSlot',title:['从总数选出一个不动点','Select a fixed point from the total'],
      intro:['给定轨道表，且 p 不整除总点数。从模 p 公式说明 fixed 不可能为空，再交出一个固定点。','Suppose p does not divide the total in an orbit table. Rule out an empty fixed list, then produce a fixed point.'],
      hint:['分 fixed=[] 与否两种情形。若列表为空，模 p 的总数为 0。','Split according to whether the fixed list is empty. In the empty case the total vanishes modulo p.'],
      takeaway:['从计数得到的存在性可用于一个没有显式给出固定点的作用。','Counting gives existence even when no particular fixed point is specified.'],
      binders:'{X : Type} (all fixed : List X) (moving : List (List X)) (partition : (fixed++moving.flatten).Perm all) (p : Nat) (each : ∀ r, r∈moving → p∣r.length) (outside : ¬ p∣all.length)',
      goal:'∃ x, x∈fixed',
      steps:['by_cases empty : fixed=[]', 'have congr := modParts all fixed moving partition p each',
        'rw [empty] at congr', 'change all.length % p = 0 % p at congr', 'rw [Nat.zero_mod] at congr',
        'exact False.elim (outside (Nat.dvd_of_mod_eq_zero congr))',
        'exact List.exists_mem_of_length_pos (List.length_pos_iff.mpr empty)'],
      options:{exact:['outside','empty']},invalid:['exact outside'],
    },
    {
      title:['非交换群也允许轮换元组吗？','Rotate a product-one tuple in a noncommutative group'],
      intro:['Cauchy 的元组法把第一个元素移到末尾。即使群不交换，也要证明乘积为 1 的条件保持。','The tuple proof of Cauchy moves the first entry to the end. Check that product one is preserved even without commutativity.'],
      hint:['由 x * product xs = 1 得 product xs 是 x 的逆元。把 x 放到最后后，就轮到左逆公理。','Use x * product xs = 1 to identify the tail product as the inverse of x. The rotated tuple then uses the other inverse law.'],
      takeaway:['乘积为单位元的 p 元组可以按循环轮换分成轨道。','Cyclic rotation partitions the product-one p-tuples into orbits.'],
      binders:'{G : Type} [Group G] (x : G) (xs : List G) (unit : groupProduct (x::xs)=1)',goal:'groupProduct (xs++[x])=1',
      steps:['have tail := identifyInverse G x (groupProduct xs) unit','rw [appendProduct, tail]','change x⁻¹ * (x * 1)=1','rw [mul_one, inv_mul]'],
      options:{rw:['mul_inv']},invalid:['exact unit'],
    },
    {
      name:'tupleFixedDiv',title:['为什么常值元组不能只有一个？','Count the constant tuples'],
      intro:['TupleLedger 给出乘积为 1 的 p 元组清单。前 p−1 项决定最后一项，于是有 |G|^(p−1) 个。p 是素数时，非常值轮换轨道长度为 p；常值轨道由其共同元素记录在 roots 中。由这些独立的元组计数证书推导 p 整除 roots 的长度。','A TupleLedger supplies the product-one tuples. The first p−1 entries determine the last, giving |G|^(p−1) tuples. For prime p, each nonconstant rotation orbit has length p; roots records the common entries of constant tuples. Use these tuple-counting certificates to deduce that p divides the number of roots.'],
      hint:['对 fixed 使用常值元组的映射列表。它的长度是 roots.length。p 整除总数的正次幂。','Use the list of replicated constant tuples as fixed. Its length is roots.length, and p divides the positive power giving the total.'],
      takeaway:['这里得到的是常值轨道的个数整除性，尚需亲手找出非单位元。','The number of constant orbits is divisible by p. Next extract a member other than the identity.'],
      binders:tuples,goal:'p∣t.roots.length',
      steps:['have each : ∀ r, r∈t.cycles → p∣r.length := fun r hr => t.prime_cycles r hr ▸ Nat.dvd_refl p',
        'have h := modParts _ _ _ t.partition p each', 'rw [List.length_map, t.word_count] at h',
        'have exponentPositive := Nat.sub_pos_of_lt hp',
        'have total := positivePowerDvd p t.elements.length (p-1) exponentPositive divides',
        'apply Nat.dvd_of_mod_eq_zero', 'rw [← h]', 'exact Nat.mod_eq_zero_of_dvd total'],
      options:{exact:['divides','total']},invalid:['exact divides'],
    },
    {
      name:'cauchyWitness',title:['取出 Cauchy 的非平凡 p 次单位根','Extract Cauchy’s nonidentity pth root'],
      intro:['roots 已包含单位元，且没有重复。用上一关的整除性证明至少有两个元素，然后把新元素的常值元组放回原清单检验乘积。','The root list is duplicate-free and contains the identity. Show it has at least two members. Locate the new constant tuple in the original list to verify its product.'],
      hint:['正数被 p 整除就至少为 p。otherMember 从至少两个不同元素中选出所需者，partition.mem_iff 把它的元组送回全表。','A positive multiple of p is at least p. Use otherMember to choose a distinct element and partition.mem_iff to locate its tuple in the complete enumeration.'],
      takeaway:['当 p 是群阶的素因子，得到 x≠1 且 xᵖ=1。这样的 x 的阶整除素数 p 且不为 1，故阶为 p。','For a prime divisor of the group order this gives x≠1 with xᵖ=1. Its order divides p and differs from one, so it is p.'],
      binders:tuples,goal:'∃ x : G, x≠1 ∧ elementPower x p=1',
      steps:['have positive := List.length_pos_of_mem t.identity_fixed',
        'have bound := Nat.le_of_dvd positive (tupleFixedDiv p hp t divides)',
        'have many := Nat.lt_of_lt_of_le hp bound',
        'obtain ⟨x, hx, notOne⟩ := otherMember 1 t.roots t.roots_distinct many', 'use x', 'constructor',
        'exact notOne', 'have listed := (List.mem_map (f := List.replicate p)).mpr ⟨x,hx,rfl⟩',
        'have inAll := t.partition.mem_iff.mp (List.mem_append_left t.cycles.flatten listed)',
        'exact (t.valid _ inAll).2'],
      options:{use: ['1']},invalid:['use 1\nintro h\ncontradiction'],
    },
  ],
});

const subgroupCounting = sylowTheory + `

structure SylowTable (G : Type) [Group G] (p a m : Nat) where
  groupElems : List G
  no_repeat : groupElems.Nodup
  all_elements (x : G) : x∈groupElems
  order : groupElems.length=p^a*m
  rows : List (SubsetRow G)
  binomial_test : (¬p∣m) → ¬p∣(rows.map SubsetRow.orbitSize).sum
  orbit_stabilizer (r : SubsetRow G) (hr : r∈rows) :
    r.orbitSize*r.stabilizer.length=groupElems.length
  free_on_subset (r : SubsetRow G) (hr : r∈rows) : r.stabilizer.length∣p^a

def MaximalAmong {G : Type} (family : (G→Prop)→Prop) (H : G→Prop) : Prop :=
  family H ∧ ∀ K, family K → (∀ x, H x → K x) → K=H

def productSet {G : Type} [Group G] (P K : G→Prop) (x : G) : Prop :=
  ∃ u v, P u ∧ K v ∧ u*v=x

theorem singletonOfUnique {X : Type} (fixed : List X) (P : X) (mem : P∈fixed)
    (nodup : fixed.Nodup) (unique : ∀ K, K∈fixed → K=P) : fixed.length=1 := by
  have pos := List.length_pos_of_mem mem
  by_cases h : 1<fixed.length
  · obtain ⟨K,hK,other⟩ := otherMember P fixed nodup h
    exact False.elim (other (unique K hK))
  · omega`;

const rawGroup='{G : Type} [Group G]';
const familyArgs=rawGroup+' (family : (G→Prop)→Prop) (P Q : G→Prop)';
const inheritedCounts=finiteTheoremLevels.map(l=>l.provedTheorem).filter(t=>['countParts','sumDivisible','modParts','fixedSlot'].includes(t?.name));

export const sylowTheoryLevels=algebraWorld({
  id:'algebra-sylow-proofs', title:['Sylow 定理的作用证明','Sylow via group actions'],
  description:['在子集和陪集上选作用。用轨道–稳定子和固定点计数推出存在、共轭和数目条件；所用有限枚举证书写在每关题设中。',
    'Choose actions on subsets and cosets to derive existence, conjugacy and the counting conditions from orbit and fixed-point data supplied in the exercises.'],
  prelude:counts, uses:[...groupResults,...inheritedCounts], afterUses:subgroupCounting,
  lessons:[
    {
      name:'leftFixGroup',title:['子集的左平移稳定子是子群','The stabilizer of a subset is a subgroup'],
      intro:['LeftFix U g 表示左乘 g 保持子集 U 的成员资格。证明这些 g 构成子群，特别说明逆平移为什么也保持 U。','LeftFix U g means that left translation by g preserves membership in U. Prove that these translations form a subgroup, including closure under inverses.'],
      hint:['逆元条件中，把 g 的稳定条件作用于 g⁻¹*x；g*(g⁻¹*x) 化简为 x 后倒转等价式。','For inverses apply stability of g to g⁻¹*x. Simplify g*(g⁻¹*x) to x and reverse the equivalence.'],
      takeaway:['寻找 p 子群可以改成寻找一个合适子集的稳定子。','A suitable subset stabilizer can supply the p-subgroup we seek.'],
      binders:rawGroup+' (U : G→Prop)',goal:'IsSubgroupSet (LeftFix U)',
      steps:['constructor', 'intro x', 'rw [one_mul]', 'constructor', 'intro g h hg hh x', 'rw [mul_assoc]',
        'exact (hg (h*x)).trans (hh x)', 'intro g hg x', 'have undo := hg (g⁻¹*x)',
        'rw [← mul_assoc, mul_inv, one_mul] at undo', 'exact undo.symm'],
      options:{exact:['undo','hh x']},invalid:['constructor\nintro x\nrfl'],
    },
    {
      name:'selectPrimeFree',title:['找到一个轨道大小不被 p 整除','Select an orbit of size prime to p'],
      intro:['当一张表的大小总和不是 p 的倍数时，一定有一行的大小不是 p 的倍数。把上一章关于逐行整除性的引理用在反面。','If p does not divide a total orbit size, some row has size not divisible by p. Use the previous sum-of-divisibilities result by contradiction.'],
      hint:['假设没有所需行。那么对每个在表中的 r 都能推出 p∣weight r，与总数条件矛盾。','If no such row exists, each row is divisible by p. Combine those divisibilities to contradict the hypothesis.'],
      takeaway:['在所有大小 pᵃ 的子集上作用时，二项式计数可用来选中这样的轨道。','For the action on subsets of size pᵃ, the binomial count singles out an orbit of this kind.'],
      binders:'{X : Type} (weight : X→Nat) (p : Nat) (rows : List X) (total : ¬p∣(rows.map weight).sum)',
      goal:'∃ r, r∈rows ∧ ¬p∣weight r',
      steps:['apply Classical.byContradiction','intro none','apply total','apply sumDivisible','intro r hr',
        'apply Classical.byContradiction','intro outside','exact none ⟨r,hr,outside⟩'],
      options:{exact:['total','hr']},invalid:['exact total'],
    },
    {
      name:'extractPPart',title:['p 的全部因子只能来自哪一边？','Which factor supplies the entire p-part?'],
      intro:['orbitSize 不被素数 p 整除。若 pᵃ 整除 orbitSize*k，则 pᵃ 必须整除 k。题中 DivisorPrime 给出素数整除乘积的性质。','The prime p does not divide the orbit size o. If pᵃ divides o*k, prove that all a copies of p divide k. DivisorPrime supplies the prime-divides-product property.'],
      hint:['由 p∣o*k 先得到 p∣k，写 k=p*t。restorePFactor 将共同的 p 约去，对 t 使用归纳假设，再将 p 乘回。','Infer p∣k from p∣o*k and write k=p*t. The rule restorePFactor cancels that p, applies the induction hypothesis to t and restores the factor.'],
      takeaway:['轨道–稳定子公式左侧的 p 部分全部保留在稳定子的阶里。','When the orbit size is prime to p, the stabilizer carries the entire p-part of the group order.'],
      binders:'(p o : Nat) (hp : DivisorPrime p) (coprime : ¬p∣o)',goal:'∀ a k : Nat, p^a ∣ o*k → p^a ∣ k',
      steps:['apply Nat.rec','intro k full','exact Nat.one_dvd k','intro a ih k full',
        'have split := hp.2 o k (pFactorOfSuccessor p a o k full)',
        'apply restorePFactor p a o k (Nat.zero_lt_of_lt hp.1) ih full','exact split.resolve_left coprime'],
      options:{exact:['full','ih']},invalid:['intro a k h\nexact h'],
    },
    {
      name:'sylowStabilizer',packFull:true,title:['选择一个 Sylow 子群','Choose a Sylow subgroup'],
      intro:['|G|=pᵃm，p 不整除 m。群左乘全部 pᵃ 元子集。SylowTable 提供三个计数证书：子集总数的二项式系数不是 p 的倍数，各轨道满足轨道–稳定子公式，稳定子在代表子集上自由作用故其阶整除 pᵃ。选择一个稳定子，证明其阶恰是 pᵃ。',
        'Write |G|=pᵃm with p not dividing m. Act by left translation on pᵃ-element subsets. SylowTable supplies three counting inputs: their binomial count is prime to p, orbit–stabilizer holds on each row, and freeness on the representative subset makes its stabilizer order divide pᵃ. Choose a stabilizer and prove its order is exactly pᵃ.'],
      hint:['先选轨道大小不被 p 整除的行。用 extractPPart 和轨道–稳定子得到一个整除方向，再结合自由作用给出的反方向。','Select a row of size prime to p. Use extractPPart and orbit–stabilizer for one divisibility and the free-subset action for the reverse.'],
      takeaway:['找到了实际子集 U，使其稳定子为群阶中最大 p 幂大小的子群。这里二项式的模 p 性质与自由作用的计数是题给资料。','An actual subset U has a stabilizer of full p-power order. The binomial congruence and free-action counting are supplied inputs in this proof.'],
      binders:rawGroup+' (p a m : Nat) (hp : DivisorPrime p) (cofactor : ¬p∣m) (t : SylowTable G p a m)',
      goal:'∃ r, r∈t.rows ∧ IsSubgroupSet (LeftFix r.representative) ∧ r.stabilizer.length=p^a',
      steps:['obtain ⟨r,hr,good⟩ := selectPrimeFree SubsetRow.orbitSize p t.rows (t.binomial_test cofactor)',
        'use r', 'constructor', 'exact hr', 'constructor', 'exact leftFixGroup _', 'apply Nat.dvd_antisymm',
        'exact t.free_on_subset r hr', 'apply extractPPart p r.orbitSize hp good',
        'rw [t.orbit_stabilizer r hr, t.order]', 'exact Nat.dvd_mul_right _ _'],
      options:{exact:['t.free_on_subset r hr','t.binomial_test']},invalid:['exact t.binomial_test'],
    },
    {
      name:'fixedCosetContains',packFull:true,title:['由不动陪集读出共轭包含','Read conjugate containment from a fixed coset'],
      intro:['Q 固定左陪集 gP。利用 g 本身就在 gP 中，证明每个 q∈Q 满足 g⁻¹*q*g∈P，即 Q 包含在 gPg⁻¹ 中。','Q fixes the left coset gP. Use the representative g itself to prove that g⁻¹*q*g belongs to P for each q in Q, giving containment in gPg⁻¹.'],
      hint:['g=g*1。让 q 作用后，拆开 q*g∈gP 给出的见证，再由逆平移把它找回来。','Start with g=g*1. Unpack the witness for q*g in gP and recover it by inverse translation.'],
      takeaway:['不动点计数给的是一个陪集，此关把它变成要找的共轭元素 g。','Counting produces a fixed coset. Its representative supplies the conjugating element.'],
      binders:rawGroup+' (P Q : G→Prop) (oneP : P 1) (g : G) (fixed : fixesCoset Q P g)',
      goal:'∀ q, Q q → transported P g q',
      steps:['intro q hq','have base : cosetCarrier P g g := ⟨1, oneP, mul_one g⟩','obtain ⟨x,hx,eq⟩ := fixed q hq g base',
        'change P (g⁻¹*(q*g))','rw [← eq, undoLeft G g x]','exact hx'],
      options:{exact:['oneP','hq']},invalid:['intro q hq\nexact hq'],
    },
    {
      name:'sylowConjugate',packFull:true,title:['将两个极大 p 子群互相共轭','Conjugate two maximal p-subgroups'],
      intro:['让 p 子群 Q 作用于 G/P 的左陪集。一张代表元表给出固定点与轨道划分，非固定轨道的大小都是 p 的倍数，[G:P] 不被 p 整除。Q 在 p 子群中极大；P 的每个共轭仍是 p 子群。在这些标准先修事实下找 g 使 Q=gPg⁻¹。',
        'Act with the p-subgroup Q on the left cosets of P. A representative table gives fixed and moving orbits, each moving orbit size is divisible by p, and [G:P] is prime to p. Q is maximal among p-subgroups and conjugates of P are p-subgroups. Find g with Q=gPg⁻¹ using these inputs.'],
      hint:['调用 fixedSlot 得到一个固定代表，再把 fixedCosetContains 的包含交给 Q 的极大性。','Use fixedSlot to get a fixed representative. Feed the containment from fixedCosetContains to maximality of Q.'],
      takeaway:['同一个固定点论证先给任意 p 子群的包含，再用极大性得到 Sylow 子群之间的共轭。','The same fixed-point argument gives containment for a p-subgroup, followed by conjugacy for a maximal one.'],
      binders:familyArgs+' (oneP : P 1) (maxQ : MaximalAmong family Q) (closed : ∀ g, family (transported P g)) (reps fixed : List G) (moving : List (List G)) (partition : (fixed++moving.flatten).Perm reps) (p : Nat) (each : ∀ r, r∈moving → p∣r.length) (index : ¬p∣reps.length) (meaning : ∀ g, g∈fixed → fixesCoset Q P g)',
      goal:'∃ g, Q=transported P g',
      steps:['obtain ⟨g,hg⟩ := fixedSlot reps fixed moving partition p each index', 'use g', 'symm',
        'apply maxQ.2 _ (closed g)', 'exact fixedCosetContains P Q oneP g (meaning g hg)'],
      options:{use: ['1']},invalid:['use 1\nrfl'],
    },
    {
      name:'onlyFixedSylow',packFull:true,title:['哪个 Sylow 子群被 P 固定？','Which Sylow subgroup can be fixed by P?'],
      intro:['Q 是 P 共轭作用下的固定 Sylow 子群。P 正规化 Q，所以乘积集合 PQ 是 p 子群；这一子群乘积事实由 mix 给出。用 P、Q 的极大性证明 Q=P。',
        'Suppose Q is fixed under conjugation by P. P normalizes Q, so their product set PQ is a p-subgroup; mix supplies this subgroup-product fact. Use maximality of P and Q to identify them.'],
      hint:['用 1∈Q 证明 P⊆PQ，用 1∈P 证明 Q⊆PQ。两次使用极大性。','Use 1∈Q for P⊆PQ and 1∈P for Q⊆PQ. Apply maximality twice.'],
      takeaway:['在 Sylow 子群集合上的这个作用中，P 是唯一的不动点。','Under this conjugation action on Sylow subgroups, P is the sole fixed point.'],
      binders:familyArgs+' (oneP : P 1) (oneQ : Q 1) (maxP : MaximalAmong family P) (maxQ : MaximalAmong family Q) (fixes : ∀ g, P g → transported Q g=Q) (mix : (∀ g, P g → transported Q g=Q) → family (productSet P Q))',
      goal:'Q=P',
      steps:['have pq := mix fixes','have left : ∀ x, P x → productSet P Q x := fun x hx => ⟨x,1,hx,oneQ,mul_one x⟩',
        'have right : ∀ x, Q x → productSet P Q x := fun x hx => ⟨1,x,oneP,hx,one_mul x⟩',
        'have a := maxP.2 _ pq left','have b := maxQ.2 _ pq right','exact b.symm.trans a'],
      options:{exact:['a','b','a.symm.trans b']},invalid:['exact (maxP.2 _ (mix fixes))'],
    },
    {
      name:'sylowCountMod',packFull:true,title:['从唯一固定点读出 nₚ≡1','Read nₚ≡1 from the sole fixed point'],
      intro:['Sylow 子群名单中，按 P 的作用分出已核验的不动点与各移动轨道。上一关判定每个固定成员都等于 P，且 P 确实固定。把这两条信息换成余数 1。',
        'Partition the Sylow list into fixed and moving orbits under P. The previous level identifies every fixed member with P, and P is itself fixed. Convert this information into remainder one.'],
      hint:['先用 singletonOfUnique 求固定名单的长度，再用 modParts。', 'Use singletonOfUnique to get the fixed list length, then modParts to count modulo p.'],
      takeaway:['Sylow 的模 p 计数来自 P 对全部 Sylow 子群的共轭作用。','The Sylow congruence comes from conjugation by P on the whole family of Sylow subgroups.'],
      binders:rawGroup+' (p : Nat) (hp : 1<p) (P : G→Prop) (all fixed : List (G→Prop)) (moving : List (List (G→Prop))) (partition : (fixed++moving.flatten).Perm all) (each : ∀ r, r∈moving → p∣r.length) (mem : P∈fixed) (distinct : fixed.Nodup) (unique : ∀ K, K∈fixed → K=P)',
      goal:'all.length%p=1',
      steps:['have one := singletonOfUnique fixed P mem distinct unique','rw [modParts all fixed moving partition p each, one]','exact Nat.mod_eq_of_lt hp'],
      options:{exact:['one','mem']},invalid:['exact one'],
    },
    {
      name:'sylowCountDiv',packFull:true,title:['正规化子指数给出整除条件','The normalizer index gives the divisibility'],
      intro:['共轭作用是传递的，其稳定子是正规化子 N(P)，所以 |G|=nₚ·|N(P)|。P≤N(P) 又给 |N(P)|=|P|·j。给定 |G|=|P|·m，从两个具体指数中选一个作为 nₚ∣m 的见证。',
        'Conjugacy gives a transitive action with stabilizer N(P), hence |G|=nₚ·|N(P)|. Since P≤N(P), write |N(P)|=|P|·j. Given |G|=|P|·m, select the index witnessing nₚ∣m.'],
      hint:['选择 j=[N(P):P]。把两个群阶公式连起来，消去正的 |P|。','Use j=[N(P):P]. Combine the two group-order formulas and cancel the positive factor |P|.'],
      takeaway:['两个 Sylow 计数条件已经分别有了作用证明；接下来可以用它们分析具体群阶。','Both Sylow counting constraints now have action-based proofs and can be applied to particular group orders.'],
      binders:'(nSylow pOrder normalizer groupOrder m j : Nat) (positive : 0<pOrder) (orbit : nSylow*normalizer=groupOrder) (lagrange : normalizer=pOrder*j) (order : groupOrder=pOrder*m)',
      goal:'nSylow∣m',
      steps:['use j', 'apply Nat.mul_left_cancel positive', 'rw [← order, ← orbit, lagrange]',
        'rw [← Nat.mul_assoc nSylow, Nat.mul_comm nSylow pOrder, Nat.mul_assoc]'],
      options:{use: ['pOrder', 'normalizer']},invalid:['exact normalizer'],
    },
  ],
});
