import { algebraWorld } from './lesson.js';
import { cyclicLevels, powerPredicates } from './cyclic.js';
import { groupResults } from './foundations.js';
import { lagrangeLevels, tablePrelude } from './lagrange.js';

const countFacts = lagrangeLevels.map(level => level.provedTheorem)
  .filter(fact => ['countCosetRows', 'lagrangeTable', 'subgroupOrderDivides'].includes(fact?.name));
const powerAdd = cyclicLevels.find(level => level.provedTheorem?.name === 'powerAdd').provedTheorem;
const group = '{G : Type} [Group G] (g : G)';
const ordered = group + ' (d : Nat) (hd : HasOrder g d)';
const table = '(table : CosetTable (InPowers g))';

const finitePowerTheory = `def firstPowers {G : Type} [Group G] (g : G) (d : Nat) : List G :=
  (List.finRange d).map (fun k => gpow g k.val)

theorem wholeCycles {G : Type} [Group G] (g : G) {d : Nat} (returns : gpow g d = 1) :
    ∀ k : Nat, gpow g (d * k) = 1 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, powerAdd, ih, returns, one_mul]

theorem discardCycles {G : Type} [Group G] (g : G) {d : Nat}
    (returns : gpow g d = 1) (n : Nat) : gpow g (n % d) = gpow g n := by
  have eqn := powerAdd g (n % d) (d * (n / d))
  rw [Nat.mod_add_div, wholeCycles g returns, mul_one] at eqn
  exact eqn.symm

theorem firstPowersNodup {G : Type} [Group G] (g : G) (d : Nat)
    (distinct : ∀ i j : Fin d, i.val < j.val → gpow g i.val ≠ gpow g j.val) :
    (firstPowers g d).Nodup := by
  unfold firstPowers
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hi' : i < d := by simpa only [List.length_map, List.length_finRange] using hi
  have hj' : j < d := by simpa only [List.length_map, List.length_finRange] using hj
  simp only [List.getElem_map, List.getElem_finRange]
  exact distinct ⟨i, hi'⟩ ⟨j, hj'⟩ hij

theorem finiteListPerm {A : Type} {l r : List A} (hl : l.Nodup) (hr : r.Nodup)
    (same : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  rw [hl.count, hr.count]
  by_cases hx : x ∈ l
  · simp [hx, (same x).mp hx]
  · have hy : x ∉ r := fun h => hx ((same x).mpr h)
    simp [hx, hy]

-- If a duplicate-free sublist of possible values has full cardinality, filtering
-- the enumeration down to those values removes no positions.
theorem fullSizeCovers {G : Type} [Group G] {H : G → Prop} (table : CosetTable H)
    (full : table.members.length = table.elements.length) (x : G) : H x := by
  classical
  let restricted := table.elements.filter (fun y => decide (y ∈ table.members))
  have sub : restricted.Sublist table.elements := List.filter_sublist
  have same (y : G) : y ∈ restricted ↔ y ∈ table.members := by
    change y ∈ table.elements.filter _ ↔ y ∈ table.members
    simp only [List.mem_filter, table.covers_group y, true_and, decide_eq_true_eq]
  have perm := finiteListPerm (sub.nodup table.elements_nodup) table.members_nodup same
  have eqn : restricted = table.elements := sub.eq_of_length (perm.length_eq.trans full)
  apply (table.member_iff x).mp
  apply (same x).mp
  rw [eqn]
  exact table.covers_group x

def PrimeSize (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p`;

export const orderApplicationLevels = algebraWorld({
  id:'algebra-order-applications', title:['元素阶与素数阶群','Element orders and prime-order groups'],
  description:['用一个周期列出循环子群，推出元素阶整除群阶，再证明素数阶群由任意非单位元生成。',
    'Enumerate a cyclic subgroup with one period, derive divisibility of element orders, and prove that every nonidentity element generates a group of prime order.'],
  prelude:[tablePrelude, powerPredicates].join('\n\n'), uses:[...groupResults, powerAdd, ...countFacts],
  afterUses:finitePowerTheory,
  lessons:[
    {
      name:'distinctBeforeReturn',
      title:['一个周期内会重复吗？','Can a power repeat before the first return?'],
      intro:['设 g 的阶为 d。若 0 ≤ i < j < d 时已有两次幂相等，就能找到一个更早的正指数使幂回到单位元。找出这个指数。',
        'Suppose g has order d. If powers at 0 ≤ i < j < d coincide, some smaller positive power must already be the identity. Find its exponent.'],
      hint:['从 gⁱ·gʲ⁻ⁱ = gⁱ·1 消去 gⁱ。差 j−i 为正且小于 d，HasOrder 的最后一个条件排除了这次返回。',
        'Cancel gⁱ from gⁱ·g^(j−i) = gⁱ·1. The gap is positive and smaller than d, so the last condition of HasOrder rules out this return.'],
      takeaway:['g⁰,g¹,…,gᵈ⁻¹ 两两不同。第一次返回的最小性给出了无重复性。',
        'The powers g⁰,g¹,…,g^(d−1) are pairwise distinct. Minimality of the first return prevents repetitions.'],
      binders:ordered,goal:'∀ i j : Fin d, i.val < j.val → gpow g i.val ≠ gpow g j.val',
      steps:['intro i j lt equal','have gapLt := Nat.lt_of_le_of_lt (Nat.sub_le j.val i.val) j.isLt',
        'apply hd.2.2 ⟨j.val - i.val, gapLt⟩ (Nat.sub_pos_of_lt lt)','apply cancelLeft G (gpow g i.val)',
        'rw [← powerAdd]', 'rw [Nat.add_comm i.val]', 'rw [Nat.sub_add_cancel (Nat.le_of_lt lt)]', 'rw [mul_one]','exact equal.symm'],
      options:{exact:['equal'],apply:['cancelLeft G (gpow g j.val)']},invalid:['intro i j lt equal\nexact hd.2.2 j (Nat.zero_lt_of_lt lt) equal'],
    },
    {
      name:'firstPowersMembers',
      title:['给任意幂分配一个位置','Give every power a place on the list'],
      intro:['firstPowers 枚举指数 0 到 d−1。已知 gᵈ=1，给定任意指数 n，要把 gⁿ 放到哪一格？',
        'The list firstPowers runs from exponent 0 to d−1. Given gᵈ=1, which entry represents the power with an arbitrary exponent n?'],
      hint:['位置是 n 除以 d 的余数。discardCycles 来自幂的加法律和除法带余公式。用 List.mem_map 在表项和指数之间转换。',
        'Use the remainder of n modulo d. The lemma discardCycles follows from the power addition law and division with remainder. List.mem_map translates between an entry and its exponent.'],
      takeaway:['一个周期内的幂遍历整个循环子群。任意高次幂都能化为这一行里的表项。',
        'One period runs through the entire cyclic subgroup. Every higher power reduces to an entry in this row.'],
      binders:ordered+' (x : G)',goal:'x ∈ firstPowers g d ↔ InPowers g x',
      steps:['constructor','intro listed','obtain ⟨i, _, hi⟩ := List.mem_map.mp listed','use i.val', 'exact hi',
        'intro power','obtain ⟨n, hn⟩ := power','apply List.mem_map.mpr','use ⟨n % d, Nat.mod_lt n hd.1⟩', 'constructor',
        'exact List.mem_finRange _','exact (discardCycles g hd.2.1 n).trans hn'],
      options:{exact:['List.mem_finRange _','hn'],apply:['List.mem_map.mp']},invalid:['constructor\nintro listed\nexact ⟨d, hd.2.1⟩'],
    },
    {
      name:'elementOrderDivides',
      title:['从子群的阶读出元素的阶','Read the element order from the subgroup'],
      intro:['table 给出 ⟨g⟩ 的有限陪集表。子群名单可以任意排序。把它和 firstPowers 对照，再用上一世界的拉格朗日定理证明 d 整除群阶。',
        'The finite coset table of ⟨g⟩ may list the subgroup in any order. Compare its members with firstPowers and apply the preceding world’s Lagrange theorem to prove d divides the group order.'],
      hint:['先用两个名单都无重复且成员完全相同，得到它们互为重排。firstPowers 的长度为 d，再代入 subgroupOrderDivides。',
        'Two duplicate-free lists with the same members are permutations of each other. The length of firstPowers is d. Substitute it into subgroupOrderDivides.'],
      takeaway:['ord(g)=|⟨g⟩|，而子群阶整除群阶，因此 ord(g) 整除 |G|。',
        'The order of g is the size of ⟨g⟩. Lagrange’s theorem then gives ord(g) ∣ |G|.'],
      binders:ordered+' '+table,goal:'d ∣ table.elements.length',
      steps:['have nd := firstPowersNodup g d (distinctBeforeReturn g d hd)',
        'have same := finiteListPerm nd table.members_nodup (fun x => (firstPowersMembers g d hd x).trans (table.member_iff x).symm)',
        'have len := same.length_eq','unfold firstPowers at len','rw [List.length_map, List.length_finRange] at len','rw [len]','exact subgroupOrderDivides (InPowers g) table'],
      options:{rw:['← len'],exact:['table.partition.length_eq']},invalid:['exact subgroupOrderDivides (InPowers g) table'],
    },
    {
      name:'nontrivialPowers',
      title:['排除一项的子群名单','Rule out a one-entry subgroup list'],
      intro:['设 g≠1。证明循环子群的名单不可能只有一项。哪两个群元素一定出现在这张名单上？',
        'Suppose g≠1. Show that its cyclic subgroup cannot have a one-entry list. Which two elements must occur?'],
      hint:['用指数 0 和 1 得到两个成员，再假设列表等于 [a]。它的每个成员都等于 a。',
        'Use exponents zero and one to produce two members. If the list were [a], both would equal a.'],
      takeaway:['非单位元生成的子群同时含有 1 和 g。这个观察会排除素数的平凡因子。',
        'The subgroup generated by a nonidentity element contains both 1 and g. This rules out the trivial divisor of a prime.'],
      binders:group+' '+table+' (different : g ≠ 1)',goal:'table.members.length ≠ 1',
      steps:['intro single','have unit := (table.member_iff 1).mpr ⟨0, rfl⟩',
        'have self := (table.member_iff g).mpr ⟨1, one_mul g⟩','obtain ⟨a, listed⟩ := List.length_eq_one_iff.mp single',
        'rw [listed, List.mem_singleton] at unit','rw [listed, List.mem_singleton] at self','exact different (self.trans unit.symm)'],
      options:{exact:['different unit','different self']},invalid:['intro single\nexact different single'],
    },
    {
      title:['素数阶时选谁作生成元？','Who generates a group of prime order?'],
      intro:['已知完整名单的长度为素数 p，任选 g≠1，并取 ⟨g⟩ 的陪集表。证明对每个 x 都存在一个指数 n 使 gⁿ=x。',
        'Let the full enumeration have prime length p. Pick any g≠1 and a coset table for ⟨g⟩. Show that every x equals gⁿ for some exponent n.'],
      hint:['子群大小是 p 的因子，所以只能是 1 或 p。排除第一种以后，完整名单与子群名单等长。fullSizeCovers 把等长和无重复转为成员证明。',
        'The subgroup size divides p, so it is either 1 or p. Exclude the first option. The lemma fullSizeCovers converts equal lengths of duplicate-free enumerations into subgroup membership.'],
      takeaway:['素数阶群是循环群，而且每个非单位元都是生成元。证明无需假设群交换。',
        'A group of prime order is cyclic, and every nonidentity element is a generator. The proof applies to arbitrary groups.'],
      binders:group+' '+table+' (prime : PrimeSize table.elements.length) (different : g ≠ 1)',goal:'∀ x : G, ∃ n : Nat, gpow g n = x',
      steps:['have divides := subgroupOrderDivides (InPowers g) table','rcases prime.2 _ divides with singleton | full',
        'exact False.elim (nontrivialPowers g table different singleton)','intro x','exact fullSizeCovers table full x'],
      options:{exact:['full','table.covers_group x']},invalid:['intro x\nexact ⟨0, rfl⟩'],
    },
  ],
});
