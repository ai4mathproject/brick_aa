import {inclusionPrinciple} from './quotient-principles.js';
import { algebraWorld } from './lesson.js';
import { cosetPrelude } from './theory.js';
import { groupResults } from './foundations.js';
import { cosetLevels } from './quotients.js';

const shiftFacts = cosetLevels.map(level => level.provedTheorem)
  .filter(fact => fact?.name === 'shiftInto' || fact?.name === 'cosetAfterShift');

const subgroup = '{G : Type} [Group G] (H : G → Prop)';
const enumeration = subgroup + ' (table : CosetTable H)';

export const tablePrelude = cosetPrelude + `

${inclusionPrinciple}

theorem distinctImage {A B : Type} (f : A → B) (xs : List A)
    (oneToOne : Function.Injective f) (distinct : xs.Nodup) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  apply distinct.imp
  intro a b ne same
  exact ne (oneToOne same)

def intoCoset {G : Type} [Group G] (H : G → Prop) (g : G) (h : {x // H x}) :
    {x // LeftCoset H g x} :=
  ⟨g * h.val, h.val, h.property, rfl⟩

def cosetRow {G : Type} [Group G] (members : List G) (g : G) : List G :=
  members.map (fun h => g * h)

structure CosetTable {G : Type} [Group G] (H : G → Prop) where
  one_mem : H 1
  div_closed : DivClosed H
  members : List G
  members_nodup : members.Nodup
  member_iff (x : G) : x ∈ members ↔ H x
  elements : List G
  elements_nodup : elements.Nodup
  covers_group (x : G) : x ∈ elements
  reps : List G
  partition : (reps.flatMap (cosetRow members)).Perm elements`;

export const lagrangeLevels = algebraWorld({
  id: 'algebra-lagrange',
  title: ['陪集计数与拉格朗日定理', 'Counting cosets and Lagrange’s theorem'],
  description: ['构造 H 和 gH 之间的双射，按陪集清点有限群，再用群阶排除不可能的子群。',
    'Construct a bijection between H and gH, count a finite group by its cosets, and rule out an impossible subgroup order.'],
  prelude: tablePrelude,
  uses: [...groupResults, ...shiftFacts],
  lessons: [
    {
      name: 'translateBack',
      title: ['把陪集元素带回 H', 'Translate a coset element back into H'],
      intro: ['给定 x ∈ gH。若想用逆平移 x ↦ g⁻¹ * x，先得证明得到的元素确实属于 H。',
        'Take x in the coset gH. To use x ↦ g⁻¹ * x as the reverse translation, show that the result lies in H.'],
      hint: ['hx 记录了一个 h ∈ H 和等式 g * h = x。用这个等式反向替换 x，然后消去 g。',
        'Unpack hx to get h in H with g * h = x. Replace x using that equality backwards, then undo the multiplication by g.'],
      takeaway: ['对 gH 中的任意 x，g⁻¹ * x 都属于 H。由此可以定义逆平移。',
        'Every x in gH gives an element g⁻¹ * x of H, so reverse translation has the required codomain.'],
      binders: subgroup + ' (g x : G) (hx : LeftCoset H g x)', goal: 'H (g⁻¹ * x)',
      steps: ['obtain ⟨h, hh, eq⟩ := hx', 'rw [← eq]', 'rw [undoLeft G g h]', 'exact hh'],
      options: {rw: ['eq', 'mul_inv'], exact: ['hx']},
      invalid: ['obtain ⟨h, hh, eq⟩ := hx\nexact hh'],
    },
    {
      packFull: true,
      title: ['交出双射的逆映射', 'Construct the inverse of translation'],
      intro: ['intoCoset H g 把 h ∈ H 送到 g * h ∈ gH。选一个反向映射，再分别验证从 H 出发和从 gH 出发都能回到原点。这里 h.val 是元素，h.property 是成员证明。',
        'The map intoCoset H g sends h in H to g * h in gH. Supply a map in the opposite direction and check both round trips. The field h.val is the element and h.property proves membership.'],
      hint: ['构造子类型元素时要同时给出值和成员证明。比较两个子类型元素时，Subtype.ext 把目标化为值相等。',
        'Pair the inverse translate with the membership proof from the last level. Subtype.ext reduces each round trip to equality of the underlying values.'],
      takeaway: ['左乘 g 与左乘 g⁻¹ 互为逆，H 与 gH 因而等势。这个结论也适用于无限群。',
        'Left translation by g and by g⁻¹ are mutual inverses. H and gH therefore have the same cardinality, even in an infinite group.'],
      prelude: `def reverseTranslation {G : Type} [Group G] (H : G → Prop) (g : G)
    (x : {a : G // LeftCoset H g a}) : {a : G // H a} :=
  ⟨g⁻¹ * x.val, translateBack H g x.val x.property⟩`,
      binders: subgroup + ' (g : G)',
      goal: '∃ back : {x // LeftCoset H g x} → {x // H x}, (∀ h, back (intoCoset H g h) = h) ∧ (∀ x, intoCoset H g (back x) = x)',
      steps: ['use reverseTranslation H g', 'constructor',
        'intro h', 'apply Subtype.ext', 'exact undoLeft G g h.val',
        'intro x', 'apply Subtype.ext', 'change g * (g⁻¹ * x.val) = x.val',
        'rw [← mul_assoc]', 'rw [mul_inv]', 'rw [one_mul]'],
      options: {apply: ['propext'], rw: ['mul_assoc', 'inv_mul'], exact: ['h.property']},
      invalid: ['use fun x => ⟨x.val, x.property⟩'],
    },
    {
      name: 'ownCoset',
      title: ['每个元素都有座位', 'Find a place for each element'],
      intro: ['为了用陪集划分群，先证明所有左陪集合起来覆盖 G。给定任意 x，把它放进以它自己为代表的陪集 xH。',
        'To partition the group into cosets, first show that the left cosets cover G. Place an arbitrary element x in the coset xH that it represents.'],
      hint: ['要使 x * h = x，可以选 H 里的哪个元素作见证？', 'Which element of H gives x * h = x?'],
      takeaway: ['对每个 x，x ∈ xH。因此左陪集覆盖整个群。', 'Each x belongs to xH, so the left cosets cover the whole group.'],
      binders: subgroup + ' (oneIn : H 1) (x : G)', goal: 'LeftCoset H x x',
      steps: ['use 1', 'constructor', 'exact oneIn', 'exact mul_one x'],
      options: { exact: ['one_mul x']},
      invalid: ['exact ⟨x, oneIn, mul_one x⟩'],
    },
    {
      name: 'meetingCosetsEqual',
      title: ['相交的两个陪集为何相等？', 'Why do intersecting cosets coincide?'],
      intro: ['若 x 同时在 gH 和 kH 里，把 x 选为两个陪集的公共代表。用上一章的换代表定理证明 gH = kH。',
        'Suppose gH and kH share an element x. Use x as a common representative and apply the change-of-representative theorem from the previous chapter to prove gH = kH.'],
      hint: ['从两个成员条件分别取出 g * h = x 和 k * j = x。cosetAfterShift 给出 (g * h)H = gH，同理可得与 kH 的等式。',
        'Unpack both memberships to obtain g * h = x and k * j = x. The theorem cosetAfterShift gives (g * h)H = gH, and likewise for kH.'],
      takeaway: ['任意元素都属于某个陪集，而相交的陪集相等。因此不同的左陪集两两不交，构成 G 的划分。',
        'Every element belongs to a coset, and any two cosets that meet coincide. The distinct left cosets are therefore pairwise disjoint and partition G.'],
      binders: subgroup + ' (mulClosed : ∀ a b, H a → H b → H (a * b)) (invClosed : ∀ a, H a → H (a⁻¹)) (g k x : G) (inG : LeftCoset H g x) (inK : LeftCoset H k x)',
      goal: 'LeftCoset H g = LeftCoset H k',
      steps: ['obtain ⟨h, hh, hg⟩ := inG', 'obtain ⟨j, hj, hk⟩ := inK',
        'have first := cosetAfterShift H mulClosed invClosed g h hh',
        'have second := cosetAfterShift H mulClosed invClosed k j hj',
        'rw [hg] at first', 'rw [hk] at second', 'exact first.symm.trans second'],
      options: {exact: ['first', 'second', 'first.trans second.symm'], rw: ['← hg', '← hk']},
      invalid: ['obtain ⟨h, hh, hg⟩ := inG\nobtain ⟨j, hj, hk⟩ := inK\nhave sameRep : g = k := hg.trans hk.symm\nrw [sameRep]'],
    },
    {
      title: ['检查一行里究竟有哪些元素', 'Identify the members of a row'],
      intro: ['members 列出了 H 的全部元素。把每个表项左乘 g 得到 cosetRow members g。证明这一行的成员正好是 gH 中的元素。',
        'The list members enumerates H. Multiplying every entry on the left by g forms cosetRow members g. Prove that membership in this row is precisely membership in gH.'],
      hint: ['List.mem_map.mp 可以找出原表项，.mpr 可把一个原表项送入新表。用 listed 在列表成员与 H 的成员之间转换。',
        'List.mem_map.mp extracts an original entry and .mpr inserts an image. Use listed to translate between list membership and membership in H.'],
      takeaway: ['逐项平移一张子群名单就能列出整个陪集。两个方向都用到了同一个代表元见证。',
        'Translating the subgroup list entry by entry enumerates the whole coset. The same witness works in both membership tests.'],
      binders: subgroup + ' (members : List G) (listed : ∀ h, h ∈ members ↔ H h) (g x : G)',
      goal: 'x ∈ cosetRow members g ↔ LeftCoset H g x',
      steps: ['constructor', 'intro hx', 'obtain ⟨h, hh, eq⟩ := List.mem_map.mp hx',
        'use h', 'constructor', 'exact (listed h).mp hh', 'exact eq', 'intro hx', 'obtain ⟨h, hh, eq⟩ := hx',
        'apply List.mem_map.mpr', 'use h', 'constructor', 'exact (listed h).mpr hh', 'exact eq'],
      options: {apply: ['List.mem_map.mp'], exact: ['hx', '⟨h, hh, eq⟩']},
      invalid: ['constructor\nintro hx\nexact hx'],
    },
    {
      title: ['平移后会不会重名？', 'Can translation repeat an entry?'],
      intro: ['原来的名单没有重复元素。证明平移后的名单仍无重复，而且长度相同。长度相同本身无法排除重复。',
        'The original list has no duplicates. Prove that the translated list has no duplicates either and keeps the same length. The length alone cannot detect repetitions.'],
      hint: ['用 distinctImage 把名单不重复的问题化成两个条件：平移是单射，原表不重复。若 g*a=g*b，可以从左边消去 g。',
        'Use distinctImage to reduce the problem to injectivity of translation and distinctness of the original list. Cancel g on the left of g*a=g*b.'],
      takeaway: ['平移的单射性保证每个陪集元素只占一个位置。List.length_map 给出每行的位置数。',
        'Injectivity of translation ensures each coset element occupies just one place. List.length_map counts those places.'],
      binders: '{G : Type} [Group G] (members : List G) (distinct : members.Nodup) (g : G)',
      goal: '(cosetRow members g).Nodup ∧ (cosetRow members g).length = members.length',
      steps: ['constructor', 'apply distinctImage', 'intro a b he',
        'exact cancelLeft G g he', 'exact distinct', 'exact List.length_map _'],
      options: {exact: ['distinct', 'he'], apply: ['List.pairwise_map.mp']},
      invalid: ['constructor\nexact distinct'],
    },
    {
      name: 'countCosetRows',
      title: ['按行归纳计数', 'Count the rows by induction'],
      intro: ['reps 每列出一个代表元，就添上它的一行。flatMap 把这些行依次接起来。对代表元名单归纳，算出总长度。',
        'Each representative in reps supplies one row. flatMap concatenates those rows. Induct on the list of representatives to count all entries.'],
      hint: ['空表贡献零。添加第一行后，List.length_append 将它与尾表分开；Nat.succ_mul 把多一行也展开成加法。',
        'The empty list contributes zero. For a new first row use List.length_append to separate its length. Nat.succ_mul expresses one extra row on the product side.'],
      takeaway: ['有 k 行、每行 m 项，逐行拼接后共有 k * m 个位置。接下来要用划分条件把位置数变成群的阶。',
        'Concatenating k rows of m entries produces k * m positions. The partition condition will turn this count of positions into a group order.'],
      binders: '{G : Type} [Group G] (members : List G)',
      goal: '∀ reps : List G, (reps.flatMap (cosetRow members)).length = reps.length * members.length',
      steps: ['apply List.rec', 'exact (Nat.zero_mul members.length).symm', 'intro g tail ih',
        'rw [List.flatMap_cons]', 'rw [List.length_append]', 'rw [ih]', 'rw [List.length_cons, Nat.succ_mul]',
        'change (members.map (fun h => g * h)).length + tail.length * members.length = tail.length * members.length + members.length',
        'rw [List.length_map]', 'exact Nat.add_comm _ _'],
      options: {rw: ['Nat.mul_succ', 'List.length_append'], exact: ['Nat.add_assoc _ _ _']},
      invalid: ['apply List.rec\nexact (Nat.zero_mul members.length).symm\nintro g tail ih\nexact ih'],
    },
    {
      name: 'lagrangeTable',
      title: ['把总长度读成群的阶', 'Read the count as the group order'],
      intro: ['H 含 1 且对 a * b⁻¹ 封闭。每个不同的左陪集选一个代表组成 reps，members 和 elements 分别不重不漏地列出 H 和 G。CosetTable 的 partition 记录这个选择：把各行拼起来，恰好是 elements 的重排。由此推导群阶公式。',
        'H contains 1 and is closed under a * b⁻¹. Choose one representative per distinct coset for reps. The lists members and elements enumerate H and G without repetition. The partition field of CosetTable records this choice by certifying that the concatenated rows are a permutation of elements. Deduce the group order formula.'],
      hint: ['重排保持长度。先把 elements 的长度换成拼接表的长度，再使用上一关的归纳结论。',
        'A permutation preserves length. Replace the length of elements with the length of the concatenation, then apply your induction result.'],
      takeaway: ['每个群元素恰好占一个位置：|G| = [G:H] · |H|，其中指数 [G:H] 是陪集行数。',
        'Every element of G occupies exactly one position. Thus |G| = [G:H] · |H|, where the index [G:H] counts coset rows.'],
      binders: enumeration, goal: 'table.elements.length = table.reps.length * table.members.length',
      steps: ['have hp := table.partition.length_eq', 'rw [← hp]', 'exact countCosetRows table.members table.reps'],
      options: {rw: ['hp'], exact: ['table.partition', 'table.partition.length_eq']},
      invalid: ['exact table.partition.length_eq'],
    },
    {
      name: 'subgroupOrderDivides',
      title: ['为整除关系选择见证', 'Supply the divisibility witness'],
      intro: ['证明子群的阶整除群的阶。Lean 要求选出一个自然数 k，使 |G| = |H| * k。你已证明的乘积把两个因子写成了另一种顺序。',
        'Show that the subgroup order divides the group order. Lean asks for k such that |G| = |H| * k. The product you proved lists the two factors in the other order.'],
      hint: ['用陪集行数作见证，然后交换自然数乘法的因子。',
        'Use the number of coset rows as your witness, then commute the two natural-number factors.'],
      takeaway: ['拉格朗日定理给出了整除关系的具体见证，也就是子群的指数。',
        'Lagrange’s formula supplies the divisibility witness explicitly. It is the index of the subgroup.'],
      binders: enumeration, goal: 'table.members.length ∣ table.elements.length',
      steps: ['use table.reps.length', 'rw [lagrangeTable H table]', 'exact Nat.mul_comm _ _'],
      options: { exact: ['lagrangeTable H table']},
      invalid: ['use table.members.length\nexact lagrangeTable H table'],
    },
    {
      title: ['十阶群能有四阶子群吗？', 'Can a group of order ten have a subgroup of order four?'],
      intro: ['群元素的完整名单有十项。有人声称某个子群 H 的名单恰好有四项。用上一关的整除性检验这个说法。',
        'The complete enumeration of a group has ten entries. Someone claims that a subgroup H has exactly four entries. Test the claim using the divisibility result.'],
      hint: ['暂且接受 H 有四个元素。把两个阶代入整除关系，剩下的是一个可以判定的自然数命题。',
        'Assume for the moment that H has four elements. Substitute both orders into the divisibility statement and check the resulting numerical claim.'],
      takeaway: ['四不整除十，因此十阶群没有四阶子群。这条推理适用于阿贝尔群和非阿贝尔群。',
        'Four does not divide ten, so no group of order ten has a subgroup of order four. Commutativity of the group operation was never needed.'],
      binders: enumeration + ' (orderTen : table.elements.length = 10)', goal: 'table.members.length ≠ 4',
      steps: ['intro orderFour', 'have hd := subgroupOrderDivides H table', 'rw [orderTen, orderFour] at hd',
        'have zeroRemainder : 2 = 0 := Nat.mod_eq_zero_of_dvd hd', 'exact Nat.succ_ne_zero 1 zeroRemainder'],
      options: {have: ['hd := lagrangeTable H table'], exact: ['hd', 'orderTen']},
      invalid: ['intro orderFour\nhave hd := subgroupOrderDivides H table\nexact hd'],
    },
  ],
});
