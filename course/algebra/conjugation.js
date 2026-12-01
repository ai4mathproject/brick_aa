import { algebraWorld } from './lesson.js';
import { groupResults } from './foundations.js';
import { groupPrelude, subgroupSetDefinition } from './theory.js';
import { countingLevels, triangleSymmetryDefinition, orderFifteenFacts } from './actions.js';

export const conjElementDefinition = `def conjElem {G : Type} [Group G] (g x : G) : G := (g * x) * g⁻¹`;

const conjugationTheory = subgroupSetDefinition + `

${conjElementDefinition}

def conjSet {G : Type} [Group G] (g : G) (H : G → Prop) (y : G) : Prop :=
  ∃ x : G, H x ∧ conjElem g x = y

def IsNormal {G : Type} [Group G] (H : G → Prop) : Prop :=
  IsSubgroupSet H ∧ ∀ g x, H x → H (conjElem g x)

theorem conjUnit {G : Type} [Group G] (g : G) : conjElem g 1 = 1 := by
  change (g * 1) * g⁻¹ = 1
  rw [mul_one, mul_inv]

theorem conjOne {G : Type} [Group G] (x : G) : conjElem 1 x = x := by
  have hi := inv_mul (1 : G)
  rw [mul_one] at hi
  change (1 * x) * (1 : G)⁻¹ = x
  rw [one_mul, hi, mul_one]

theorem conjSetOne {G : Type} [Group G] (H : G → Prop) : conjSet 1 H = H := by
  funext y
  apply propext
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [conjOne] at hxy
    exact hxy ▸ hx
  · intro hy
    exact ⟨y, hy, conjOne y⟩

theorem conjMul {G : Type} [Group G] (g a b : G) :
    conjElem g (a * b) = conjElem g a * conjElem g b := by
  change (g * (a * b)) * g⁻¹ = ((g * a) * g⁻¹) * ((g * b) * g⁻¹)
  rw [mul_assoc (g * a) g⁻¹ ((g * b) * g⁻¹)]
  rw [mul_assoc g b g⁻¹]
  rw [undoLeft G g (b * g⁻¹)]
  rw [mul_assoc g a (b * g⁻¹)]
  rw [mul_assoc g (a * b) g⁻¹]
  rw [mul_assoc a b g⁻¹]

theorem conjInv {G : Type} [Group G] (g a : G) : conjElem g a⁻¹ = (conjElem g a)⁻¹ := by
  apply identifyInverse G (conjElem g a)
  rw [← conjMul, mul_inv, conjUnit]`;

const triangleSubgroups = triangleSymmetryDefinition + `

abbrev rotations (x : TriangleSym) : Prop := x.2 = false
abbrev oneAxis (x : TriangleSym) : Prop := x = 1 ∨ x = reflection

theorem rotations_subgroup : IsSubgroupSet rotations := by
  unfold IsSubgroupSet
  decide

theorem oneAxis_subgroup : IsSubgroupSet oneAxis := by
  unfold IsSubgroupSet
  decide

theorem movedAxisOutside : ¬ oneAxis (conjElem rotation reflection) := by decide

theorem conjugatedFlag (g x : TriangleSym) :
    (conjElem g x).2 = xor (xor g.2 x.2) g.2 := rfl`;

const group = '{G : Type} [Group G]';

export const conjugationLevels = algebraWorld({
  id: 'algebra-conjugation',
  title: ['共轭与正规子群', 'Conjugation and normal subgroups'],
  description: ['用共轭移动整个子群，检验哪些子群留在原位，并解释唯一的 Sylow 子群为什么正规。',
    'Move entire subgroups by conjugation, test which ones stay fixed, and explain why a unique Sylow subgroup is normal.'],
  prelude: groupPrelude,
  uses: [...groupResults, countingLevels.find(level => level.provedTheorem?.name === 'unique_of_small_cofactor').provedTheorem],
  afterUses: conjugationTheory,
  lessons: [
    {
      title: ['把三角形的转向翻过来', 'Reverse a triangle rotation'],
      intro: ['rotation 让三角形转 120°。conjElem g rotation 表示 g * rotation * g⁻¹。找一个非单位元 g，使这个乘积变成反方向的旋转。',
        'The symmetry rotation turns a triangle by 120°. The element conjElem g rotation is g * rotation * g⁻¹. Find a nonidentity g that turns this into a rotation in the opposite direction.'],
      hint: ['想象把透明三角板翻面后再观察原来的转向。从 reflection 与 rotation 里挑一个作见证。',
        'Imagine viewing the same turn from the other side of a transparent triangle. Choose reflection or rotation as your witness.'],
      takeaway: ['沿对称轴反射会把 rotation 变成 rotation⁻¹。共轭把群元素送到另一个具体可计算的群元素。',
        'Reflection conjugates rotation to rotation⁻¹. Conjugation sends one group element to another that you can compute.'],
      prelude: triangleSymmetryDefinition, binders: '',
      goal: '∃ g : TriangleSym, g ≠ 1 ∧ conjElem g rotation = rotation⁻¹',
      steps: ['use reflection', 'constructor', 'decide', 'rfl'],
      options: {use: ['rotation', '1']},
      invalid: ['use rotation\ndecide\nrfl'],
    },
    {
      name: 'conjCompose',
      title: ['两次共轭合成哪一次？', 'Compose two conjugations'],
      intro: ['先用 h 共轭 x，再用 g 共轭所得结果。把两次操作写成一次，用你在群方程中已证明的乘积取逆公式检查顺序。',
        'First conjugate x by h, then conjugate the result by g. Combine the two moves, using your inverse-of-a-product theorem to track the order of the factors.'],
      hint: ['把 (g * h)⁻¹ 展开为 h⁻¹ * g⁻¹。接下来只需移动括号，使 h 与 h⁻¹ 围住 x，g 与 g⁻¹ 围住整段。',
        'Expand (g * h)⁻¹ as h⁻¹ * g⁻¹. Reassociate until h and h⁻¹ surround x and g and g⁻¹ surround that product.'],
      takeaway: ['合成元素是 g * h。这个公式与 conjOne 一同给出群在自身上的共轭作用。',
        'The combined element is g * h. This formula and conjOne give the conjugation action of a group on itself.'],
      binders: group + ' (g h x : G)', goal: 'conjElem (g * h) x = conjElem g (conjElem h x)',
      steps: ['change ((g * h) * x) * (g * h)⁻¹ = (g * ((h * x) * h⁻¹)) * g⁻¹',
        'rw [reverseProduct G g h]', 'rw [mul_assoc g h x]', 'rw [← mul_assoc (g * (h * x)) h⁻¹ g⁻¹]',
        'rw [mul_assoc g (h * x) h⁻¹]'],
      options: {rw: ['reverseProduct G h g', '← mul_assoc g h x']},
      invalid: ['change ((g * h) * x) * (g⁻¹ * h⁻¹) = (g * ((h * x) * h⁻¹)) * g⁻¹'],
    },
    {
      packFull: true,
      title: ['追踪两次移动前的成员', 'Trace a member through two images'],
      intro: ['conjSet g H 包含每个从 H 中的某个 x 共轭而来的元素。证明先移动整个集合两次和用 g * h 移动一次得到同一集合。',
        'The set conjSet g H consists of elements obtained by conjugating some x in H. Prove that moving the set twice gives its image under g * h.'],
      hint: ['正向先找中转元素 u，再找它的原像 x。反向从 x 构造中转元素 conjElem h x。两个方向都能用 conjCompose。',
        'In the forward direction unpack the intermediate point u and then its source x. In reverse, choose conjElem h x for the intermediate point. Use conjCompose in both directions.'],
      takeaway: ['元素上的群作用也作用在子集上。集合相等是逐个成员证明的，两个方向各自需要一个原像。',
        'Conjugation also acts on subsets. To identify these two images you supplied a preimage for each direction of membership.'],
      binders: group + ' (g h : G) (H : G → Prop)', goal: 'conjSet g (conjSet h H) = conjSet (g * h) H',
      steps: ['funext y', 'apply propext', 'constructor', 'intro hy', 'obtain ⟨u, hu, hgu⟩ := hy',
        'obtain ⟨x, hx, hxu⟩ := hu', 'use x', 'constructor', 'exact hx', 'rw [conjCompose, hxu]', 'exact hgu',
        'intro hy', 'obtain ⟨x, hx, hxy⟩ := hy', 'use conjElem h x', 'constructor', 'use x', 'exact ⟨hx, rfl⟩',
        'rw [← conjCompose]', 'exact hxy'],
      options: {use: ['u', 'conjElem g x']},
      invalid: ['funext y\napply propext\nconstructor\nintro hy\nobtain ⟨u, hu, hgu⟩ := hy\nexact ⟨u, hu, hgu⟩'],
    },
    {
      title: ['子群在共轭后仍是子群', 'Transport the subgroup laws'],
      intro: ['取 H 的共轭像。为了检查子群的三个条件，分别为单位元、两个像元素的积、一个像元素的逆选择 H 中的原像。',
        'Take a conjugate of the subgroup H. To verify the three subgroup conditions, find preimages in H for the identity, a product and an inverse.'],
      hint: ['若 u 和 v 分别来自 a 和 b，就用 a * b 作乘积的原像。对于逆元使用 a⁻¹。conjUnit、conjMul 和 conjInv 检查相应的等式。',
        'If u and v come from a and b, use a * b for the product. Use a⁻¹ for the inverse. The equations are conjUnit, conjMul and conjInv.'],
      takeaway: ['因此共轭作用可以限制在所有子群组成的集合上。下一关可以问这个作用固定了哪些子群。',
        'Conjugation restricts to an action on the set of subgroups. You can now ask which subgroups it fixes.'],
      binders: group + ' (g : G) (H : G → Prop) (hs : IsSubgroupSet H)', goal: 'IsSubgroupSet (conjSet g H)',
      steps: ['constructor', 'use 1', 'constructor', 'exact hs.1', 'exact conjUnit g', 'constructor',
        'intro u v hu hv', 'obtain ⟨a, ha, rfl⟩ := hu', 'obtain ⟨b, hb, rfl⟩ := hv', 'use a * b',
        'constructor', 'exact hs.2.1 a b ha hb', 'exact conjMul g a b', 'intro u hu', 'obtain ⟨a, ha, rfl⟩ := hu', 'use a⁻¹',
        'constructor', 'exact hs.2.2 a ha', 'exact conjInv g a'],
      options: {exact: ['⟨b * a, hs.2.1 b a hb ha, conjMul g b a⟩', '⟨a, ha, rfl⟩']},
      invalid: ['constructor\nuse g\nconstructor\nexact hs.1'],
    },
    {
      name: 'normalIffFixed',
      packFull: true,
      title: ['把逐元素封闭变成集合相等', 'Turn elementwise closure into equality'],
      intro: ['IsNormal H 要求 H 是子群，并且每个成员在任意共轭下仍属于 H。证明这恰好意味着每次共轭都把整个 H 送回它自己。',
        'IsNormal H means H is a subgroup and every conjugation sends its members back into H. Prove this is equivalent to every conjugate set being exactly H.'],
      hint: ['从成员封闭直接得到 conjSet g H 包含于 H。要反向包含，给 y 选原像 conjElem g⁻¹ y。反过来已知集合相等时，可把目标改写为共轭像的成员资格。',
        'Closure directly gives containment of conjSet g H in H. For reverse containment choose conjElem g⁻¹ y as the preimage of y. In the converse direction, rewrite membership in H as membership in the image.'],
      takeaway: ['正规子群就是子群共轭作用的全局不动点。使用 g⁻¹ 提供了由包含得到相等所缺的方向。',
        'A normal subgroup is a global fixed point of conjugation on subgroups. Using g⁻¹ supplied the missing containment.'],
      binders: group + ' (H : G → Prop) (hs : IsSubgroupSet H)', goal: 'IsNormal H ↔ ∀ g, conjSet g H = H',
      steps: ['constructor', 'intro hn g', 'funext y', 'apply propext', 'constructor', 'intro hy',
        'obtain ⟨x, hx, rfl⟩ := hy', 'exact hn.2 g x hx', 'intro hy', 'use conjElem g⁻¹ y',
        'apply And.intro (hn.2 g⁻¹ y hy)', 'rw [← conjCompose, mul_inv, conjOne]', 'intro fixed', 'apply And.intro hs',
        'intro g x hx', 'rw [← fixed g]', 'use x', 'exact ⟨hx, rfl⟩'],
      options: {use: ['conjElem g y'], rw: ['fixed g', 'inv_mul']},
      invalid: ['constructor\nintro hn g\nexact hn.2 g'],
    },
    {
      title: ['三次旋转组成正规子群', 'The rotation subgroup is normal'],
      intro: ['三角形的一个对称用 (i, flip) 表示，三个旋转都满足 flip = false。检查 g * x * g⁻¹ 的翻转标志，证明共轭把旋转留在旋转子群中。',
        'A triangle symmetry is represented by (i, flip). The three rotations have flip = false. Track the flip flag of g * x * g⁻¹ to show conjugation preserves the rotation subgroup.'],
      hint: ['conjugatedFlag 把目标化成三个布尔值的异或。中间标志来自 x，两端标志都来自 g。代入 hx 后按 g 的标志分类。',
        'conjugatedFlag expresses the final flag as the xor of three flags. The middle one comes from x and both ends come from g. Substitute hx and split on the flag of g.'],
      takeaway: ['共轭可以把 120° 旋转换成 240° 旋转，两者始终属于同一个三阶正规子群。',
        'Conjugation can exchange the rotations through 120° and 240°. Both remain in the same normal subgroup of order three.'],
      prelude: triangleSubgroups, binders: '', goal: 'IsNormal rotations',
      steps: ['constructor', 'exact rotations_subgroup', 'intro g x hx', 'change (conjElem g x).2 = false',
        'rw [conjugatedFlag, hx]', 'cases g.2', 'rfl', 'rfl'],
      options: {cases: ['x.2'], exact: ['hx']},
      invalid: ['constructor\nexact rotations_subgroup\nintro g x hx\nexact hx'],
    },
    {
      title: ['让一条反射轴移动', 'Move one reflection axis'],
      intro: ['oneAxis 只含单位元和一个指定的反射。证明它是子群，再选一个共轭和一个成员，反驳它的正规性。',
        'The set oneAxis contains the identity and one chosen reflection. Verify the subgroup condition, then choose a conjugation and a member that refute normality.'],
      hint: ['让被共轭的元素取 reflection，用 rotation 把它的轴转到另一条轴。把结果与原来两个元素比较，用 movedAxisOutside 给出具体反例。',
        'Conjugate reflection by rotation to move its axis to a different one. Compare with the two original elements and use movedAxisOutside as a concrete counterexample.'],
      takeaway: ['反射子群的某个共轭是另一个二阶子群。要否定正规性，找到一次把成员送出集合的共轭就够了。',
        'One conjugate of this reflection subgroup is a different subgroup of order two. A single member moved outside the subgroup disproves normality.'],
      prelude: triangleSubgroups, binders: '', goal: 'IsSubgroupSet oneAxis ∧ ¬ IsNormal oneAxis',
      steps: ['constructor', 'exact oneAxis_subgroup', 'intro hn', 'have member : oneAxis reflection := Or.inr rfl',
        'have moved := hn.2 rotation reflection member', 'exact movedAxisOutside moved'],
      options: {have: ['moved := hn.2 reflection reflection member', 'moved := hn.2 1 reflection member']},
      invalid: ['constructor\nexact oneAxis_subgroup\nintro hn\nhave member : oneAxis reflection := Or.inr rfl\nhave moved := hn.2 reflection reflection member\nexact movedAxisOutside moved'],
    },
    {
      name: 'uniqueMemberNormal',
      title: ['唯一的 Sylow 子群为什么正规？', 'Why is a unique Sylow subgroup normal?'],
      intro: ['对固定素数 p，Sylow p 子群的共轭仍是 Sylow p 子群。这一性质在题中由 stable 给出。设 H 是这个家族的唯一成员。对任意 g，先判定 conjSet g H 属于哪个家族，再推出 H 正规。',
        'For a fixed prime p, conjugating a Sylow p-subgroup gives another Sylow p-subgroup. The hypothesis stable supplies this property. Suppose H is the only member of this family. Locate each conjSet g H in the family and deduce that H is normal.'],
      hint: ['用 normalIffFixed 把目标改为每个共轭像都等于 H。unique 要求证明该像是家族成员，stable 正好能把 belongs 变成这份证据。',
        'Use normalIffFixed to reduce the goal to equality of every conjugate with H. To apply unique, establish membership of that image by applying stable to belongs.'],
      takeaway: ['唯一性在一个共轭不变的家族里给出正规性。因此在 Sylow 计数问题中，一旦得到 nₚ = 1，就能把数值结论转成一个正规子群。',
        'Uniqueness inside a conjugation-invariant family implies normality. In particular, a Sylow count of nₚ = 1 yields a normal subgroup.'],
      binders: group + ' (family : (G → Prop) → Prop) (H : G → Prop) (belongs : family H) (subgroups : ∀ K, family K → IsSubgroupSet K) (stable : ∀ g K, family K → family (conjSet g K)) (unique : ∀ K, family K → K = H)',
      goal: 'IsNormal H',
      steps: ['apply (normalIffFixed H (subgroups H belongs)).mpr', 'intro g', 'apply unique', 'exact stable g H belongs'],
      options: {exact: ['belongs', 'unique H belongs'], apply: ['(normalIffFixed H (subgroups H belongs)).mp']},
      invalid: ['apply (normalIffFixed H (subgroups H belongs)).mpr\nintro g\nexact unique H belongs'],
    },
    {
      prelude: orderFifteenFacts,
      title: ['从十五阶群的计数得到正规性', 'From a count to normality at order fifteen'],
      intro: ['把十五阶群的所有 Sylow 5 子群各列一次，得到表 L，已知 H 在表中。Sylow 计数给出 L 的长度整除 3、模 5 余 1；共轭后的子群也在表中。用这些条件推出 H 正规。',
        'Let L list the Sylow 5-subgroups of a group of order fifteen, each once, with H in L. Sylow counting gives a length dividing 3 and congruent to 1 modulo 5. The list also contains each conjugate. Deduce that H is normal.'],
      hint: ['先用有限群计数一章的 unique_of_small_cofactor 证明长度为 1。List.length_eq_one_iff.mp 把表写成 [U]。利用 List.eq_of_mem_singleton 把任意成员和 H 都识别为 U。',
        'First use unique_of_small_cofactor from the counting chapter to show the length is one. List.length_eq_one_iff.mp writes the list as [U]. Use List.eq_of_mem_singleton to identify any member and H with U.'],
      takeaway: ['长度为 1 的计数结论给出了唯一性。结合共轭下封闭，就能断定十五阶群的 Sylow 5 子群正规。',
        'A count of one gives uniqueness. Closure under conjugation then makes the Sylow 5-subgroup of a group of order fifteen normal.'],
      binders: group + ' (L : List (G → Prop)) (H : G → Prop) (member : H ∈ L) (subgroups : ∀ K, K ∈ L → IsSubgroupSet K) (stable : ∀ g K, K ∈ L → conjSet g K ∈ L) (divides : L.length ∣ 3) (residue : L.length % 5 = 1)',
      goal: 'IsNormal H',
      steps: ['have count := unique_of_small_cofactor L.length 3 5 threePositive threeBelowFive divides residue',
        'apply uniqueMemberNormal (fun K ↦ K ∈ L) H member subgroups stable', 'intro K hK',
        'obtain ⟨U, hU⟩ := List.length_eq_one_iff.mp count', 'rw [hU] at hK', 'rw [hU] at member',
        'exact (List.eq_of_mem_singleton hK).trans (List.eq_of_mem_singleton member).symm'],
      options: {exact: ['List.eq_of_mem_singleton hK', 'stable 1 H member']},
      invalid: ['apply uniqueMemberNormal (fun K ↦ K ∈ L) H member subgroups stable\nintro K hK\nexact hK'],
    },
  ],
});
