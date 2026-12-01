import { actionLevels, trianglePrelude } from './actions.js';
import { algebraWorld } from './lesson.js';
import { actionPrelude, subgroupSetDefinition } from './theory.js';

const action = '{G X : Type} [Group G] (A : Action G X) (x : X)';
const mapType = 'StabCosets A x → OrbitPoints A x';
const mapRule = '∀ (C : StabCosets A x) (g : G), C.val g ↔ A.act g x = (F C).val';
const mapContext = action + ' (F : ' + mapType + ') (lands : ' + mapRule + ')';
const orbitTheory = subgroupSetDefinition + `

def StabCoset {G X : Type} [Group G] (A : Action G X) (x : X) (h g : G) : Prop :=
  ∃ s, Fixes A x s ∧ h * s = g

def StabCosets {G X : Type} [Group G] (A : Action G X) (x : X) :=
  { C : G → Prop // ∃ h, C = StabCoset A x h }

def OrbitPoints {G X : Type} [Group G] (A : Action G X) (x : X) :=
  { y : X // InOrbit A x y }

def reached {G X : Type} [Group G] (A : Action G X) (x : X) (g : G) : OrbitPoints A x :=
  ⟨A.act g x, g, rfl⟩

def landingFiber {G X : Type} [Group G] (A : Action G X) (x y : X) (g : G) : Prop :=
  A.act g x = y

noncomputable def representative {G X : Type} [Group G] (A : Action G X) (x : X)
    (C : StabCosets A x) : G := Classical.choose C.property

theorem representative_spec {G X : Type} [Group G] (A : Action G X) (x : X)
    (C : StabCosets A x) : C.val = StabCoset A x (representative A x C) :=
  Classical.choose_spec C.property`;

export const orbitLevels = algebraWorld({
  id: 'algebra-orbit', title: ['轨道–稳定子定理', 'The orbit–stabilizer theorem'],
  description: ['把稳定子的左陪集看作群中的子集，证明这些子集恰好是各个轨道点的原像。',
    'View left cosets of the stabilizer as subsets of the group and identify them with the fibers over the orbit.'],
  prelude: actionPrelude,
  uses: ['same_destination_fixes', 'destination_iff_stabilizer'].map(name =>
    actionLevels.find(level => level.provedTheorem?.name === name).provedTheorem),
  afterUses: orbitTheory,
  lessons: [
    {
      name: 'stabilizer_is_subgroup',
      title: ['把固定 x 的元素收成子群', 'The elements fixing x form a subgroup'],
      intro: ['令 H 为固定 x 的所有群元素。你已见过 H 对乘法封闭。现在把它补成一份完整的子群证明，其中要说明逆元素也固定 x。',
        'Let H consist of all group elements fixing x. You have seen that H is closed under multiplication. Give the full subgroup proof, including closure under inverses.'],
      hint: ['若 g 固定 x，就在 A.act g x = x 的两边都让 g⁻¹ 作用。把左边合成一个作用，然后消去 g⁻¹ * g。',
        'If g fixes x, apply the move by g⁻¹ to both sides of A.act g x = x. Combine the moves on the left, then cancel g⁻¹ * g.'],
      takeaway: ['稳定子包含单位元，对乘法和求逆封闭。接下来可以取这个子群的左陪集。',
        'The stabilizer contains the identity and is closed under products and inverses. Its left cosets are now available.'],
      binders: action, goal: 'IsSubgroupSet (Fixes A x)',
      steps: ['constructor', 'exact A.one_act x', 'constructor', 'intro g h hg hh', 'change A.act (g * h) x = x',
        'rw [A.mul_act]', 'rw [hh]', 'exact hg', 'intro g hg', 'change A.act g⁻¹ x = x',
        'have undo := congrArg (A.act g⁻¹) hg', 'rw [← A.mul_act] at undo', 'rw [inv_mul] at undo',
        'rw [A.one_act] at undo', 'exact undo.symm'],
      options: { exact: ['hh', 'undo'], rw: ['mul_inv'] },
      invalid: ['constructor\nexact A.one_act x\nconstructor\nintro g h hg hh\nexact hg'],
    },
    {
      name: 'lands_iff_coset',
      packFull: true,
      title: ['两个动作相差哪个稳定子元素？', 'Recover the stabilizer element between two moves'],
      intro: ['用通常的集合定义读左陪集 hH，g 属于 hH 就表示有 s ∈ H 使 h * s = g。把之前的落点判别改写成这个形式。',
        'Read the left coset hH as a subset. Membership of g means that h * s = g for some s in the stabilizer H. Put the earlier destination criterion in this form.'],
      hint: ['从 h * s = g 可猜到 s = h⁻¹ * g。反过来，乘积 h * s 作用在 x 上时，里面的 s 固定 x。',
        'Solving h * s = g suggests s = h⁻¹ * g. Conversely, the inner move by s in the action of h * s fixes x.'],
      takeaway: ['到达 h 所到之处的全部动作，恰好组成左陪集 hH。',
        'All the motions reaching the destination of h form precisely the left coset hH.'],
      binders: action + ' (g h : G)', goal: 'A.act g x = A.act h x ↔ StabCoset A x h g',
      steps: ['constructor', 'intro same', 'use h⁻¹ * g', 'constructor',
        'exact (destination_iff_stabilizer A x g h).mp same', 'rw [← mul_assoc]', 'rw [mul_inv]', 'exact one_mul g',
        'intro member', 'obtain ⟨s, fixed, hs⟩ := member', 'rw [← hs]', 'rw [A.mul_act]', 'rw [fixed]'],
      options: { use: ['g * h⁻¹'], rw: ['inv_mul'] },
      invalid: ['constructor\nintro same\nexact (destination_iff_stabilizer A x g h).mp same'],
    },
    {
      name: 'fiber_is_coset',
      title: ['轨道点的整个原像', 'The entire fiber over an orbit point'],
      intro: ['任取轨道上一点 y。landingFiber A x y.val 是所有把 x 移到 y 的动作所成的集合。证明这个集合就是某个左陪集，两边的成员必须逐个对应。',
        'Take any point y in the orbit. Its fiber consists of all moves taking x to y. Identify this entire subset with a single left coset by comparing membership at an arbitrary move.'],
      hint: ['y.property 给出了到 y 的一个动作 h。以 h 为代表，对任意另一个动作 g，应用上一关的成员判别。',
        'The proof y.property supplies a move h reaching y. Use h as representative, and apply the previous membership criterion to any other move g.'],
      takeaway: ['对同一轨道点任选一个送达它的动作，都给出同一个原像集合。',
        'Any representative reaching the given orbit point describes the same fiber.'],
      binders: action + ' (y : OrbitPoints A x)', goal: '∃ h : G, landingFiber A x y.val = StabCoset A x h',
      steps: ['obtain ⟨h, arrives⟩ := y.property', 'use h', 'funext g', 'apply propext',
        'change A.act g x = y.val ↔ StabCoset A x h g', 'rw [← arrives]', 'exact lands_iff_coset A x g h'],
      options: { use: ['1'], exact: ['arrives'] },
      invalid: ['obtain ⟨h, arrives⟩ := y.property\nuse h\nexact arrives'],
    },
    {
      name: 'build_destination',
      title: ['让一个陪集给出一个落点', 'Assign a destination to each coset'],
      intro: ['StabCosets 的元素是子集 C，附带它是左陪集的证明。representative 为 C 取一个代表。用这个代表的落点定义 F，并验证 C 中每个动作都恰好落到 F C。',
        'An element C of StabCosets is a subset with a proof that it is a left coset. The function representative picks one representative. Define F from its destination, then characterize all moves in C.'],
      hint: ['reached 把一个动作的落点连同可达性证明包装成轨道点。用 representative_spec 将 C.val 换成以所选元素为代表的左陪集。',
        'The function reached packages a destination with its reachability witness. Use representative_spec to express C.val using the chosen representative.'],
      takeaway: ['F 的取值与选择哪一个代表无关，因为成员判别描述了 C 中所有动作的共同落点。',
        'The membership criterion describes the common destination of every move in C, so choosing a different representative gives the same point.'],
      binders: action, goal: '∃ F : ' + mapType + ', ' + mapRule,
      steps: ['use (fun C => reached A x (representative A x C))', 'intro C g', 'rw [representative_spec A x C]',
        'exact (lands_iff_coset A x g (representative A x C)).symm'],
      options: { use: ['(fun _ => reached A x 1)'] },
      invalid: ['use (fun _ => reached A x 1)\nintro C g\nrfl'],
    },
    {
      name: 'destination_injective',
      packFull: true,
      title: ['落点相同的两个陪集相等', 'Equal destinations determine equal cosets'],
      intro: ['设 F 满足刚证明的成员判别。若 F C 和 F D 相同，证明 C 与 D 相等。这里 C 和 D 都是子集，可以检查任意 g 属于哪一个。',
        'Suppose F satisfies the membership criterion. If F C and F D are equal, prove that the cosets C and D are equal by comparing their two membership predicates.'],
      hint: ['先用 Subtype.ext 转到集合，再用 funext 和 propext 固定任意 g。两次用 lands 改写，就能用上落点相同的条件。',
        'Use Subtype.ext for the underlying subsets, then funext and propext to compare membership of one g. Rewrite both membership tests using lands.'],
      takeaway: ['落点能够恢复整个原像集合，因此 F 是单射。', 'A destination determines its entire fiber, so F is injective.'],
      binders: mapContext, goal: 'Function.Injective F',
      steps: ['intro C D same', 'apply Subtype.ext', 'funext g', 'apply propext',
        'rw [lands C g]', 'rw [lands D g]', 'rw [same]'],
      options: { exact: ['same'] },
      invalid: ['intro C D same\nexact same'],
    },
    {
      name: 'destination_surjective',
      title: ['从轨道点取回一个原像', 'Use the fiber as the preimage'],
      intro: ['要让 F 命中轨道点 y，可以直接把 y 的整个原像作为输入的陪集。先证明它是合法的输入，再用一个到达 y 的动作识别落点。',
        'To hit an orbit point y, feed its whole fiber into F. First certify that the fiber is a coset, then use a move reaching y to identify its destination.'],
      hint: ['fiber_is_coset 给集合附上它所需的证书。若 g 把 x 移到 y，则 g 是该集合的一员。由 lands 可比较 y 与 F 的输出。',
        'The lemma fiber_is_coset certifies the subset. A move g reaching y belongs to this fiber, so lands compares y with the output of F.'],
      takeaway: ['每个轨道点都有一个陪集原像，F 是满射。', 'Each orbit point is the destination of a coset, giving surjectivity.'],
      binders: mapContext, goal: 'Function.Surjective F',
      steps: ['intro y', 'let C : StabCosets A x := ⟨landingFiber A x y.val, fiber_is_coset A x y⟩', 'use C',
        'obtain ⟨g, arrives⟩ := y.property', 'have member : C.val g := arrives',
        'have landsAt := (lands C g).mp member', 'apply Subtype.ext', 'exact landsAt.symm.trans arrives'],
      options: { exact: ['arrives', 'landsAt'] },
      invalid: ['intro y\nexact y.property'],
    },
    {
      name: 'orbit_stabilizer_bijection',
      title: ['组装一般的轨道–稳定子双射', 'Assemble the orbit–stabilizer bijection'],
      intro: ['现在只假定 G 是群、A 是群作用。构造从稳定子左陪集空间到 x 的轨道的双射，并保留如何判断陪集成员的公式。',
        'For an arbitrary group action, construct a bijection from the left cosets of the stabilizer onto the orbit of x. Retain the formula describing which moves land at each orbit point.'],
      hint: ['取出 build_destination 中的 F 和 lands。它们也是调用前两关的单射和满射证明所需的参数。',
        'Extract F and lands from build_destination. These are exactly the inputs to the injectivity and surjectivity proofs.'],
      takeaway: ['稳定子的指数等于轨道大小。这里构造的双射对无限群也成立。有限情形结合拉格朗日定理，即得群阶等于轨道大小乘稳定子阶。',
        'The index of the stabilizer equals the orbit size. The bijection works for infinite groups too. For finite groups, combining it with Lagrange’s theorem gives the product formula for group order.'],
      binders: action, goal: '∃ F : ' + mapType + ', (Function.Injective F ∧ Function.Surjective F) ∧ (' + mapRule + ')',
      steps: ['obtain ⟨F, lands⟩ := build_destination A x', 'use F', 'constructor', 'constructor',
        'exact destination_injective A x F lands', 'exact destination_surjective A x F lands', 'exact lands'],
      options: { exact: ['lands'] },
      invalid: ['obtain ⟨F, lands⟩ := build_destination A x\nuse F\nexact lands'],
    },
    {
      title: ['找出把左底角送往右底角的整个陪集', 'Identify the whole coset over the right vertex'],
      intro: ['回到等腰三角形，有保持不动和反射两个动作。把左底角送到右底角的动作包含反射。证明以反射为代表的稳定子左陪集只有这一个动作。',
        'Return to the two motions of the isosceles triangle. Reflection sends the left base vertex to the right one. Show that its entire stabilizer coset contains only this reflection.'],
      hint: ['用 lands_iff_coset 把陪集成员资格换成落点相同。再分开 stay 和 flip，让 Lean 计算它们的落点。',
        'Rewrite membership using lands_iff_coset, then split on stay versus flip and compute where they land.'],
      takeaway: ['左底角有两个轨道点，对应两个单元素陪集。顶点则只有一个轨道点，两个动作都属于它的稳定子。',
        'The left vertex has two orbit points and two singleton stabilizer cosets. At the tip there is one orbit point, and both moves are in the stabilizer.'],
      prelude: trianglePrelude.slice(actionPrelude.length),
      binders: '(m : Motion)', goal: 'StabCoset triangle Vertex.left Motion.flip m ↔ m = Motion.flip',
      steps: ['rw [← lands_iff_coset]', 'cases m', 'constructor', 'intro h', 'cases h', 'intro h', 'cases h',
        'constructor', 'intro h', 'rfl', 'intro h', 'rfl'],
      options: { rw: ['lands_iff_coset'] },
      invalid: ['rw [← lands_iff_coset]\nexact Iff.rfl'],
    },
  ],
});
