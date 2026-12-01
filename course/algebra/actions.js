import { algebraWorld } from './lesson.js';
import { actionPrelude, groupPrelude } from './theory.js';

const actionContext = '{G X : Type} [Group G] (A : Action G X)';
const actions = algebraWorld({
  id: 'algebra-actions',
  title: ['群作用', 'Group actions'],
  prelude: actionPrelude,
  lessons: [
    {
      title: ['点属于自己的轨道', 'A point in its own orbit'],
      intro: ['群作用让每个群元素移动一个点。InOrbit A x y 表示有某个元素把 x 移到 y。先为 x 移到自身选一个见证。',
        'A group element acts by moving a point. InOrbit A x y asks for an element that moves x to y. Choose a witness that always takes x to itself.'],
      hint: ['即使不知道群里还有哪些元素，仍有一个元素在每个点上都是恒等变换。',
        'Which element acts as the identity at every point?'],
      takeaway: ['单位元给出了轨道关系的自反性。', 'The identity witnesses reflexivity of the orbit relation.'],
      binders: actionContext + ' (x : X)', goal: 'InOrbit A x x',
      steps: ['use 1', 'exact A.one_act x'],
      options: { exact: ['rfl', 'A.one_act x'] },
      invalid: ['use 1\nexact rfl'],
    },
    {
      title: ['把两次移动合起来', 'Compose two moves'],
      intro: ['已知 x 可以移到 y，y 可以移到 z。取出两段行程各自的群元素，找出一次把 x 移到 z 的元素。',
        'One element takes x to y and another takes y to z. Unpack the two witnesses and compose their moves.'],
      hint: ['若先走 g 再走 k，左作用的合成元素是 k * g。展开乘积的作用后便能依次使用两条等式。',
        'In a left action, doing g first and k next corresponds to k * g. Expand this action to use both equations.'],
      takeaway: ['群的乘法把两次移动接起来，因此轨道关系具有传递性。', 'Group multiplication makes reachability transitive.'],
      binders: actionContext + ' (x y z : X) (hxy : InOrbit A x y) (hyz : InOrbit A y z)',
      goal: 'InOrbit A x z',
      steps: ['obtain ⟨g, hg⟩ := hxy', 'obtain ⟨k, hk⟩ := hyz', 'use k * g', 'rw [A.mul_act]', 'rw [hg]', 'exact hk'],
      options: { use: ['g * k'], rw: ['A.one_act', 'hk'] },
      invalid: ['obtain ⟨g, hg⟩ := hxy\nobtain ⟨k, hk⟩ := hyz\nuse g * k\nrw [A.mul_act, hg]'],
    },
    {
      title: ['沿轨道返回', 'Reverse a move'],
      intro: ['g 把 x 移到 y。选一个元素把 y 移回 x，再用作用公理核对这趟返程。',
        'The element g moves x to y. Choose an element for the return trip, then verify its action.'],
      hint: ['把 y 换成 A.act g x，再把嵌套的作用合成一个乘积的作用。',
        'Replace y by A.act g x. Read the action law backwards to combine the nested actions.'],
      takeaway: ['逆元给出了轨道关系的对称性。结合前两关，每个点恰好属于一个轨道。',
        'Inverses make reachability symmetric. Together with reflexivity and transitivity, this partitions the points into orbits.'],
      binders: actionContext + ' (g : G) (x y : X) (hg : A.act g x = y)', goal: 'InOrbit A y x',
      steps: ['use g⁻¹', 'rw [← hg]', 'rw [← A.mul_act]', 'rw [inv_mul]', 'exact A.one_act x'],
      options: { use: ['g', '1'], rw: ['hg', 'mul_inv'] },
      invalid: ['use g\nrw [← hg, ← A.mul_act, inv_mul]'],
    },
    {
      title: ['固定一点的元素相乘', 'Multiply two stabilizing elements'],
      intro: ['点 x 的稳定子由固定 x 的元素组成。给定其中两个元素 g 和 h，检查 g * h 对 x 的作用。',
        'The stabilizer of x consists of the elements that fix it. If g and h both fix x, determine what their product does.'],
      hint: ['展开 Fixes 的目标。先消去内层的 h，再使用 g 固定 x 的条件。',
        'Unfold the goal Fixes. Start with the inner action by h, then use the fact that g fixes x.'],
      takeaway: ['稳定子对乘法封闭。群作用把这一条子群条件转化成了函数复合。',
        'The stabilizer is closed under multiplication because a product acts by composing its two moves.'],
      binders: actionContext + ' (x : X) (g h : G) (hg : Fixes A x g) (hh : Fixes A x h)',
      goal: 'Fixes A x (g * h)',
      steps: ['change A.act (g * h) x = x', 'rw [A.mul_act]', 'rw [hh]', 'exact hg'],
      options: { rw: ['A.one_act', 'hg'] },
      invalid: ['change A.act (g * h) x = x\nrw [A.mul_act, hg]'],
    },
    {
      name: 'same_destination_fixes',
      title: ['同一个落点与稳定子', 'Two movers with one destination'],
      intro: ['g 和 h 都把 x 送到同一个点。先用 g 走，再撤销 h，证明这个相对位移落在 x 的稳定子里。',
        'The moves g and h take x to the same point. Follow g by the inverse of h and prove that the result lies in the stabilizer of x.'],
      hint: ['h⁻¹ * g 作用在 x 上时，先出现 g 的作用。利用相同落点的条件换成 h，再向回合并两个作用。',
        'Expand the action of h⁻¹ * g. Replace the move by g with the move by h, then combine the actions.'],
      takeaway: ['到达同一轨道点的群元素相差一个稳定子元素。这正是轨道与稳定子陪集之间的联系。',
        'Elements with the same destination differ by a stabilizer element. This connects orbit points with cosets of the stabilizer.'],
      binders: actionContext + ' (x : X) (g h : G) (same : A.act g x = A.act h x)',
      goal: 'Fixes A x (h⁻¹ * g)',
      steps: ['change A.act (h⁻¹ * g) x = x', 'rw [A.mul_act]', 'rw [same]', 'rw [← A.mul_act]', 'rw [inv_mul]', 'exact A.one_act x'],
      options: { rw: ['mul_inv', 'A.one_act'] },
      invalid: ['change A.act (h⁻¹ * g) x = x\nrw [A.one_act]'],
    },
    {
      title: ['共轭作用下的固定点', 'Fixed points of conjugation'],
      intro: ['现在群作用在自己身上，g 将 z 送到 g * z * g⁻¹。已知 z 与所有元素交换，证明每次共轭都固定它。',
        'Let the group act on itself by conjugation, sending z to g * z * g⁻¹. Show that an element commuting with every g is fixed.'],
      hint: ['只在 g * z 处用交换条件。重新加括号后，g 与它的逆元相邻。',
        'Commute g past z using the given equation. Reassociate to put g next to its inverse.'],
      takeaway: ['中心里的每个元素都有一个单点共轭类。', 'Every central element has a singleton conjugacy class.'],
      binders: '{G : Type} [Group G] (z : G) (central : ∀ a : G, a * z = z * a) (g : G)',
      goal: '(g * z) * g⁻¹ = z',
      steps: ['rw [central g]', 'rw [mul_assoc]', 'rw [mul_inv]', 'exact mul_one z'],
      options: { rw: ['← mul_assoc', 'inv_mul', 'central z'] },
      invalid: ['rw [mul_inv]'],
    },
    {
      name: 'destination_iff_stabilizer',
      packFull: true,
      title: ['稳定子的陪集刻画落点', 'Stabilizer cosets characterize destinations'],
      intro: ['我们已经证明，从相同落点可以得到一个稳定子元素。现在证明两个群元素把 x 移到同一点，当且仅当它们相差一个稳定子元素。',
        'You have one direction of the criterion. Prove that two elements take x to the same point exactly when their relative displacement belongs to the stabilizer.'],
      hint: ['正向使用前面证明的 same_destination_fixes。反向从 h⁻¹ * g 固定 x 出发，在等式两侧都让 h 作用，合并乘积并消去相邻的逆元。',
        'Use same_destination_fixes for the forward direction. For the converse, act by h on both sides of the fixed-point equation, combine the two actions and cancel the inverse.'],
      takeaway: ['现在两个方向都成立。从 g 到其落点的映射在每个稳定子左陪集上恒定，不同陪集恰好给出不同的轨道点。',
        'The destination map is constant on each left coset of the stabilizer, and distinct cosets give distinct orbit points.'],
      binders: actionContext + ' (x : X) (g h : G)', goal: 'A.act g x = A.act h x ↔ Fixes A x (h⁻¹ * g)',
      steps: ['constructor', 'exact same_destination_fixes A x g h', 'intro fixed',
        'change A.act (h⁻¹ * g) x = x at fixed', 'have undo := congrArg (A.act h) fixed',
        'rw [← A.mul_act] at undo', 'rw [← mul_assoc] at undo', 'rw [mul_inv] at undo',
        'rw [one_mul] at undo', 'exact undo'],
      options: { exact: ['fixed'], have: ['undo := congrArg (A.act g) fixed'] },
      invalid: ['constructor\nintro same\nexact A.one_act x'],
    },
  ],
});

// The two motions are the identity and reflection across the symmetry axis of an
// isosceles triangle. All lists below are complete enumerations without multiplicity.
export const trianglePrelude = actionPrelude + `

inductive Motion where
  | stay | flip
  deriving DecidableEq

inductive Vertex where
  | tip | left | right
  deriving DecidableEq

def compose : Motion → Motion → Motion
  | .stay, h => h
  | .flip, .stay => .flip
  | .flip, .flip => .stay

instance : Group Motion where
  mul := compose
  ofNat := .stay
  inv g := g
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

def move : Motion → Vertex → Vertex
  | .stay, x => x
  | .flip, .tip => .tip
  | .flip, .left => .right
  | .flip, .right => .left

def triangle : Action Motion Vertex where
  act := move
  one_act x := rfl
  mul_act g h x := by cases g <;> cases h <;> cases x <;> rfl

def motions : List Motion := [.stay, .flip]

def orbitOf (x : Vertex) : List Vertex :=
  (motions.map (fun g => triangle.act g x)).eraseDups

def stabilizerOf (x : Vertex) : List Motion :=
  motions.filter (fun g => decide (triangle.act g x = x))`;

// Label the vertices modulo three. The pair (i, flip) acts by x ↦ i ± x,
// so the group law below follows by composing the two affine maps.
export const triangleSymmetryDefinition = `

abbrev TriangleSym := Fin 3 × Bool

def composeSym (a b : TriangleSym) : TriangleSym :=
  (if a.2 then a.1 - b.1 else a.1 + b.1, xor a.2 b.2)

def inverseSym (a : TriangleSym) : TriangleSym :=
  (if a.2 then a.1 else -a.1, a.2)

instance (P : TriangleSym → Prop) [DecidablePred P] : Decidable (∀ a, P a) :=
  decidable_of_iff _ Prod.forall.symm

instance : Group TriangleSym where
  mul := composeSym
  ofNat := (0, false)
  inv := inverseSym
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

def onVertex (g : TriangleSym) (x : Fin 3) : Fin 3 :=
  g.1 + (if g.2 then -x else x)

theorem onVertex_mul : ∀ g h x, onVertex (g * h) x = onVertex g (onVertex h x) := by decide
theorem onVertex_faithful : ∀ g h, (∀ x, onVertex g x = onVertex h x) → g = h := by decide

def rotation : TriangleSym := (1, false)
def reflection : TriangleSym := (0, true)

def allSym : List TriangleSym :=
  (List.finRange 3).flatMap (fun i => [(i, false), (i, true)])

theorem allSym_complete : ∀ g : TriangleSym, g ∈ allSym := by decide
theorem allSym_nodup : allSym.Nodup := by decide
theorem rotation_reflection_ne : rotation * reflection ≠ reflection * rotation := by decide

def classOf (x : TriangleSym) : List TriangleSym :=
  (allSym.map (fun g => (g * x) * Group.inv g)).eraseDups

def coverClasses (r s : TriangleSym) : Bool :=
  allSym.all (fun g => (classOf 1 ++ classOf r ++ classOf s).contains g)`;

export const sixSymmetries = groupPrelude + triangleSymmetryDefinition;

const subgroupChecks = sixSymmetries + `

def divisionClosed (H : List TriangleSym) : Bool :=
  H.all (fun a => H.all (fun b => H.contains (a * Group.inv b)))`;

const subgroupEnumeration = subgroupChecks + `

def selections {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let tails := selections xs
    tails ++ tails.map (fun tail => x :: tail)

def membershipMask (H : List TriangleSym) : Nat :=
  allSym.foldl (fun code g => 2 * code + (if H.contains g then 1 else 0)) 0

theorem every_mask_once : (selections allSym).map membershipMask = List.range 64 := by decide

def subgroupCount (k : Nat) : Nat :=
  ((selections allSym).filter (fun H => H.length == k && !H.isEmpty && divisionClosed H)).length`;

// Finite arithmetic supplied to the group-theory problems. Learners decide
// which divisor list to use and which alternatives violate the Sylow congruence.
export const orderFifteenFacts = `theorem threePositive : 0 < (3 : Nat) := by decide
theorem threeBelowFive : (3 : Nat) < 5 := by decide`;

const divisorFacts = orderFifteenFacts + `

theorem divisorsFour {n : Nat} (hd : n ∣ 4) : n=1 ∨ n=2 ∨ n=4 := by
  have bound := Nat.le_of_dvd (Nat.zero_lt_succ 3) hd
  have table : ∀ k : Fin 5, k.val ∣ 4 → k.val=1 ∨ k.val=2 ∨ k.val=4 := by decide
  exact table ⟨n, Nat.lt_succ_of_le bound⟩ hd

theorem divisorsFive {n : Nat} (hd : n ∣ 5) : n=1 ∨ n=5 := by
  have bound := Nat.le_of_dvd (Nat.zero_lt_succ 4) hd
  have table : ∀ k : Fin 6, k.val ∣ 5 → k.val=1 ∨ k.val=5 := by decide
  exact table ⟨n, Nat.lt_succ_of_le bound⟩ hd

theorem twoRemainder : (2 : Nat) % 3 ≠ 1 := by decide
theorem fiveRemainder : (5 : Nat) % 3 ≠ 1 := by decide`;

const counting = algebraWorld({
  id: 'algebra-counting',
  title: ['有限群的计数', 'Counting in finite groups'],
  lessons: [
    {
      title: ['画出底角的轨道', 'Trace the orbit of a base vertex'],
      intro: ['等腰三角形上有两个动作，保持不动和沿对称轴反射。反射固定顶点 tip，交换两个底角。找一个把 left 移到 right 的动作。',
        'An isosceles triangle admits two chosen motions, staying put and reflecting in its axis. Reflection fixes the tip and exchanges the base vertices. Find a motion from left to right.'],
      hint: ['为轨道关系填入 Motion.flip。选定动作和顶点后，Lean 能直接算出落点。',
        'Try Motion.flip as the witness. Once both the motion and the vertex are known, Lean can compute the destination.'],
      takeaway: ['两个底角属于同一轨道，顶点单独构成另一个轨道。',
        'The base vertices belong to one orbit, and the tip forms the other.'],
      prelude: trianglePrelude, binders: '', goal: 'InOrbit triangle Vertex.left Vertex.right',
      steps: ['use Motion.flip', 'rfl'],
      options: { use: ['Motion.stay'] }, invalid: ['use Motion.stay\nrfl'],
    },
    {
      title: ['逐点验证轨道–稳定子公式', 'Count an orbit and its stabilizer'],
      intro: ['orbitOf 列出不同落点，stabilizerOf 列出固定该点的动作。验证对每个顶点，两张表的长度相乘都等于动作总数。',
        'The list orbitOf records distinct destinations. The list stabilizerOf records the motions fixing a vertex. Check that their lengths multiply to the total number of motions at each vertex.'],
      hint: ['先对 x 分类。顶点的两个表长为 1 和 2，底角的两个表长为 2 和 1。',
        'Split on x. At the tip the lengths are 1 and 2. At each base vertex they are 2 and 1.'],
      takeaway: ['轨道越大，每个落点对应的动作就越少。这个三角形作用给出了轨道–稳定子定理的一个完整算例。',
        'A larger orbit leaves fewer motions per destination. This verifies the orbit–stabilizer formula for the entire triangle action.'],
      prelude: trianglePrelude, binders: '(x : Vertex)',
      goal: '(orbitOf x).length * (stabilizerOf x).length = motions.length',
      steps: ['cases x', 'rfl', 'rfl', 'rfl'], options: { cases: ['motions'] },
      invalid: ['rfl'],
    },
    {
      title: ['从二元轨道数出固定点的奇偶性', 'Count fixed points modulo two'],
      intro: ['一个对合的轨道大小是 1 或 2。fixed 数单点轨道，pairs 数二元轨道。用这组轨道分解说明总点数和固定点数同奇偶。',
        'The orbits of an involution have size one or two. Here fixed counts singleton orbits and pairs counts two-point orbits. Use the orbit decomposition to compare parities.'],
      hint: ['先将 total 换成两个轨道贡献之和。选择加上模数的倍数不改变余数这条规则。',
        'Replace total by the two contributions. Apply the remainder rule for adding a multiple of the modulus.'],
      takeaway: ['在奇数个点上，对合一定有固定点。双点轨道无法单独凑出奇数。',
        'An involution of an odd number of points has a fixed point. Two-point orbits alone cannot account for an odd total.'],
      binders: '(total fixed pairs : Nat) (orbits : total = fixed + 2 * pairs)',
      goal: 'total % 2 = fixed % 2',
      steps: ['rw [orbits]', 'exact Nat.add_mul_mod_self_left fixed 2 pairs'], options: { rw: ['← orbits'] },
      invalid: ['exact congrArg (fun k : Nat => k % 2) orbits'],
    },
    {
      title: ['在六阶群中寻找二阶和三阶元素', 'Find elements of orders two and three'],
      intro: ['把正三角形的顶点标为模 3 的数。rotation 把 x 送到 x + 1，reflection 把 x 送到 −x。Cauchy 定理预言这个六阶群中存在二阶和三阶元素。分别找出一个并验算。',
        'Label the vertices of an equilateral triangle modulo 3. The rotation adds 1 and the reflection negates the label. Cauchy’s theorem predicts elements of orders two and three in this group of six symmetries. Exhibit one of each.'],
      hint: ['先分开两个存在目标。反射两次回到原位，而旋转需要三次。在每个分支里既要检查乘积，也要排除单位元。',
        'Separate the two existence goals. Reflecting twice returns every vertex to its place. Rotating takes three turns. In each branch check the product and exclude the identity.'],
      takeaway: ['你为整除 6 的两个素数各找到了一个见证。由于 2 和 3 是素数，非单位元满足相应幂等于单位元时，其阶正好是该素数。',
        'You produced a witness for each prime dividing six. A nonidentity element whose p-th power is the identity has order p when p is prime.'],
      prelude: sixSymmetries, binders: '',
      goal: '(∃ t : TriangleSym, t ≠ 1 ∧ t * t = 1) ∧ (∃ r : TriangleSym, r ≠ 1 ∧ (r * r) * r = 1)',
      steps: ['constructor', 'use reflection', 'constructor', 'decide', 'rfl', 'use rotation', 'constructor',
        'decide', 'rfl'],
      options: { use: ['(1 : TriangleSym)'] },
      invalid: ['constructor\nuse rotation\nconstructor\ndecide\nrfl'],
    },
    {
      title: ['用共轭类分解六阶群', 'Decompose a group of six into conjugacy classes'],
      intro: ['仍用正三角形的六种对称。classOf x 枚举所有 g * x * g⁻¹ 并去掉重复。单位元独占一类，请为剩下的两类选代表，使类大小分别为 2、3，并检查三个类覆盖整个群。',
        'Stay with the six symmetries of the equilateral triangle. The list classOf x contains the distinct conjugates g * x * g⁻¹. The identity forms its own class. Choose representatives for classes of sizes two and three, and check that the three classes cover the group.'],
      hint: ['共轭可把一个非平凡旋转换成反向旋转，也可把一个反射轴移到另一个。先选两个代表，再逐个核验类大小和覆盖条件。',
        'Conjugation can reverse the direction of a nonidentity rotation and can move a reflection axis to another axis. Choose the two representatives first, then check the class sizes and coverage.'],
      takeaway: ['类方程是 6 = 1 + 2 + 3。两个非平凡旋转在同一类，三个反射在另一类，单位元是唯一的中心元素。',
        'The class equation is 6 = 1 + 2 + 3. The nonidentity rotations form one class, the reflections form another, and the identity is the only central element.'],
      prelude: sixSymmetries, binders: '',
      goal: '∃ r s : TriangleSym, (classOf 1).length = 1 ∧ (classOf r).length = 2 ∧ (classOf s).length = 3 ∧ coverClasses r s = true',
      steps: ['use rotation', 'use reflection', 'constructor', 'rfl', 'constructor', 'rfl', 'constructor', 'rfl',
        'rfl'],
      options: { use: ['(1 : TriangleSym)'] },
      invalid: ['use reflection\nuse rotation\nconstructor\nrfl\nconstructor\nrfl'],
    },
    {
      number: 9,
      title: ['挑出一个三阶子群', 'Build a subgroup of order three'],
      intro: ['在六种三角形对称中，从单位元开始，再选两个不同的对称组成 H。要证明 H 是子群，请验证列表没有重复、非空，而且对每个 a、b 都含 a * b⁻¹。',
        'Start with the identity and choose two more triangle symmetries to form H. Verify that its list has no duplicates, is nonempty, and contains a * b⁻¹ whenever it contains a and b.'],
      hint: ['考虑依次旋转零次、一次、两次所得的对称。确定列表后，divisionClosed 会逐对检查这三个元素。',
        'Try zero, one and two turns. Once the list is fixed, divisionClosed checks each pair of its three elements.'],
      takeaway: ['这三个旋转构成循环子群。3 是整除 6 的最大 3 的幂，因此你找到了一个 Sylow 3 子群。',
        'These three rotations form a cyclic subgroup. Since 3 is the largest power of 3 dividing 6, it is a Sylow 3-subgroup.'],
      prelude: subgroupChecks, binders: '',
      goal: '∃ a b : TriangleSym, let H := [(1 : TriangleSym), a, b]; H.Nodup ∧ H.length = 3 ∧ H ≠ [] ∧ divisionClosed H = true',
      steps: ['use rotation', 'use rotation * rotation', 'constructor', 'decide', 'constructor', 'rfl',
        'constructor', 'decide', 'rfl'],
      options: { use: ['reflection', 'rotation * reflection'] },
      invalid: ['use rotation\nuse reflection\nconstructor\ndecide\nconstructor\nrfl\nconstructor\ndecide\nrfl'],
    },
    {
      number: 10,
      title: ['枚举子群，数出两个 Sylow 个数', 'Count the Sylow subgroups by enumeration'],
      intro: ['allSym 将六个元素各列一次。沿表依次选择取或不取，得到 64 种不同子集，每个子集恰好出现一次。subgroupCount k 保留大小为 k 且满足非空和除法封闭的子集。先猜二阶与三阶子群各有几个，再验证各自的整除和同余条件。',
        'The list allSym contains each of the six elements once. Keeping or skipping each entry gives 64 different subsets, one per sequence of choices. The function subgroupCount k retains the nonempty, division-closed subsets of size k. Choose the two subgroup counts, then verify both Sylow constraints for each.'],
      hint: ['每个反射和单位元组成一个二阶子群，三条反射轴给出三个不同子群。两个非平凡旋转生成同一个三阶子群。',
        'Each reflection pairs with the identity to give an order-two subgroup, one for each of the three axes. Both nonidentity rotations generate the same order-three subgroup.'],
      takeaway: ['六阶三角形群有三个 Sylow 2 子群和一个 Sylow 3 子群。计数的是不同的子群；同一子群的两个生成元只贡献一次。',
        'The triangle group of order six has three Sylow 2-subgroups and one Sylow 3-subgroup. Two generators of the same subgroup contribute once to the count.'],
      prelude: subgroupEnumeration, binders: '',
      goal: '∃ n₂ n₃ : Nat, subgroupCount 2 = n₂ ∧ subgroupCount 3 = n₃ ∧ (n₂ ∣ 3 ∧ n₂ % 2 = 1) ∧ (n₃ ∣ 2 ∧ n₃ % 3 = 1)',
      steps: ['use 3', 'use 1', 'constructor', 'rfl', 'constructor', 'rfl', 'constructor', 'constructor',
        'exact Nat.dvd_refl 3', 'rfl', 'constructor', 'exact Nat.one_dvd 2', 'rfl'],
      options: { use: ['2', '4'] },
      invalid: ['use 3\nuse 2\nconstructor\nrfl\nconstructor\nrfl'],
    },
    {
      number: 6,
      title: ['从 Sylow 的两个条件推出唯一性', 'Turn the Sylow constraints into uniqueness'],
      intro: ['Sylow 计数定理给出 n 整除余因子 m，且 n 模素数 p 余 1。这里把两个条件作为已知，证明 m 小于 p 时只有一个 Sylow p 子群。',
        'The Sylow counting theorem gives two constraints on the number n of Sylow p-subgroups. It divides the cofactor m and is 1 modulo p. Use these facts to prove uniqueness when m is smaller than p.'],
      hint: ['正整数 m 的约数至多为 m。于是 n < p，n 除以 p 的余数就是 n 本身。',
        'A divisor of positive m is at most m. This puts n below p, so taking its remainder leaves it unchanged.'],
      takeaway: ['这是 Sylow 计数定理的一个应用。这个判据可反复用于阶为两个不同素数之积的群。',
        'This consequence of the Sylow counting theorem applies repeatedly to groups whose order is the product of two distinct primes.'],
      name: 'unique_of_small_cofactor',
      binders: '(n m p : Nat) (hm : 0 < m) (hmp : m < p) (hd : n ∣ m) (hc : n % p = 1)',
      goal: 'n = 1',
      steps: ['have bound := Nat.le_of_dvd hm hd', 'have small := Nat.lt_of_le_of_lt bound hmp', 'exact (Nat.mod_eq_of_lt small).symm.trans hc'],
      options: { exact: ['hc', 'Nat.mod_eq_of_lt small'] },
      invalid: ['exact hc'],
    },
    {
      number: 7, prelude: divisorFacts,
      title: ['十二阶群可能有几个 Sylow 3 子群？', 'Count the possibilities at order twelve'],
      intro: ['12 = 3 · 4。让 n 表示 Sylow 3 子群的个数。列出 4 的所有正约数，再用同余条件逐个筛选。',
        'Write 12 = 3 · 4 and let n count Sylow 3-subgroups. List the positive divisors of four and filter them using the congruence.'],
      hint: ['divisorsFour 给出三个候选 1、2、4。比较每个候选除以 3 的余数，用 twoRemainder 排除其中一个。',
        'The rule divisorsFour gives candidates 1, 2 and 4. Compare their remainders modulo three and use twoRemainder to discard one.'],
      takeaway: ['1 和 4 均通过这两个数值条件。仅凭这两个条件无法判断某个具体十二阶群取哪一个值。',
        'Both 1 and 4 meet the two numerical conditions. These constraints alone leave both possibilities open.'],
      binders: '(n : Nat) (hd : n ∣ 4) (hc : n % 3 = 1)', goal: 'n = 1 ∨ n = 4',
      steps: ['rcases divisorsFour hd with one | two | four', 'left', 'exact one', 'rw [two] at hc',
        'exact False.elim (twoRemainder hc)', 'right', 'exact four'],
      options: { exact: ['Or.inl rfl', 'Or.inr rfl'] },
      invalid: ['rcases divisorsFour hd with one | two | four\nleft\nexact one\nright\nexact two'],
    },
    {
      number: 8, prelude: divisorFacts,
      title: ['十五阶群的两类 Sylow 子群', 'Both Sylow counts at order fifteen'],
      intro: ['15 = 3 · 5。分别求出 Sylow 3 子群和 Sylow 5 子群的个数。对 5 可沿用余因子判据，对 3 还要排除一个数值。',
        'At order 15, determine the numbers of Sylow 3- and 5-subgroups. Reuse the cofactor criterion for 5. For 3, eliminate one candidate by divisibility.'],
      hint: ['n₃ 整除 5，只可能为 1 或 5。比较余数可排除 5。证明另一半时，把 n₅、3、5 代入上一条唯一性判据。',
        'Since n₃ divides 5, its only candidates are 1 and 5. Eliminate 5 using the remainder condition. For n₅ apply the earlier criterion with cofactor 3 and prime 5.'],
      takeaway: ['两个 Sylow 子群都唯一。由于共轭仍是同阶 Sylow 子群，唯一性还说明这两个子群都正规。',
        'Both Sylow subgroups are unique. Conjugation preserves Sylow subgroups for each prime, so both unique subgroups are normal.'],
      binders: '(n₃ n₅ : Nat) (d₃ : n₃ ∣ 5) (c₃ : n₃ % 3 = 1) (d₅ : n₅ ∣ 3) (c₅ : n₅ % 5 = 1)',
      goal: 'n₃ = 1 ∧ n₅ = 1',
      steps: ['constructor', 'rcases divisorsFive d₃ with one | five', 'exact one', 'rw [five] at c₃',
        'exact False.elim (fiveRemainder c₃)',
        'exact unique_of_small_cofactor n₅ 3 5 threePositive threeBelowFive d₅ c₅'],
      options: { exact: ['c₃', 'c₅'] },
      invalid: ['constructor\nrcases divisorsFive d₃ with one | five\nexact one\nexact five'],
    },
  ],
});

export { actions as actionLessons, counting as countingLevels };
export const actionLevels = [...actions, ...counting];
