import { algebraWorld } from './lesson.js';
import { actionPrelude, groupPrelude } from './theory.js';
import { permutationTheory } from './permutations.js';
import { dihedralPrelude } from './dihedral-theory.js';
import { groupResults } from './foundations.js';

const tableTheory = `def total {T : Type} (weight : T → Nat) : List T → Nat
  | [] => 0
  | x :: xs => weight x + total weight xs

theorem totalZero {T : Type} (xs : List T) : total (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change 0 + total _ xs = 0; rw [Nat.zero_add, ih]
theorem totalAppend {T : Type} (w : T → Nat) (xs ys : List T) :
    total w (xs++ys) = total w xs + total w ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change w x + total w (xs++ys) = w x + total w xs + total w ys
    rw [ih,Nat.add_assoc]

theorem totalPerm {T : Type} (w : T → Nat) {xs ys : List T} (p : xs.Perm ys) :
    total w xs = total w ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (w x + ·) ih
  | swap x y zs => exact Nat.add_left_comm _ _ _
  | trans _ _ h k => exact h.trans k

theorem sumFourTerms (a b c d : Nat) : [a,b,c,d].sum = a+b+c+d := by
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem eightPositive : 0 < (8 : Nat) := Nat.zero_lt_succ 7

theorem totalRows {T U : Type} (w : U → Nat) (row : T → List U) (reps : List T) :
    total w (reps.flatMap row) = total (fun r => total w (row r)) reps := by
  induction reps with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,totalAppend,ih]; rfl
theorem equalWeights {T : Type} (w : T → Nat) (c : Nat) :
    ∀ xs : List T, (∀ x∈xs, w x=c) → total w xs = xs.length*c := by
  intro xs
  induction xs with
  | nil => intro; exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    intro each
    change w x + total w xs = (xs.length+1)*c
    rw [each x List.mem_cons_self, ih (fun y hy => each y (List.mem_cons_of_mem _ hy)), Nat.succ_mul]
    exact Nat.add_comm _ _

def fixedCell {G X : Type} [Group G] [DecidableEq X] (A : Action G X) (g : G) (x : X) : Nat :=
  if A.act g x = x then 1 else 0

structure OrbitTable {G X : Type} [Group G] [DecidableEq X] (A : Action G X) where
  moves : List G
  moves_nodup : moves.Nodup
  all_moves (g : G) : g ∈ moves
  points : List X
  points_nodup : points.Nodup
  all_points (x : X) : x ∈ points
  reps : List X
  rows : X → List X
  self_mem (r : X) (hr : r∈reps) : r∈rows r
  orbit_mem (r x : X) (hr : r∈reps) : x∈rows r ↔ InOrbit A r x
  partition : (reps.flatMap rows).Perm points
  orbit_size (r x : X) (hr : r∈reps) (hx : x∈rows r) :
    (rows r).length * total (fun g => fixedCell A g x) moves = moves.length

theorem totalAsSum {T : Type} (w : T → Nat) (xs : List T) : total w xs = (xs.map w).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change w x + total w xs = (w x :: xs.map w).sum
    rw [ih, List.sum_cons]`;

const squareTheory = dihedralPrelude.slice(groupPrelude.length) + `

abbrev Paint := Bool × Bool × Bool × Bool
def tint (c : Paint) (i : Fin 4) : Bool :=
  match i with | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | _ => c.2.2.2
def fill (f : Fin 4 → Bool) : Paint := (f 0,f 1,f 2,f 3)
theorem tint_fill (f : Fin 4 → Bool) (i : Fin 4) : tint (fill f) i = f i := by
  match i with | 0 | 1 | 2 | 3 => rfl
theorem paintExt {p q : Paint} (h : ∀ i, tint p i = tint q i) : p = q := by
  change fill (tint p) = fill (tint q)
  exact congrArg fill (funext h)
theorem squareActMul (a b : Dih 4) (i : Fin 4) : dAct (a*b) i = dAct a (dAct b i) := by
  change (a.1 + dSign a.2 b.1) + dSign (xor a.2 b.2) i = a.1 + dSign a.2 (b.1 + dSign b.2 i)
  rw [dSignAdd,dSignCompose,dAddAssoc]
def movePaint (g : Dih 4) (c : Paint) := fill (fun i => tint c (dAct (g⁻¹) i))
theorem movedTint (g : Dih 4) (c : Paint) (i : Fin 4) :
    tint (movePaint g c) i = tint c (dAct (g⁻¹) i) := tint_fill _ _
def paintAction : Action (Dih 4) Paint where
  act := movePaint
  one_act c := by
    apply paintExt
    intro i
    rw [movedTint]
    change tint c (0+i) = tint c i
    rw [Fin.zero_add]
  mul_act g h c := by
    apply paintExt
    intro i
    rw [movedTint,movedTint,movedTint,reverseProduct (Dih 4),squareActMul]
def bools := [false,true]
def paintings : List Paint := bools.flatMap (fun a => bools.flatMap (fun b =>
  bools.flatMap (fun c => bools.map (fun d => (a,b,c,d)))))
def spins : List (Dih 4) := (List.finRange 4).map dRot
def flips : List (Dih 4) := (List.finRange 4).map (fun i => (i,true))
def symmetries := spins ++ flips
def fixedPaint (g : Dih 4) := total (fixedCell paintAction g) paintings`;

const certifiedSquare = `def rowOf (p : Paint) : List Paint := paintings.filter (fun x => (symmetries.map (fun g => movePaint g p)).contains x)
def representatives : List Paint :=
  [(false,false,false,false), (true,false,false,false), (true,true,false,false),
   (true,false,true,false), (true,true,true,false), (true,true,true,true)]
instance (P : Paint → Prop) [DecidablePred P] : Decidable (∀ p, P p) :=
  decidable_of_iff (∀ a b c d : Bool, P (a,b,c,d)) (by
    constructor
    · intro h p; exact h p.1 p.2.1 p.2.2.1 p.2.2.2
    · intro h a b c d; exact h (a,b,c,d))
instance (P : Dih 4 → Prop) [DecidablePred P] : Decidable (∀ g, P g) :=
  decidable_of_iff _ Prod.forall.symm
theorem allPaintings : ∀ p : Paint, p ∈ paintings := by decide
theorem allSymmetries : ∀ g : Dih 4, g ∈ symmetries := by decide
theorem rowOrbit (r x : Paint) : x ∈ rowOf r ↔ InOrbit paintAction r x := by
  change x ∈ paintings.filter _ ↔ _
  rw [List.mem_filter]
  simp only [List.contains_iff_mem, List.mem_map, allPaintings, true_and]
  constructor
  · rintro ⟨g,_,eq⟩
    exact ⟨g,eq⟩
  · rintro ⟨g,eq⟩
    exact ⟨g,allSymmetries g,eq⟩
theorem checkedSizes : ∀ r∈representatives, ∀ x∈rowOf r,
    (rowOf r).length * total (fun g => fixedCell paintAction g x) symmetries = symmetries.length := by decide
def actualSquareTable : OrbitTable paintAction where
  moves := symmetries
  moves_nodup := by decide
  all_moves := allSymmetries
  points := paintings
  points_nodup := by decide
  all_points := allPaintings
  reps := representatives
  rows := rowOf
  self_mem := by decide
  orbit_mem r x _ := rowOrbit r x
  partition := by decide
  orbit_size r x hr hx := checkedSizes r hr x hx`;

const cayley = {
  id:'algebra-cayley', title:['群在自身上的左正则作用','The left regular action'],
  description:['把左乘看作置换，用它把任意群嵌入一个对称群。','Regard left multiplications as permutations to embed a group in a symmetric group.'],
};
const group = '{G : Type} [Group G]';
const regularStart = algebraWorld({
  ...cayley,prelude:groupPrelude+'\n\n'+permutationTheory,
  lessons:[{
    name:'leftMoveRoundTrips',title:['怎样撤销左乘？','Undo left translation'],
    intro:['左乘 g 把 x 送到 g*x。为这个自映射找出逆映射；先分别检查两种顺序的往返等式。','Left multiplication sends x to g*x. To construct its inverse, check the two round-trip equations with g⁻¹.'],
    hint:['两种往返都先向左移动括号，让 g 与 g⁻¹ 相邻。','Reassociate each product to the left, putting g next to its inverse.'],
    takeaway:['左乘 g⁻¹ 正好撤销左乘 g。','Left multiplication by g⁻¹ undoes left multiplication by g.'],
    binders:group+' (g x : G)',goal:'g⁻¹ * (g*x) = x ∧ g * (g⁻¹*x) = x',
    steps:['constructor','rw [← mul_assoc, inv_mul, one_mul]','rw [← mul_assoc, mul_inv, one_mul]'],
    options:{rw:['mul_assoc','mul_one']},invalid:['constructor\nexact mul_one x'],
  }],
});
const regularRest = algebraWorld({
  ...cayley,prelude:groupPrelude+'\n\n'+permutationTheory,uses:[regularStart[0].provedTheorem],
  afterUses:`def translatePerm {G : Type} [Group G] (g : G) : MotionMap G :=
  ⟨fun x => g*x, fun x => g⁻¹*x, fun x => (leftMoveRoundTrips g x).1,
    fun x => (leftMoveRoundTrips g x).2⟩`,
  lessons:[
    {
      number:2,name:'leftPermProduct',title:['群乘法对应置换复合','Products become permutation composition'],
      intro:['先左乘 h 再左乘 g。证明这一置换与左乘 g*h 一致。','Translate by h, then by g. Compare their composite permutation with translation by g*h.'],
      hint:['置换相等可以逐点证明。写出两个动作在 x 处的结果，就能看见群的结合律。','Prove equality of permutations pointwise. Evaluating both moves at x exposes associativity.'],
      takeaway:['左乘映射保持群乘法。','The left-translation map preserves multiplication.'],
      binders:group+' (g h : G)',goal:'translatePerm (g*h) = permCompose (translatePerm g) (translatePerm h)',
      steps:['apply motionExt','intro x','change (g*h)*x = g*(h*x)','exact mul_assoc g h x'],
      options:{exact:['mul_assoc x h g']},invalid:['rfl'],
    },
    {
      number:3,name:'leftPermFaithful',title:['哪个输入恢复原来的群元素？','Which input recovers the translating element?'],
      intro:['若 g 与 h 给出的置换一致，在一个特别方便的输入上求值以证明 g=h。','If g and h induce equal permutations, evaluate at one useful input to recover g=h.'],
      hint:['左乘 g 将单位元送到哪里？','Where does left multiplication by g send the identity?'],
      takeaway:['群元素可以从它在自身上的置换中唯一读出。','Each element is recovered uniquely from its permutation of the group.'],
      binders:group,goal:'Function.Injective (translatePerm (G:=G))',
      steps:['intro g h same','have e := congrArg (fun p : MotionMap G => p.run 1) same',
        'change g*1 = h*1 at e','rw [mul_one, mul_one] at e','exact e'],
      options:{have:['e := congrArg (fun p : MotionMap G => p.run g) same']},invalid:['intro g h same\nexact same'],
    },
    {
      number:4,title:['组装 Cayley 嵌入','Construct the Cayley embedding'],
      intro:['为任意群交出一个进入其底集置换群的单射同态。左乘是候选；验证刚刚得到的两个条件。','Give an injective homomorphism into the permutations of the underlying set of any group. Choose left translations and verify the two required properties.'],
      hint:['证据依次是左乘的忠实性以及与复合相容。','Use faithfulness and then compatibility with composition.'],
      takeaway:['每个群都同构于一个置换群的子群，其对应就是左正则作用。','Every group is isomorphic to a subgroup of a permutation group through its left regular action.'],
      binders:group,goal:'∃ L : G → MotionMap G, Function.Injective L ∧ ∀ g h, L (g*h) = permCompose (L g) (L h)',
      steps:['use translatePerm', 'constructor', 'exact leftPermFaithful', 'exact leftPermProduct'],
      options:{use: ['(fun _ => permStay G)']},invalid:['use (fun _ => permStay G)\nintro a b h\nexact h'],
    },
  ],
});
export const cayleyLevels = [...regularStart,...regularRest];

const chapter = {
  id:'algebra-burnside',title:['不动点与 Burnside 引理','Fixed points and Burnside’s lemma'],
  description:['横读与竖读同一张不动点表，然后数正方形顶点的二色染色轨道。','Count the same incidence table by rows and columns, then count square colorings up to symmetry.'],
};
const action = '{G X : Type} [Group G] [DecidableEq X] (A : Action G X) (T : OrbitTable A)';
const counted = algebraWorld({
  ...chapter, prelude:actionPrelude+'\n\n'+tableTheory,
  lessons:[
    {
      name:'sumPlus',title:['合并两张计数单','Combine two tallies'],
      intro:['total w xs 沿名单累加权重 w。若每一项同时给两列贡献 u 和 v，把它们相加再累计等于先分别累计。请按名单归纳。','The function total adds a weight along a list. Each entry contributes to two tallies u and v. Use list induction to show that adding the columns agrees with tallying their sum.'],
      hint:['空表两边都为零。给表头 x 记账后，归纳假设可展开表尾的总数。','Both totals vanish on the empty list. Account for the head x and substitute the induction hypothesis for the tail.'],
      takeaway:['可以在总和内逐列拆分贡献。','Tallying distributes over pointwise addition.'],
      binders:'{T : Type} (u v : T → Nat)',goal:'∀ xs : List T, total (fun x => u x+v x) xs = total u xs + total v xs',
      steps:['apply List.rec', 'rfl', 'intro x xs ih',
        'change (u x+v x)+total _ xs = (u x+total u xs)+(v x+total v xs)', 'rw [ih]',
        'exact Nat.add_add_add_comm _ _ _ _'],
      options:{exact:['ih']},invalid:['intro xs\nrfl'],
    },
    {
      name:'flipSum',title:['交换两种求和顺序','Reverse the order of summation'],
      intro:['表格 cell g x 在群元素一维和点一维都有索引。先沿各行求和再合计，与先沿各列求和再合计，有什么关系？','A table cell g x is indexed by both a move and a point. Compare summing its rows first with summing its columns first.'],
      hint:['按行数归纳。加入一行时用 sumPlus 拆出它在每列内的新贡献。','Induct on the list of rows. Adding one row adds its contribution in every column; separate it using sumPlus.'],
      takeaway:['每个格子在两种读法中恰好出现一次。将格子设成不动点的 0 或 1 就得到了双计数。','Each cell occurs once in either traversal. Zero-one cells for fixed points turn this identity into a double count.'],
      binders:'{G X : Type} (cell : G → X → Nat) (points : List X)',goal:'∀ moves : List G, total (fun g => total (cell g) points) moves = total (fun x => total (fun g => cell g x) moves) points',
      steps:['apply List.rec','exact (totalZero points).symm','intro g gs ih',
        'change total (cell g) points + total _ gs = total (fun x => cell g x + total (fun h => cell h x) gs) points','rw [sumPlus, ih]'],
      options:{exact:['totalZero points','ih']},invalid:['intro moves\nrfl'],
    },
    {
      name:'orbitContribution',title:['一个轨道贡献多少个不动对？','How many fixed incidences does one orbit contribute?'],
      intro:['OrbitTable 给出群与点的无重复完整名单、每个轨道的一行，以及轨道–稳定子等式。对同一行内的每个点，该行长度乘稳定子大小都等于群阶。证明一个轨道中稳定子大小的总和等于群阶。','OrbitTable supplies exhaustive duplicate-free enumerations, one row per orbit, and the orbit–stabilizer size identity at each point. Show that the stabilizer sizes along one orbit add up to the group order.'],
      hint:['代表 r 属于自己的行，所以行长为正。用消去律比较任意点与 r 的稳定子大小，再用 equalWeights 求和。','The row contains its representative r, hence has positive length. Cancel that length to compare each stabilizer size with the representative’s, and apply equalWeights.'],
      takeaway:['每个轨道贡献同一个数，也就是整个群的阶。','Each orbit contributes exactly the order of the group.'],
      binders:action+' (r : X) (hr : r∈T.reps)',goal:'total (fun x => total (fun g => fixedCell A g x) T.moves) (T.rows r) = T.moves.length',
      steps:['have self := T.self_mem r hr','have row := T.orbit_size r r hr self','rw [← row]','apply equalWeights','intro x hx',
        'apply Nat.eq_of_mul_eq_mul_left (List.length_pos_of_mem self)','exact (T.orbit_size r x hr hx).trans row.symm'],
      options:{exact:['row','self']},invalid:['exact T.orbit_size r r hr (T.self_mem r hr)'],
    },
    {
      name:'burnsideCount',title:['不动点的总数与轨道数','Relate the fixed-point sum to the number of orbits'],
      intro:['fixedCell 在 g 固定 x 时计 1。把各个动作的不动点数相加，转置这张表，再按轨道合并各列。','The cell fixedCell contributes one when g fixes x. Sum fixed points over group elements, transpose the table, then gather its columns by orbit.'],
      hint:['partition 说明轨道行拼起来恰是全体点的重排。每一行的权重可用上一关化为群阶。','The partition certificate identifies the concatenated orbit rows with the point list up to permutation. The preceding level gives the weight of every row.'],
      takeaway:['Burnside 引理给出轨道数等于各动作不动点数的平均值。这里证明的是无除法的乘积形式。','Burnside’s lemma says that the orbit count is the average of the fixed-point counts. The product form proved here avoids division.'],
      binders:action,goal:'total (fun g => total (fixedCell A g) T.points) T.moves = T.reps.length * T.moves.length',
      steps:['rw [flipSum]','rw [← totalPerm _ T.partition]','rw [totalRows]','apply equalWeights','exact orbitContribution A T'],
      options:{rw:['totalAppend'],exact:['T.partition']},invalid:['exact T.partition.length_eq'],
    },
  ],
});

const painted = algebraWorld({
  ...chapter, prelude:actionPrelude+'\n\n'+tableTheory, uses:[...groupResults,...counted.map(l=>l.provedTheorem)], afterUses:squareTheory,
  lessons:[
    {
      number:5,title:['四分之一转固定了什么？','What survives a quarter-turn?'],
      intro:['paintAction 用 D₄ 作用在四个顶点的黑白染色上。若一次四分之一转后不变，比较第 1、2、3 个顶点的颜色，证明四个顶点只能同色。','The D₄ action permutes the four entries of a two-coloring. If a quarter-turn fixes the coloring, compare the readings at vertices 1, 2 and 3 to force all four colors to agree.'],
      hint:['在顶点 i 读旋转后的颜色，得到原先在 i−1 的颜色。对不变等式使用 congrArg。','Reading the moved coloring at i recovers the original color at i−1. Apply congrArg to the fixed-coloring equation.'],
      takeaway:['四分之一转把四个顶点串成一个循环，只有黑、白两种固定染色。','A quarter-turn puts the vertices into one cycle, leaving just the two monochrome colorings fixed.'],
      binders:'(c : Paint) (fixed : movePaint (dGen 4) c = c)',
      goal:'tint c 0 = tint c 1 ∧ tint c 1 = tint c 2 ∧ tint c 2 = tint c 3',
      steps:['constructor', 'exact congrArg (fun p => tint p 1) fixed', 'constructor',
        'exact congrArg (fun p => tint p 2) fixed', 'exact congrArg (fun p => tint p 3) fixed'],
      options:{exact:['congrArg (fun p => tint p 0) fixed']},invalid:['exact ⟨rfl, rfl, rfl⟩'],
    },
    {
      number:6,name:'rotationColorCounts',title:['四次旋转的不动点表','Fill the four rotation counts'],
      intro:['依次取恒等、四分之一转、半转、四分之三转。每个顶点循环只能用一种颜色。为四分之一转和半转选择固定染色数，再核对它们总共贡献 24。','Consider the identity, quarter-turn, half-turn and three-quarter-turn in order. A fixed coloring uses one color per vertex cycle. Choose the two unknown fixed counts and verify the subtotal of 24.'],
      hint:['半转把四个顶点分成两对。两对可独立选颜色；空动作则允许四次独立选择。','A half-turn pairs opposite vertices into two cycles. Each cycle has an independent choice; the identity allows four independent choices.'],
      takeaway:['四个旋转依次固定 16、2、4、2 个染色。','The four rotations fix 16, 2, 4 and 2 colorings respectively.'],
      binders:'',goal:'∃ q h : Nat, spins.map fixedPaint = [16,q,h,q] ∧ 16+q+h+q=24',
      steps:['use 2', 'use 4', 'constructor', 'rfl', 'rfl'],options:{use: ['4', '1']},
      invalid:['use 1\nuse 6\nconstructor\nrfl'],
    },
    {
      number:7,name:'reflectionColorCounts',title:['区分两种反射轴','Distinguish the two kinds of reflection axis'],
      intro:['flips 依次给出过顶点、过边中点、过顶点、过边中点的反射轴。为两类轴分别填写固定染色数，并核对总贡献。','The reflection axes alternate between opposite vertices and opposite edge midpoints. Choose the number of fixed colorings for each kind and check the total.'],
      hint:['过顶点的反射有两个不动顶点和一对交换顶点，共三个独立选色；过边中点的反射只有两对。','A vertex-axis reflection has two singleton cycles and one exchanged pair, hence three choices of cycle color. An edge-axis reflection has just two pairs.'],
      takeaway:['四次反射依次固定 8、4、8、4 个染色。两类反射不能混为一个计数。','The four reflections fix 8, 4, 8 and 4 paintings. The two axis types contribute different counts.'],
      binders:'',goal:'∃ v e : Nat, flips.map fixedPaint = [v,e,v,e] ∧ v+e+v+e=24',
      steps:['use 8', 'use 4', 'constructor', 'rfl', 'rfl'],options:{use: ['6', '4']},
      invalid:['use 6\nuse 6\nconstructor\nrfl'],
    },
    {
      number:8,name:'colorIncidences',title:['合计八个动作','Total all eight symmetries'],
      intro:['把旋转与反射的两张不动点表拼起来，并用两份小计求得所有固定的“动作、染色”对的总数。','Combine the rotation and reflection tables. Use both subtotals to count all fixed (symmetry, coloring) pairs.'],
      hint:['symmetries 由 spins ++ flips 定义。用 totalAppend 拆开，再用 totalAsSum 将计数写成上两关给出的列表和。','The list symmetries is spins ++ flips. Split it with totalAppend, then use totalAsSum to apply the two list certificates.'],
      takeaway:['16 个染色与 8 个动作之间共有 48 个固定关联。','There are 48 fixed incidences among the 16 colorings and 8 moves.'],
      binders:'',goal:'total fixedPaint symmetries = 48',
      steps:['obtain ⟨q, h, hr, sr⟩ := rotationColorCounts', 'obtain ⟨v, e, hf, sf⟩ := reflectionColorCounts',
        'change total fixedPaint (spins++flips) = 48',
        'rw [totalAppend]', 'rw [totalAsSum fixedPaint spins, hr]',
        'rw [totalAsSum fixedPaint flips, hf]',
        'rw [sumFourTerms, sr]', 'rw [sumFourTerms, sf]'],
      options:{exact:['sr','sf']},invalid:['exact rotationColorCounts'],
    },
    {
      number:9,name:'countAnySquareTable',title:['由 48 个关联读出轨道数','Read the orbit count from 48 incidences'],
      intro:['对这个染色作用的一份任意正确轨道表，已知它列出的点和动作分别就是 16 个染色和 8 个对称。应用 Burnside 引理求出代表数。','Take any valid orbit table for this coloring action with the stated lists of 16 paintings and 8 symmetries. Use Burnside’s lemma to determine the number of representatives.'],
      hint:['用点与动作名单的等式改写引理，得到“总关联数＝代表数 × 8”。再代入上一关的值。','Substitute the point and move lists into the lemma to obtain incidences = representatives × 8. Insert the preceding total.'],
      takeaway:['按正方形的全部旋转与反射视为相同，黑白顶点染色共有六个轨道。','Square vertex two-colorings have six orbits up to all rotations and reflections.'],
      binders:'(T : OrbitTable paintAction) (points : T.points = paintings) (moves : T.moves = symmetries)',goal:'T.reps.length = 6',
      steps:['have eq := burnsideCount paintAction T', 'rw [points, moves] at eq',
        'change total fixedPaint symmetries = T.reps.length * 8 at eq', 'rw [colorIncidences] at eq',
        'apply Nat.eq_of_mul_eq_mul_right eightPositive', 'exact eq.symm'],
      options:{exact:['eq','moves']},invalid:['exact rfl'],
    },
    {
      number:10,title:['给出真实的六轨道划分','Exhibit the six-orbit partition'],
      intro:['actualSquareTable 为六种代表实际枚举轨道，Lean 核验了它们无重叠地覆盖全部 16 个染色、列出的八个动作不重不漏，并检查了轨道–稳定子等式。交出这张表，再用刚得到的平均值证明它具有六个代表。','The certificate actualSquareTable enumerates orbits of six candidate paintings. Lean checks disjoint exhaustive coverage of the 16 colorings, completeness of the 8 distinct moves and the orbit–stabilizer products. Supply this table and use your average to certify the representative count.'],
      hint:['选定 actualSquareTable 后，名单按定义一致。剩余的轨道数用 countAnySquareTable。','After selecting actualSquareTable, the two lists agree by definition. Apply countAnySquareTable to the remaining orbit count.'],
      takeaway:['不同的代表为全白、单黑、相邻双黑、相对双黑、三黑、全黑。枚举分类与双计数给出同一答案。','The types are no black vertices, one, adjacent pair, opposite pair, three, and all four. Direct classification and double counting agree.'],
      prelude:certifiedSquare, binders:'',goal:'∃ T : OrbitTable paintAction, T.points = paintings ∧ T.moves = symmetries ∧ T.reps.length = 6',
      steps:['use actualSquareTable', 'constructor', 'rfl', 'constructor', 'rfl',
        'exact countAnySquareTable actualSquareTable rfl rfl'],
      options:{exact:['colorIncidences']},invalid:['exact colorIncidences'],
    },
  ],
});
export const burnsideLevels = [...counted,...painted];
