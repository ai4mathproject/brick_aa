import {algebraWorld} from './lesson.js';
import {groupPrelude} from './theory.js';

const chapter={id:'algebra-free-abelian',title:['自由阿贝尔群与分类','Free abelian groups and classification'],
  description:['从整数坐标理解生成、基和秩，应用有限生成阿贝尔群基本定理。','Use integer coordinates to study generation, bases and rank, then apply the structure theorem.']};
const plane=`abbrev Grid := Int × Int
def gridSum (x y : Grid) : Grid := (x.1+y.1, x.2+y.2)
def combine (u v : Grid) (m n : Int) : Grid := (m*u.1+n*v.1, m*u.2+n*v.2)
def east : Grid := (1,0)
def north : Grid := (0,1)
def diagonal : Grid := (1,1)
def twoNorth : Grid := (0,2)
theorem usualCoords (m n : Int) : combine east north m n = (m,n) := by
  apply Prod.ext <;> simp [combine,east,north]
theorem skewCoords (m n : Int) : combine east diagonal m n = (m+n,n) := by
  apply Prod.ext <;> simp [combine,east,diagonal]
theorem evenHeight (m n : Int) : (combine east twoNorth m n).2 = n*2 := by
  simp [combine,east,twoNorth]
theorem oddOne (n : Int) : n*2 ≠ 1 := by omega
theorem undoOffset (x y : Int) : (x-y)+y=x := by omega`;
const compare=algebraWorld({...chapter,prelude:groupPrelude,lessons:[{
  number:12,title:['同一个换位子在阿贝尔群里怎样化简？','The same commutator in an abelian group'],
  intro:['自由群里 a b a⁻¹ b⁻¹ 保留四个字母。现在允许 a 和 b 交换：选择一次换序，使互逆因子能够相邻。','The free word a b a⁻¹ b⁻¹ has four surviving letters. Now assume a and b commute. Choose a swap that brings inverses together.'],
  hint:['在最左边交换 a 和 b，再改括号。','Swap the first two factors and then reassociate.'],
  takeaway:['加上交换关系以后，原来自由群里的非平凡换位子变成了单位元。','After imposing commutativity, the formerly nonidentity commutator becomes the identity.'],
  binders:'{G : Type} [Group G] (a b : G) (comm : a*b=b*a)',goal:'((a*b)*a⁻¹)*b⁻¹=1',
  steps:['rw [comm]','rw [mul_assoc b a]','rw [mul_inv a, mul_one]','exact mul_inv b'],
  options:{rw:['← comm','inv_mul']},invalid:['rfl'],
}]});
const grid=algebraWorld({...chapter,prelude:plane,lessons:[
  {
    title:['不同路线可以有相同的整数坐标','Different paths can have the same displacement'],
    intro:['在整数方格上，先走 u 再走 v 按坐标相加。证明交换两段路程仍会抵达同一点。','On the integer grid, add displacements coordinatewise. Show that exchanging the two parts of a path preserves its endpoint.'],
    hint:['用 Prod.ext 按坐标比较，每个坐标都使用整数加法交换律。','Use Prod.ext to compare each coordinate, then use commutativity of integer addition.'],
    takeaway:['横纵方向可以交换。自由群中不能随意调换的字母，在自由阿贝尔群中可以按方向归并。','The two directions commute. In a free abelian group, you can collect terms by generator.'],
    binders:'(u v : Grid)',goal:'gridSum u v = gridSum v u',steps:['apply Prod.ext','exact Int.add_comm u.1 v.1','exact Int.add_comm u.2 v.2'],
    invalid:['rfl'],
  },
  {
    title:['能走遍方格吗？','Can these moves generate the grid?'],
    intro:['沿 east 和 north 分别走整数次，负数表示反向移动。给定任意点 (x,y)，选择两个系数到达它。','An integer coefficient permits a move backwards. For any point (x,y), choose coefficients of east and north that reach it.'],
    hint:['先看横坐标，再看纵坐标。','Read the horizontal coordinate first and the vertical coordinate second.'],
    takeaway:['任意格点都是这两个方向的整数线性组合，所以它们生成整个群。','Every grid point is an integer linear combination of the two moves, so they generate the group.'],
    binders:'(x y : Int)',goal:'∃ m n : Int, combine east north m n = (x,y)',steps:['use x','use y','exact usualCoords x y'],invalid:['use y\nuse x\nrfl'],
  },
  {
    title:['生成以后还缺什么？','What else does a basis require?'],
    intro:['两种走法到达同一点。证明 east 的两个系数相等，north 的两个系数也相等。','Two combinations reach the same point. Prove that the two coefficients of east agree, and so do those of north.'],
    hint:['先写出通常坐标，再分别对等号两侧取第一、第二坐标。','Write both sides in ordinary coordinates, then take each projection of the equation.'],
    takeaway:['每个元素的表示既存在又唯一，这两个方向就是一组基。','Existence and uniqueness of every representation make these directions a basis.'],
    binders:'(m n p q : Int) (h : combine east north m n = combine east north p q)',goal:'m=p ∧ n=q',
    steps:['rw [usualCoords, usualCoords] at h','constructor','exact congrArg Prod.fst h','exact congrArg Prod.snd h'],invalid:['exact h'],
  },
  {
    title:['换一组斜基','Choose coordinates in a skew basis'],
    intro:['把 north 换成 diagonal=(1,1)。给任意格点找出 east 和 diagonal 的系数，并说明另一组系数也只能取这两个值。','Replace north by diagonal=(1,1). Find coefficients of east and diagonal for every point and show that any other coefficients must agree.'],
    hint:['纵坐标先决定斜走多少步，再补足横坐标。用 skewCoords 读出任意另一路线的两个坐标。','The height fixes the diagonal steps. Fill in the remaining horizontal distance and compare both coordinates of another route.'],
    takeaway:['同一个自由阿贝尔群可以有不同的基，系数取决于所选的基。','A free abelian group can have different bases. Its coordinates depend on the chosen basis.'],
    prelude:`theorem recoverFirst {m n x y : Int} (h : (m+n,n) = (x,y)) : m=x-y := by
  have e := congrArg Prod.fst h
  have f := congrArg Prod.snd h
  change m+n=x at e
  change n=y at f
  omega`,
    binders:'(x y : Int)',goal:'∃ m n : Int, combine east diagonal m n = (x,y) ∧ ∀ p q, combine east diagonal p q = (x,y) → p=m ∧ q=n',
    steps:['use x-y','use y','constructor','rw [skewCoords, undoOffset]','intro p q eq','rw [skewCoords] at eq','constructor','exact recoverFirst eq','exact congrArg Prod.snd eq'],invalid:['use x\nuse y\nconstructor\nrfl'],
  },
  {
    title:['两个方向也可能漏掉格点','Two directions can miss points'],
    intro:['保留 east，把另一个方向改成 (0,2)。用一个格点推翻它们能生成整个方格的说法。','Keep east and replace the other direction by (0,2). Choose a point outside the subgroup they generate.'],
    hint:['纵坐标总是偶数。选一个高度为 1 的点。','The height is always even. Choose a point at height one.'],
    takeaway:['有两个生成候选并不能保证它们生成整个秩二群。','Two proposed basis vectors need not span a rank-two group.'],
    binders:'',goal:'∃ point : Grid, ∀ m n : Int, combine east twoNorth m n ≠ point',
    steps:['use (0,1)','intro m n eq','have h := congrArg Prod.snd eq','rw [evenHeight] at h','exact oddOne n h'],invalid:['use (0,0)\nintro m n eq\nexact oddOne n eq'],
  },
]});

const basisTheory=`theorem twoAboveOne : 1 < (2 : Nat) := by decide

class AdditiveAbelian (A : Type) extends Add A, Neg A, Zero A where
  assoc (x y z : A) : (x+y)+z=x+(y+z)
  comm (x y : A) : x+y=y+x
  left_zero (x : A) : 0+x=x
  right_neg (x : A) : x+(-x)=0

abbrev Coord (r : Nat) := Fin r → Int
def vzero (r : Nat) : Coord r := fun _ => 0
def vadd {r : Nat} (v w : Coord r) : Coord r := fun i => v i+w i
def vneg {r : Nat} (v : Coord r) : Coord r := fun i => -(v i)
def vscale {r : Nat} (k : Int) (v : Coord r) : Coord r := fun i => k*v i

structure IntegralBasis (A : Type) [AdditiveAbelian A] (r : Nat) where
  expand : Coord r → A
  add_rule (v w) : expand (vadd v w) = expand v + expand w
  neg_rule (v) : expand (vneg v) = -(expand v)
  spans (a) : ∃ v, expand v = a
  independent (v) : expand v = 0 → v = vzero r

theorem vectorDifference {r : Nat} {v w : Coord r} (h : vadd v (vneg w) = vzero r) : v = w := by
  funext i
  have eq := congrFun h i
  change v i + -(w i) = 0 at eq
  omega

noncomputable def coordinates {A : Type} [AdditiveAbelian A] {r : Nat} (B : IntegralBasis A r) (a : A) :=
  Classical.choose (B.spans a)

theorem expandCoordinates {A : Type} [AdditiveAbelian A] {r : Nat} (B : IntegralBasis A r) (a : A) :
    B.expand (coordinates B a) = a := Classical.choose_spec (B.spans a)`;
const B='{A : Type} [AdditiveAbelian A] {r : Nat} (B : IntegralBasis A r)';
const theory=algebraWorld({...chapter,prelude:basisTheory,lessons:[
  {
    number:6,name:'expansionInj',title:['独立性如何保证唯一系数？','How does independence force unique coefficients?'],
    intro:['对一组有 r 个基元素的基，B.expand v 表示按整数系数 v 求和。已知两组系数展开相等，考察两组系数的差。独立性表示只有零系数向量能展开为零。','For a basis of r elements, B.expand sums a vector of integer coefficients. Compare the difference of two vectors with equal expansions. Independence says only the zero vector expands to zero.'],
    hint:['先用 vectorDifference 转到系数差，再用 B.independent 转到群中。','Use vectorDifference to compare the coefficient difference, then B.independent to move to the group.'],
    takeaway:['基的展开映射是单射。','Expansion in a basis is injective.'],
    binders:B,goal:'Function.Injective B.expand',steps:['intro v w h','apply vectorDifference','apply B.independent','rw [B.add_rule, B.neg_rule]','rw [h]','exact AdditiveAbelian.right_neg _'],invalid:['intro v w h\nexact h'],
  },
  {
    number:7,title:['有限秩自由阿贝尔群的坐标同构','Classify a finite-rank free abelian group'],
    intro:['按 Fraleigh 定理 38.5，有 r 个基元素的自由阿贝尔群同构于 ℤʳ。请给出从 ℤʳ 到群的映射，证明它是双射并保持加法。','Fraleigh’s Theorem 38.5 identifies a free abelian group on r basis elements with ℤʳ. Give the map from ℤʳ to the group, prove it is bijective, and check addition.'],
    hint:['用刚学过的基展开。上一关给出单射性，生成性正是所需的满射性。','Use basis expansion. The last level supplies injectivity, and spanning supplies surjectivity.'],
    takeaway:['每个有限秩自由阿贝尔群都由一个整数格模型描述。基的元素个数叫秩。','Every finite-rank free abelian group has an integer-coordinate model. The number of basis elements is its rank.'],
    binders:B,goal:'∃ F : Coord r → A, Function.Injective F ∧ Function.Surjective F ∧ ∀ v w, F (vadd v w) = F v + F w',
    steps:['use B.expand','constructor','exact expansionInj B','constructor','exact B.spans','exact B.add_rule'],invalid:['use fun _ => 0\nconstructor\nexact expansionInj B'],
  },
  {
    number:8,title:['比较两组基的秩', 'Read the rank from parity classes'],
    intro:['在 ℤʳ 中按各坐标奇偶分组，恰有 2ʳ 个类。同构保持模两倍子群的类数。把这条计数事实给出的等式用于两组基，确定它们的大小。','Coordinate parity partitions ℤʳ into 2ʳ classes. An isomorphism preserves the number of classes modulo doubles. Use the resulting count for two bases to identify their ranks.'],
    hint:['底数 2 大于 1，同底幂相等可以比较指数。','For a base greater than one, equality of powers determines the exponent.'],
    takeaway:['秩与基的选择无关。相同有限秩给出同构的自由阿贝尔群，不同有限秩给出不同的同构类型。','Rank is independent of the basis. Equal finite ranks give isomorphic free abelian groups; unequal ranks give distinct isomorphism types.'],
    binders:'(r s : Nat) (sameParityCount : 2^r = 2^s)',goal:'r=s',steps:['apply (Nat.pow_right_inj twoAboveOne).mp','exact sameParityCount'],invalid:['rfl'],
  },
  {
    number:9,name:'gridTorsionFree',title:['整数格里有非零挠元吗？','Can a nonzero vector have finite order?'],
    intro:['设 k 为正整数。若 k 倍向量等于零，在任意坐标上得到什么乘积等于零？','Let k be positive and suppose the k-fold multiple of a vector is zero. Inspect an arbitrary coordinate.'],
    hint:['对等式两侧在 i 处求值，用整数零乘积定理排除 k=0。','Evaluate at i. The zero-product law and positivity rule out k=0.'],
    takeaway:['自由阿贝尔群没有非零的有限阶元素。','A free abelian group has no nonzero element of finite order.'],
    binders:'{r : Nat} (v : Coord r) (k : Int) (pos : 0<k) (h : vscale k v = vzero r)',goal:'v = vzero r',
    steps:['funext i','have eq := congrFun h i','change k * v i = 0 at eq','exact (Int.mul_eq_zero.mp eq).resolve_left (Int.ne_of_gt pos)'],invalid:['funext i\nexact pos'],
  },
]});

const finitePart=algebraWorld({...chapter,prelude:basisTheory,uses:[theory.at(-1).provedTheorem],afterUses:`abbrev Mixed := (Int × Int) × Fin 3
def zeroMix : Mixed := ((0,0),0)
def multiple (k : Nat) (x : Mixed) : Mixed :=
  (((k:Int)*x.1.1,(k:Int)*x.1.2), Fin.ofNat 3 (k*x.2.val))
def standardFactor (i : Fin 3) : Mixed := ((0,0),i)
theorem tripleClock (i : Fin 3) : Fin.ofNat 3 (3*i.val) = 0 := by
  apply Fin.eq_of_val_eq
  exact Nat.mul_mod_right 3 i.val

theorem firstCoordsZero (x : Mixed) (k : Nat) (hk : 0 < k) (h : multiple k x = zeroMix) : x.1 = (0,0) := by
  have a := congrArg (fun u : Mixed => u.1.1) h
  have b := congrArg (fun u : Mixed => u.1.2) h
  change (k:Int)*x.1.1=0 at a
  change (k:Int)*x.1.2=0 at b
  have nz : (k:Int) ≠ 0 := by omega
  exact Prod.ext ((Int.mul_eq_zero.mp a).resolve_left nz) ((Int.mul_eq_zero.mp b).resolve_left nz)

theorem triplePlane (x : Mixed) (h : x.1 = (0,0)) : (multiple 3 x).1 = (0,0) := by
  change ((3:Int)*x.1.1,(3:Int)*x.1.2)=(0,0)
  rw [h]
  rfl

theorem threeNatPos : 0 < (3 : Nat) := by decide
theorem threePositive : 0 < (3 : Int) := by decide`,lessons:[
  {
    number:10,title:['读出自由部分与有限部分','Read the free and finite factors'],
    intro:['有限生成阿贝尔群基本定理（Fraleigh 11.12）：每个这样的群都是若干个 ℤ 和若干个素数幂阶循环群的直积，因子在重新排列意义下唯一。对 ℤ² × ℤ/3ℤ，用“某个正倍数为零”检验哪些元素属于有限部分。','Structure theorem (Fraleigh 11.12): every finitely generated abelian group is a product of copies of ℤ and cyclic groups of prime-power order, with factors unique up to reordering. For ℤ² × ℤ/3ℤ, characterize the finite part by asking which elements have a positive multiple equal to zero.'],
    hint:['如果某个正倍数为零，先用整数无零因子说明前两个坐标为零。反过来，选出一个能消掉最后一个坐标的正倍数。','If a positive multiple vanishes, first use the lack of zero divisors in the integer coordinates. Conversely, choose a positive multiple that kills the clock coordinate.'],
    takeaway:['自由秩为 2，全部挠元恰好是最后一个三阶因子的元素。','The free rank is two. Exactly the elements supported on the order-three factor are torsion.'],
    binders:'(x : Mixed)',goal:'(∃ k : Nat, 0 < k ∧ multiple k x = zeroMix) ↔ x.1 = (0,0)',
    steps:['constructor','intro hx','obtain ⟨k, hk, eq⟩ := hx','exact firstCoordsZero x k hk eq','intro zero','use 3','constructor','exact threeNatPos','apply Prod.ext','exact triplePlane x zero','exact tripleClock x.2'],
    invalid:['constructor\nintro h\nrfl'],
  },
  {
    number:11,name:'mixedOrderThree',title:['有限生成也可以有挠元','Find torsion in a finitely generated group'],
    intro:['在 ℤ² × ℤ/3ℤ 中选一个非零元素，证明它加三次为零，加一次、两次都不为零。与整数格的无挠性比较，这就排除了任何自由阿贝尔群与它同构。','Choose a nonzero element of ℤ² × ℤ/3ℤ that first returns to zero after three additions. Since isomorphisms preserve this property and integer lattices are torsion-free, this rules out freeness.'],
    hint:['整数坐标取零，把非零位移放在钟面坐标中。','Keep the integer coordinates zero and choose a nonzero clock displacement.'],
    takeaway:['有限生成阿贝尔群可以有挠，有限生成自由阿贝尔群只有自由部分。结构定理的证明留给后续课程。','Finite generation permits torsion. In a free abelian group only the free part remains. The general structure theorem is used here without its proof.'],
    binders:'',goal:'∃ x : Mixed, multiple 1 x ≠ zeroMix ∧ multiple 2 x ≠ zeroMix ∧ multiple 3 x = zeroMix',
    steps:['use standardFactor 1','constructor','decide','constructor','decide','rfl'],invalid:['use zeroMix\nconstructor\ndecide'],
  },
  {
    number:13,title:['这个混合群可能是自由的吗？','Could this mixed group be free?'],
    intro:['假设有一个保零、保自然数倍的单射把整个混合群送入某个整数格。追踪上一关选出的三阶元素，导出矛盾。任何加法群同构都满足这些条件。','Suppose an injection into an integer lattice preserves zero and natural multiples. Follow the order-three element to a contradiction. An additive group isomorphism would have all these properties.'],
    hint:['先对三倍为零的等式施加 F，再用 gridTorsionFree。单射性会迫使选出的元素本身为零。','Apply F to the vanishing triple, then use gridTorsionFree. Injectivity will force the chosen element to be zero.'],
    takeaway:['ℤ² × ℤ/3ℤ 是有限生成阿贝尔群，却不同构于任何有限秩自由阿贝尔群。','The finitely generated abelian group ℤ² × ℤ/3ℤ is not isomorphic to a free abelian group of any finite rank.'],
    binders:'',goal:'¬ ∃ r : Nat, ∃ F : Mixed → Coord r, Function.Injective F ∧ F zeroMix = vzero r ∧ ∀ k x, F (multiple k x) = vscale (k:Int) (F x)',
    steps:['intro assumed','obtain ⟨r, F, inj, unit, mul⟩ := assumed','obtain ⟨x, one, two, three⟩ := mixedOrderThree','have mapped := congrArg F three','rw [mul, unit] at mapped','have zero := gridTorsionFree (F x) 3 threePositive mapped','have eq := inj (zero.trans unit.symm)','apply one','rw [eq]','rfl'],invalid:['intro h\nexact h'],
  },
]});
export const freeAbelianLevels=[...compare,...grid,...theory,...finitePart];
