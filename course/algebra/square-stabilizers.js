import { algebraWorld } from './lesson.js';
import { dihedralWordPrelude, geometryPrelude } from './dihedral-theory.js';
import { dihedralLevels } from './dihedral.js';
import { permutationTheory } from './permutations.js';

const squareLists = `abbrev Vertex4 := Fin 4
def squareVertices : List Vertex4 := [0,1,2,3]
def squareRotations : List (Dih 4) := squareVertices.map dRot
def squareGroup : List (Dih 4) := squareVertices.flatMap (fun i => [(i,false),(i,true)])
def destinations (moves : List (Dih 4)) := (moves.map (fun g => dAct g 0)).eraseDups
def fixZero (moves : List (Dih 4)) := moves.filter (fun g => decide (dAct g 0=0))

theorem verticesComplete : ∀ x : Vertex4, x∈squareVertices := by decide
theorem allSquareCoords (g : Dih 4) : g∈squareGroup := by
  obtain ⟨i,e⟩ := g
  have complete : ∀ j : Vertex4, ∀ b : Bool, (j,b)∈squareGroup := by decide
  exact complete i e`;

const squareArithmetic = `theorem squareAtZero (g : Dih 4) : dAct g 0=g.1 := by
  change g.1+dSign g.2 0=g.1
  rw [dSignZero, Fin.add_zero]`;

const permutationChecks = permutationTheory + '\n\n' + squareLists + `

def preservePair(f : Vertex4 → Vertex4) : Prop := ∀ x, f (x+2)=f x+2

theorem edgeWithoutOpposite : ∀ x y : Vertex4, dNeighbor x y ↔ y≠x ∧ y≠x+2 := by
  change ∀ x y : Fin 4, (y=x+1 ∨ y=x+(-1)) ↔ _
  decide

theorem diagonalMotion (g : Dih 4) : preservePair (dAct g) := by
  have checked : ∀ i : Vertex4, ∀ e : Bool, ∀ x : Vertex4,
      dAct (i,e) (x+2)=dAct (i,e) x+2 := by decide
  exact checked g.1 g.2

theorem squareMotionComposition (a b : Dih 4) (x : Vertex4) :
    dAct (a*b) x=dAct a (dAct b x) := by
  change (a.1+dSign a.2 b.1)+dSign (xor a.2 b.2) x=a.1+dSign a.2 (b.1+dSign b.2 x)
  rw [dSignAdd,dSignCompose,dAddAssoc]

theorem squareStay (x : Vertex4) : dAct (1 : Dih 4) x=x := Fin.zero_add x

def asSquarePerm (g : Dih 4) : MotionMap Vertex4 where
  run := dAct g
  back := dAct (g⁻¹)
  undo x := by rw [← squareMotionComposition, inv_mul, squareStay]
  redo x := by rw [← squareMotionComposition, mul_inv, squareStay]

theorem squarePermInj (p : MotionMap Vertex4) : Function.Injective p.run := by
  intro x y same
  have undo := congrArg p.back same
  rw [p.undo,p.undo] at undo
  exact undo

def arrangements {X : Type} [DecidableEq X] (pool : List X) : Nat → List (List X)
  | 0 => [[]]
  | k+1 => (arrangements pool k).flatMap (fun rest =>
      ((pool.filter (fun x => decide (x∉rest))).map (fun x => x::rest)))

theorem arrangementsCover {X : Type} [DecidableEq X] (pool : List X) (xs : List X)
    (fresh : xs.Nodup) (allowed : ∀ x, x∈xs → x∈pool) : xs∈arrangements pool xs.length := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    have pair := List.nodup_cons.mp fresh
    have tail := ih pair.2 (fun y hy => allowed y (List.mem_cons_of_mem x hy))
    apply List.mem_flatMap.mpr
    refine ⟨xs,tail,List.mem_map.mpr ⟨x,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨allowed x List.mem_cons_self,decide_eq_true pair.1⟩

def squareRow (p : MotionMap Vertex4) := squareVertices.map p.run
def permutationRows := arrangements squareVertices 4
def rowRun (row : List Vertex4) (x : Vertex4) : Vertex4 := row[x.val]?.getD 0
def rowBack (row : List Vertex4) (y : Vertex4) : Vertex4 := Fin.ofNat 4 (row.idxOf y)
def rowKeepsPair (row : List Vertex4) : Bool := decide (∀ x : Vertex4, rowRun row (x+2) = rowRun row x + 2)
def dihedralRows := permutationRows.filter rowKeepsPair

theorem squareRowComplete (p : MotionMap Vertex4) : squareRow p ∈ permutationRows := by
  have base : squareVertices.Nodup := by decide
  have fresh : (squareRow p).Nodup := base.map p.run (fun _ _ h e => h (squarePermInj p e))
  have mem := arrangementsCover squareVertices (squareRow p) fresh (fun x _ => verticesComplete x)
  have len : (squareRow p).length = 4 := calc
    (squareRow p).length = squareVertices.length := by
      change (squareVertices.map p.run).length = squareVertices.length
      rw [List.length_map]
    _ = 4 := rfl
  rw [len] at mem
  exact mem

theorem rowCertificates :
    permutationRows.all (fun row => decide (∀ x : Vertex4,
      rowBack row (rowRun row x)=x ∧ rowRun row (rowBack row x)=x)) = true := by decide

def fromSquareRow (row : List Vertex4) (listed : row∈permutationRows) : MotionMap Vertex4 where
  run := rowRun row
  back := rowBack row
  undo x := (of_decide_eq_true (List.all_eq_true.mp rowCertificates _ listed) x).1
  redo x := (of_decide_eq_true (List.all_eq_true.mp rowCertificates _ listed) x).2

theorem rowRead (p : MotionMap Vertex4) (x : Vertex4) : rowRun (squareRow p) x=p.run x := by
  have base : ∀ i : Vertex4, squareVertices[i.val]'(by exact i.isLt) = i := by decide
  have h : x.val < (squareVertices.map p.run).length := by rw [List.length_map]; exact x.isLt
  change ((squareVertices.map p.run)[x.val]?).getD 0 = _
  rw [List.getElem?_eq_getElem h, Option.getD_some, List.getElem_map]
  exact congrArg p.run (base x)

theorem rowRoundTrip :
    permutationRows.all (fun row => decide (squareVertices.map (rowRun row) = row)) = true := by decide

theorem rowsDistinct : permutationRows.Nodup := by decide`;

export const squareVertexLevels = algebraWorld({
  id:'algebra-square-vertices',title:['正方形顶点的两个作用','Two actions on square vertices'],
  description:['用旋转与全部对称分别作用于顶点 0，比较轨道和稳定子的大小。',
    'Compare the orbit and stabilizer of vertex zero for rotations alone and for the full square symmetry group.'],
  prelude:dihedralWordPrelude+'\n\n'+squareLists+'\n\n'+squareArithmetic,
  lessons:[
    {
      title:['只用旋转到达任意顶点','Reach any vertex by a rotation'],
      intro:['正方形的顶点依次为 0、1、2、3。给你顶点 x，从旋转清单中选一个动作把 0 送到 x。',
        'Number the vertices 0, 1, 2, 3. Given x, select a move from the rotation list taking zero to x.'],
      hint:['dRot x 恰好位移 x，verticesComplete 说明这个下标确实在枚举表中。',
        'Use displacement x. The enumeration contains that index by verticesComplete.'],
      takeaway:['只用四个旋转，顶点 0 的轨道也已经包含整个正方形的四个顶点。',
        'The orbit of zero under the rotations already contains all four vertices.'],
      binders:'(x : Vertex4)',goal:'∃ g, g∈squareRotations ∧ dAct g 0=x',
      steps:['use dRot x', 'constructor', 'exact List.mem_map_of_mem (verticesComplete x)', 'exact squareAtZero _'],
      options:{use: ['dRef 4']},invalid:['use dRef 4\nexact List.mem_map_of_mem (verticesComplete x)'],
    },
    {
      name:'squareFixers',title:['固定一个顶点还有哪些选择？','Which motions fix a vertex?'],
      intro:['在完整 D₄ 中，给定坐标 g，证明它固定顶点 0 恰好当它是恒等动作或穿过 0 的那次反射。',
        'For g in the full D₄, prove it fixes vertex zero exactly when it is the identity or the chosen reflection through zero.'],
      hint:['看 g 在 0 处的值可读出位移。位移为 0 后，只需对翻转标志分类。',
        'Evaluation at zero reads the translation. With zero displacement, split on the flip flag.'],
      takeaway:['稳定子由恒等和指定反射构成，另一种固定该顶点的旋转不会出现。',
        'The stabilizer consists of the identity and that reflection; no further rotation fixes the vertex.'],
      binders:'(g : Dih 4)',goal:'dAct g 0=0 ↔ g=1 ∨ g=dRef 4',
      steps:['obtain ⟨i,e⟩ := g','rw [squareAtZero]','constructor','intro zero','change i=0 at zero','subst i',
        'cases e','exact Or.inl rfl','exact Or.inr rfl','intro h','rcases h with h | h','exact congrArg Prod.fst h','exact congrArg Prod.fst h'],
      options:{exact:['rfl','h']},invalid:['constructor\nintro h\nexact Or.inl rfl'],
    },
    {
      title:['相同的轨道，不同的稳定子','Same orbit, different stabilizers'],
      intro:['destinations 列出不同落点，fixZero 只保留固定 0 的动作。两种作用的轨道相同，分别为旋转群和全对称群选出稳定子大小，验证两个轨道–稳定子公式。',
        'destinations removes repeated landings and fixZero keeps moves fixing zero. Choose the two stabilizer sizes and verify both orbit–stabilizer counts.'],
      hint:['旋转群中只有恒等动作固定 0；加入反射后还要多算一个。两个轨道大小都是 4。',
        'Only the identity rotation fixes zero. The full group contributes one additional reflection. Both orbits have four vertices.'],
      takeaway:['同一集合上两个传递作用给出 4×1=4 和 4×2=8。轨道大小相同并不能确定稳定子大小。',
        'The transitive actions yield 4×1=4 and 4×2=8. Equal orbit sizes can coexist with different stabilizer sizes.'],
      binders:'',goal:'∃ a b : Nat, (fixZero squareRotations).length=a ∧ (fixZero squareGroup).length=b ∧ (destinations squareRotations).length=4 ∧ (destinations squareGroup).length=4 ∧ 4*a=squareRotations.length ∧ 4*b=squareGroup.length',
      steps:['use 1', 'use 2', 'constructor', 'rfl', 'constructor', 'rfl', 'constructor', 'rfl',
        'constructor', 'rfl', 'constructor', 'rfl', 'rfl'],options:{use: ['2', '1']},invalid:['use 2\nuse 1\nconstructor\nrfl'],
    },
  ],
});

const geometryResults=dihedralLevels.map(l=>l.provedTheorem)
  .filter(f=>['dPropagate','dFrameRigid','dGeometricComplete','dTwoMarks'].includes(f?.name));

export const squareSylowLevels=algebraWorld({
  id:'algebra-square-sylow',title:['在 S₄ 中找出 D₄','Recognize D₄ inside S₄'],
  description:['从四个顶点的置换表出发，用对角线配对刻画 D₄，算出其在 S₄ 中的指数与 Sylow 阶。',
    'Start with permutations of four vertices, recognize D₄ by the opposite-vertex pairing, and compute its index and Sylow order in S₄.'],
  prelude:geometryPrelude, uses:geometryResults, afterUses:permutationChecks,
  lessons:[
    {
      title:['用顶点置换表示每个对称','Embed each symmetry as a permutation'],
      intro:['asSquarePerm g 记录 g 在四个顶点上的双向置换。证明这条映射保乘且是单射，以便把 D₄ 当作 S₄ 中的一个子群。',
        'The permutation asSquarePerm g stores a symmetry and its inverse on the vertices. Prove the assignment preserves products and is injective, identifying D₄ with a subgroup of S₄.'],
      hint:['用 motionExt 把保乘性化成逐点等式。若两个置换相等，读出它们在 0 和 1 上的值，再用 dTwoMarks。',
        'Use motionExt for pointwise equality. From equal permutations read off their values at zero and one, then use dTwoMarks.'],
      takeaway:['现在可以在同一个顶点置换群内比较所有置换与正方形全对称。',
        'The square symmetries now form a concrete subgroup of one common vertex permutation group.'],
      binders:'',goal:'(∀ g h : Dih 4, asSquarePerm (g*h)=permCompose (asSquarePerm g) (asSquarePerm h)) ∧ Function.Injective asSquarePerm',
      steps:['constructor', 'intro g h', 'apply motionExt', 'exact squareMotionComposition g h', 'intro g h same',
        'apply dTwoMarks (Nat.le_succ 3)', 'exact congrArg (fun p : MotionMap Vertex4 => p.run 0) same',
        'exact congrArg (fun p : MotionMap Vertex4 => p.run 1) same'],
      options:{exact:['same','rfl']},invalid:['constructor\nintro g h\nrfl'],
    },
    {
      name:'diagonalMeansEdges',title:['由对角线恢复邻接','Recover adjacency from the diagonals'],
      intro:['正方形顶点 x 的对点为 x+2。顶点 y 与 x 相邻，恰好意味着 y 既不是 x 也不是它的对点。若置换 p 保持对点关系，证明它保持邻接。',
        'The opposite of x is x+2. A neighbor is any vertex other than x and its opposite. Prove that a permutation preserving opposites also preserves edges.'],
      hint:['对边的两个排除条件分别使用置换的单射性。第二个条件要先用 preservePair 换回对点。',
        'Use injectivity twice to rule out the two forbidden destinations. Use preservePair in the opposite-vertex case.'],
      takeaway:['保持这组无序的对角线就足以确定正方形的边结构。',
        'Preserving the opposite-vertex pairing already preserves the edge structure.'],
      binders:'(p : MotionMap Vertex4) (axes : preservePair p.run)',goal:'dSym p.run',
      steps:['constructor', 'exact squarePermInj p', 'intro x y edge',
        'have apart := (edgeWithoutOpposite x y).mp edge', 'apply (edgeWithoutOpposite _ _).mpr', 'constructor',
        'intro same', 'exact apart.1 (squarePermInj p same)', 'intro opposite', 'rw [← axes x] at opposite',
        'exact apart.2 (squarePermInj p opposite)'],
      options:{exact:['apart.1','axes x']},invalid:['exact axes'],
    },
    {
      name:'squareStabilizesPair',title:['识别稳定这组配对的全部置换','Identify the entire matching stabilizer'],
      intro:['两条对角线把顶点配成 {0,2} 与 {1,3}。证明 p 保持这个配对，当且仅当它来自一个正方形对称。保持配对允许交换两条对角线。',
        'The diagonals pair {0,2} and {1,3}. Show that preserving this matching is equivalent to arising from a square motion. A permutation may interchange the diagonals.'],
      hint:['正向用前面二面体世界的几何完备性，从保持邻接得到坐标 g。反向验证每个坐标动作保持对点。',
        'Apply geometric completeness of D₄ to the edge-preserving permutation, then check the converse on the coordinate action.'],
      takeaway:['D₄ 在 S₄ 中的像恰好是对角线配对的稳定子。',
        'The embedded D₄ is exactly the stabilizer of the diagonal matching in S₄.'],
      binders:'(p : MotionMap Vertex4)',goal:'preservePair p.run ↔ ∃ g : Dih 4, p=asSquarePerm g',
      steps:['constructor', 'intro axes',
        'obtain ⟨g, moves⟩ := dGeometricComplete (Nat.le_succ 3) p.run (diagonalMeansEdges p axes)', 'use g',
        'apply motionExt', 'exact congrFun moves', 'intro fromSquare', 'obtain ⟨g, eq⟩ := fromSquare', 'rw [eq]',
        'exact diagonalMotion g'],
      options:{use: ['dRef 4'],exact:['axes']},invalid:['constructor\nintro axes\nexact ⟨1, rfl⟩'],
    },
    {
      title:['排列清单是否重复计数？','Check the permutation enumeration'],
      intro:['permutationRows 按顺序挑选四个互异顶点产生像表。每个置换都对应一行。从已列的一行恢复真正的可逆置换，并证明相同的行只能代表一个置换。',
        'permutationRows picks four distinct images in order. Every permutation contributes a row. Reconstruct a genuine invertible permutation from a listed row, and show that equal rows represent equal permutations.'],
      hint:['fromSquareRow 用行内位置作反查表。rowRoundTrip 核对恢复后重建的行；rowRead 给出每个顶点像的读法。',
        'fromSquareRow uses positions as the inverse lookup. rowRoundTrip checks a reconstructed row and rowRead reads the image of each vertex.'],
      takeaway:['去重的表格给 S₄ 的每个置换恰好一个编码，可以据此计算群阶。',
        'The duplicate-free table gives each permutation of S₄ exactly one code and can be used to count its elements.'],
      binders:'',goal:'(∀ row, row∈permutationRows → ∃ p : MotionMap Vertex4, squareRow p=row) ∧ Function.Injective squareRow',
      steps:['constructor', 'intro row hr', 'use fromSquareRow row hr',
        'exact of_decide_eq_true (List.all_eq_true.mp rowRoundTrip row hr)', 'intro p q eq', 'apply motionExt',
        'intro x', 'rw [← rowRead p x, ← rowRead q x, eq]'],
      options:{use: ['permStay Vertex4']},invalid:['constructor\nintro row hr\nexact ⟨permStay Vertex4, rfl⟩'],
    },
    {
      name:'squareRowTest',title:['核实筛出的就是 D₄','Verify what the matching filter selects'],
      intro:['dihedralRows 在排列清单中只保留保持对点的行。证明 p 的行被保留恰好等价于 p 来自 D₄。',
        'dihedralRows filters the full permutation list by the opposite test. Prove that the row for p is selected precisely when p comes from D₄.'],
      hint:['所有置换都由 squareRowComplete 入表。对逐点条件，用 rowRead 在表的读数与真实顶点像之间改写。',
        'Use squareRowComplete for inclusion in the full table and rowRead to convert between row lookups and actual vertex images.'],
      takeaway:['过滤器数的是已经证明过的配对稳定子，接下来可以读取它的大小。',
        'The filter counts the matching stabilizer just identified geometrically, so its size has a group-theoretic meaning.'],
      binders:'(p : MotionMap Vertex4)',goal:'squareRow p∈dihedralRows ↔ ∃ g : Dih 4, p=asSquarePerm g',
      steps:['rw [← squareStabilizesPair p]', 'constructor', 'intro inside',
        'have test := of_decide_eq_true (List.mem_filter.mp inside).2', 'intro x', 'have eq := test x',
        'rw [rowRead, rowRead] at eq', 'exact eq', 'intro pair', 'apply List.mem_filter.mpr', 'constructor',
        'exact squareRowComplete p', 'apply decide_eq_true', 'intro x', 'rw [rowRead, rowRead]', 'exact pair x'],
      options:{exact:['inside','pair']},invalid:['intro h\nexact h'],
    },
    {
      title:['找出 S₄ 的一个 Sylow 2 子群','Find a Sylow 2-subgroup of S₄'],
      intro:['dihedralRows 是 D₄ 的所有行，permutationRows 是 S₄ 的所有行。选择指数 i 和幂次 a，使子群阶为 2ᵃ 且指数为奇数；这样 2 的幂就已取到群阶的完整 2 部分。',
        'dihedralRows encodes D₄ and permutationRows encodes S₄. Choose the index i and power a so the subgroup has order 2ᵃ and odd index, accounting for the entire 2-part of the group order.'],
      hint:['四顶点置换共有 4⋅3⋅2⋅1 种。二面体世界给出四种位移和两种方向。先算两个群阶，再选证书。',
        'There are 4⋅3⋅2⋅1 vertex permutations and four displacements with two orientations. Compute the two orders before choosing the witnesses.'],
      takeaway:['D₄ 的阶为 8，在 S₄ 中的指数为 3。由于 24=2³⋅3，这个配对稳定子就是 Sylow 2 子群。',
        'D₄ has order eight and index three in S₄. The factorization 24=2³⋅3 makes this matching stabilizer a Sylow 2-subgroup.'],
      binders:'',goal:'∃ a i : Nat, dihedralRows.length=2^a ∧ permutationRows.length=dihedralRows.length*i ∧ i%2=1',
      steps:['use 3', 'use 3', 'constructor', 'rfl', 'constructor', 'rfl', 'rfl'],options:{use: ['2', '3']},invalid:['use 2\nuse 6\nconstructor\nrfl'],
    },
  ],
});
