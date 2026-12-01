import { algebraWorld } from './lesson.js';
import { geometryPrelude } from './dihedral-theory.js';

const polygon = '{n : Nat} [NeZero n]';
const nondegenerate = polygon + ' (hn : 3 ≤ n)';

// Normalize signed words by pushing an incoming generator through an already
// normalized suffix. Evaluation uses group multiplication independently.
const wordRules = `inductive DLetter where
  | forward | backward | mirror

def dAtom (n : Nat) [NeZero n] : DLetter → Dih n
  | .forward => dGen n
  | .backward => (dGen n)⁻¹
  | .mirror => dRef n

def dInsert {n : Nat} [NeZero n] : DLetter → Dih n → Dih n
  | .forward, z => (1+z.1, z.2)
  | .backward, z => (-1+z.1, z.2)
  | .mirror, z => (-z.1, !z.2)

def dWordValue (n : Nat) [NeZero n] : List DLetter → Dih n
  | [] => 1
  | t::ts => dAtom n t * dWordValue n ts

def dWordCode (n : Nat) [NeZero n] : List DLetter → Dih n
  | [] => (0,false)
  | t::ts => dInsert t (dWordCode n ts)

theorem dInsertLaw {n : Nat} [NeZero n] (t : DLetter) (z : Dih n) :
    dAtom n t * z = dInsert t z := by
  cases t
  · exact Prod.ext rfl (Bool.false_xor z.2)
  · exact Prod.ext rfl (Bool.false_xor z.2)
  · apply Prod.ext
    · exact Fin.zero_add _
    · change xor true z.2 = !z.2
      cases z.2 <;> rfl`;

export const dihedralLevels = algebraWorld({
  id: 'algebra-dihedral',
  title: ['二面体群的生成元、关系与中心', 'Dihedral generators, relations and center'],
  description: ['从正方形的两个动作出发，找到正多边形的全部对称，并算出奇数边和偶数边情形的中心。',
    'Start with two moves of a square, account for every symmetry of a regular polygon, and find the centers for odd and even polygons.'],
  prelude: geometryPrelude,
  lessons: [
    {
      title: ['把转动与翻面交换次序', 'Swap a turn and a flip'],
      intro: ['顶点沿正方形标为 0、1、2、3。dGen 4 把顶点加一，dRef 4 把编号取负。先做右边的动作，选一个顶点证明这两个动作不交换。', 'Label the square cyclically by 0, 1, 2, 3. The generator dGen 4 adds one and dRef 4 negates the label. Act right-to-left and pick a vertex where the two orders differ.'],
      hint: ['反射固定 0。分别从 0 先转再翻、先翻再转，看看落在哪里。', 'The reflection fixes 0. Compare its two destinations after the compositions.'],
      takeaway: ['同一顶点的落点不同就能区分两个动作。', 'One differing destination distinguishes the two moves.'],
      binders: '', goal: '∃ x : Fin 4, dAct (dGen 4 * dRef 4) x ≠ dAct (dRef 4 * dGen 4) x',
      steps: ['use 0', 'decide'], options: {use: ['2']}, invalid: ['use 0\nrfl'],
    },
    {
      name: 'turnPower', title: ['追踪 k 次转动', 'Track k successive turns'],
      intro: ['Dih n 的正规形坐标由一个模 n 位移和一个翻转标志组成。dRot i 只做位移 i。证明一步旋转的 k 次幂恰是位移 k。', 'Coordinates in Dih n consist of a displacement modulo n and a flip flag. The move dRot i is pure displacement i. Identify the kth power of a one-step rotation.'],
      hint: ['对 k 归纳。归纳步右边增加一格，dAdvance 把位移再增加一格。用 congrArg 给归纳等式两边右乘一次生成元。', 'Induct on k. Extend the preceding rotation by one step, using dAdvance. Apply congrArg to multiply the induction equality on the right by the generator.'],
      takeaway: ['旋转坐标把任意多次转动记录成一个剩余类。', 'A rotation coordinate records an arbitrary number of turns by one residue.'],
      binders: polygon, goal: '∀ k : Nat, dPower (dGen n) k = dRot (Fin.ofNat n k)',
      steps: ['apply Nat.rec', 'rfl', 'intro k ih', 'have moved := congrArg (fun z => z*dGen n) ih',
        'exact moved.trans (dAdvance k)'], options: {exact:['ih']},invalid:['intro k\nrfl'],
    },
    {
      title: ['第一次转回原位', 'Find the first positive return'],
      intro: ['转 n 次回到原位。还须排除每个小于 n 的正次数，才能说旋转的阶恰好是 n。', 'An n-fold rotation returns to the identity. Rule out each smaller positive exponent to establish the exact order.'],
      hint: ['先用 turnPower 读出位移。若 k<n，k 的标准代表就是 k；单位元的位移是零。', 'Read the displacement using turnPower. When k<n its canonical representative is k, and the identity has displacement zero.'],
      takeaway: ['一步旋转的阶是 n；转回原位和第一次转回原位是两项需要分别验证的条件。', 'A one-step rotation has order n: the return at n comes with a minimality proof.'],
      binders: polygon, goal: 'dPower (dGen n) n = 1 ∧ ∀ k : Nat, 0 < k → k < n → dPower (dGen n) k ≠ 1',
      steps:['constructor','exact (turnPower n).trans (congrArg dRot Fin.ofNat_self)',
        'intro k pos small same','have zero := (turnPower k).symm.trans same','exact dShortRotation k pos small zero'],
      options:{rw:['Fin.ofNat_val_eq_self']},invalid:['constructor\nrfl'],
    },
    {
      title: ['找出镜像关系', 'Read the mirror relations'],
      intro:['连续翻两次回到原位。再检查“翻、转、翻”把一步旋转变成哪个动作。','Flipping twice returns to the identity. Identify the move obtained by reflecting, turning once, and reflecting again.'],
      hint:['用 dFlipRot 把左端的反射移到右边，然后把相邻的两个反射抵消。','Move the first flip past the rotation with dFlipRot, then cancel the two consecutive flips.'],
      takeaway:['rⁿ=1、s²=1、srs=r⁻¹ 是整理对称操作串的三条规则。','The rules rⁿ=1, s²=1 and srs=r⁻¹ let us simplify words in the two moves.'],
      binders:polygon,goal:'dRef n * dRef n = 1 ∧ (dRef n * dGen n) * dRef n = (dGen n)⁻¹',
      steps:['constructor','exact dFlipSq','change (dRef n * dRot (1 : Fin n)) * dRef n = _','rw [dFlipRot]', 'rw [mul_assoc, dFlipSq, mul_one]', 'rfl'],
      options:{rw:['← mul_assoc']},invalid:['constructor\nexact dFlipSq\nrfl'],
    },
    {
      name:'flipTurnPower',title:['把翻面移过 k 次旋转', 'Move a flip past k turns'],
      intro:['把 srᵏ 改写成先记录旋转坐标、再记录翻转的形式。旋转指数该取哪个符号？','Put srᵏ in rotation-then-flip notation. Which sign should the rotation exponent carry?'],
      hint:['用 turnPower 把幂变成旋转坐标，再使用 dFlipRot。','Convert the power to a rotation coordinate, then apply dFlipRot.'],
      takeaway:['srᵏ=r⁻ᵏs。对负旋转可先换成它在模 n 意义下的标准代表。','We obtain srᵏ=r⁻ᵏs. A negative exponent can first be reduced to its canonical residue modulo n.'],
      binders:polygon+' (k : Nat)',goal:'dRef n * dPower (dGen n) k = dRot (-(Fin.ofNat n k)) * dRef n',
      steps:['rw [turnPower]', 'exact dFlipRot _'],options:{rw:['← dFlipRot']},invalid:['rfl'],
    },
    {
      title:['化简一个混合词', 'Reduce a mixed word'],
      intro:['在正方形上化简 sr²sr⁻¹。选择小于四的标准指数，使最后只剩旋转。','Reduce sr²sr⁻¹ on the square. Pick its canonical exponent below four to express the result as a rotation.'],
      hint:['让第一个翻面穿过 r² 后两个翻面相消，总指数是 −2−1。','Move the first flip past r² and cancel the two flips. The exponent is −2−1.'],
      takeaway:['剩余指数为 1；原来的操作串只相当于转一步。','The remaining exponent is one, so the entire word is one quarter-turn.'],
      binders:'',goal:'∃ k : Fin 4, ((dRef 4 * dPower (dGen 4) 2) * dRef 4) * (dGen 4)⁻¹ = dPower (dGen 4) k.val',
      steps:['use 1', 'rfl'],options:{use: ['2', '3']},invalid:['use 3\nrfl'],
    },
    {
      number:17, title:['把任意操作串读成正规形坐标', 'Normalize an arbitrary signed word'],
      intro:['dWordValue 按群乘法计算一个词。另一算法从右向左读词，只保存 (i,e)：遇到正转或逆转调整 i，遇到翻面则取负并切换标志。证明对任意有限词都得到相同元素。',
        'dWordValue evaluates a word using group multiplication. A second algorithm scans from the right, retaining only (i,e): turns adjust the displacement, while a flip negates it and toggles the flag. Prove agreement for every finite word.'],
      hint:['对字母表做列表归纳。输入首字母时先使用后缀的归纳假设，再用 dInsertLaw 核对三种前缀规则。',
        'Induct on the word list. At the first letter, use the induction hypothesis on the suffix, then verify the insertion with dInsertLaw.'],
      takeaway:['转、逆转、翻面构成的任意长度操作串都可归约。标志 e 记录末尾剩下的一次翻转。',
        'Signed rotations and flips normalize for words of arbitrary length. The flag records the surviving terminal reflection.'],
      prelude:wordRules, binders:polygon, goal:'∀ w : List DLetter, dWordValue n w = dWordCode n w',
      steps:['apply List.rec','rfl','intro t ts ih','change dAtom n t * dWordValue n ts = dInsert t (dWordCode n ts)',
        'rw [ih]','exact dInsertLaw t _'],
      options:{exact:['ih','rfl']},invalid:['intro w\nrfl'],
    },
    {
      number:7,
      name:'dNormalForm',title:['只用两个生成元表示每个坐标', 'Generate every coordinate by the two moves'],
      intro:['任意动作 z 有位移和翻转标志。给它选一个标准旋转指数和至多一次翻转，以 rⁱsᵉ 表示 z。','Each coordinate move z has a displacement and a flip flag. Select a canonical turn exponent and at most one flip to express z as rⁱsᵉ.'],
      hint:['把 z 拆成 (i,e)。dCoordinate 给出坐标分解，turnPower 将 dRot i 写成生成元的幂。','Unpack (i,e). The coordinate decomposition is dCoordinate, and turnPower turns dRot i into a power of r.'],
      takeaway:['坐标群中的每个元素由 r、s 生成。接下来要核实这些正规形是不同的图形动作，并且确实列全了它们。','The coordinates are generated by r and s. Next verify that they give distinct geometric motions and exhaust them.'],
      binders:polygon+' (z : Dih n)',goal:'∃ i : Fin n, ∃ e : Bool, z = dPower (dGen n) i.val * dTail n e',
      steps:['obtain ⟨i,e⟩ := z', 'use i', 'use e', 'rw [turnPower, Fin.ofNat_val_eq_self]',
        'exact dCoordinate i e'],
      options:{use: ['0', 'i']},invalid:['use 0\nuse false\nrfl'],
    },
    {
      number:8,
      name:'dTwoMarks',title:['用两个顶点辨认正规形', 'Distinguish normal forms with two marked vertices'],
      intro:['若两个动作在 0 与 1 处落点相同，证明它们的两个坐标完全相同。假设 n≥3，向前与向后走一格不同。','Suppose two moves agree at vertices 0 and 1. Prove their coordinates coincide. When n≥3, forward and backward steps are distinct.'],
      hint:['从 0 读出位移。把这两个相同的位移从 1 的落点中消去，dSignRead 就能识别翻转标志。','Read the translations at zero. Cancel the common displacement at one, then use dSignRead to identify the flags.'],
      takeaway:['这 2n 个正规形在顶点上给出 2n 种不同的动作。','The 2n normal forms give 2n distinct vertex motions.'],
      binders:nondegenerate+' (a b : Dih n) (atZero : dAct a 0 = dAct b 0) (atOne : dAct a 1 = dAct b 1)',
      goal:'a=b',steps:['rw [dActZero, dActZero] at atZero','apply Prod.ext','exact atZero',
        'rw [dActOne, dActOne, ← atZero] at atOne','apply dSignRead hn','exact dAddCancel a.1 atOne'],
      options:{exact:['atOne','atZero']},invalid:['exact atZero'],
    },
    {
      number:9,
      name:'dPropagate',title:['排除沿边折返', 'Rule out a backtrack'],
      intro:['f、g 都是保持邻接的单射，在 a 和 a+1 上已经相同。给 a+2 选落点时，为什么两者都必须选择剩下的那个邻居？','The injective adjacency-preserving maps f and g agree at a and a+1. Why must both choose the remaining neighbor for a+2?'],
      hint:['把 f(a) 当作不能折返的顶点。已知 f(a+1) 有两个邻居；dOther 表示排除了其中同一个之后，另一个只能相等。','Use f(a) as the forbidden previous vertex. Apply dOther to the two neighbors of f(a+1) after ruling out that vertex for both moves.'],
      takeaway:['一条边的两个落点决定了下一条边的方向。','The images along one edge determine the direction of the following edge.'],
      binders:nondegenerate+' (f g : Fin n → Fin n) (hf : dSym f) (hg : dSym g) (a : Fin n) (atA : f a = g a) (atB : f (a+1) = g (a+1))',
      goal:'f ((a+1)+1) = g ((a+1)+1)',steps:[
        'have next := hg.2 (a+1) ((a+1)+1) (dNeighborForward _)', 'rw [← atB] at next',
        'apply dOther (hf.2 _ _ (dNeighborForward _)) next (hf.2 _ _ (dNeighborBack _))',
        'exact fun eq => dNeighborsUnequal hn a (hf.1 eq)', 'rw [atA]',
        'exact fun eq => dNeighborsUnequal hn a (hg.1 eq)'],
      options:{exact:['atA','atB']},invalid:['exact atB'],
    },
    {
      number:10,
      name:'dFrameRigid',title:['一条边决定整幅图形', 'One marked edge determines the whole map'],
      intro:['从 0、1 处的相等开始，沿顶点顺序传播，证明两个对称在每个顶点都相同。','Starting with agreement at 0 and 1, propagate around the cycle to prove that the two maps agree everywhere.'],
      hint:['dEdgeInduct 是模 n 上的相邻两点归纳。零、一是初值；dPropagate 正是归纳步。','Use dEdgeInduct, the two-vertex induction on residues. The base cases are given and dPropagate is the induction step.'],
      takeaway:['任意保持邻接的单射都由一条有向边的像唯一确定。','An injective adjacency-preserving map is uniquely determined by the image of one directed edge.'],
      binders:nondegenerate+' (f g : Fin n → Fin n) (hf : dSym f) (hg : dSym g) (h0 : f 0=g 0) (h1 : f 1=g 1)',
      goal:'f=g',steps:['funext x','apply dEdgeInduct (fun a => f a = g a) h0 h1','intro a ha hb','exact dPropagate hn f g hf hg a ha hb'],
      options:{exact:['h0','h1']},invalid:['funext x\nexact h0'],
    },
    {
      number:11,
      name:'dGeometricComplete',title:['找全多边形的几何对称', 'Account for all polygon symmetries'],
      intro:['f 是任意保持邻接的顶点单射。先看有向边 (0,1) 的像，为 f 选出相应的位移和方向，再证明全部顶点的作用一致。','Let f be any injective vertex map preserving adjacency. Use the directed edge (0,1) to select a displacement and direction, then prove agreement on all vertices.'],
      hint:['f 1 是 f 0 的邻居；dDirection 读出翻转标志。把候选动作的标准坐标送入上一关的刚性定理。','The point f 1 is a neighbor of f 0. Read the flag with dDirection, then apply the edge rigidity theorem to the candidate move.'],
      takeaway:['坐标动作穷尽全部正 n 边形对称。结合移词规则与正规形唯一性，得到 r、s 的生成元–关系描述。','The coordinate moves exhaust the polygon symmetries. The word rules and uniqueness of normal forms give the generators-and-relations description.'],
      binders:nondegenerate+' (f : Fin n → Fin n) (hf : dSym f)',goal:'∃ a : Dih n, f = dAct a',
      steps:['have edge := hf.2 0 1 (Or.inl (Fin.zero_add 1).symm)', 'obtain ⟨e, he⟩ := dDirection edge',
        'use (f 0, e)', 'apply dFrameRigid hn f _ hf (dActSym _)', 'exact (dFrameCandidate (f 0) e).symm', 'exact he'],
      options:{use: ['(f 1,e)']},invalid:['use (f 0,false)\nrfl'],
    },
    {
      number:12,
      name:'dCenterTest',title:['中心只需检查两个生成元', 'Test the center on two generators'],
      intro:['dCentral z 的定义要求与每个元素交换。把任意 h 展成正规形，证明只需检验一步转动与一次反射。','The definition dCentral z asks for commutation with every element. Expand an arbitrary h to prove that it suffices to test a turn and a flip.'],
      hint:['dCommPower 把交换性传给旋转的幂，dCommProduct 再把它传给乘积。根据标志，末尾是单位元或 s。','Use dCommPower for the rotation part and dCommProduct for the product. The flag makes the tail either the identity or s.'],
      takeaway:['中心的全称条件化成了两个可以计算的等式。','Membership in the center has become two computable equations.'],
      binders:polygon+' (z : Dih n)',goal:'dCentral z ↔ z*dGen n=dGen n*z ∧ z*dRef n=dRef n*z',
      steps:['constructor','intro all','exact ⟨all _, all _⟩','intro tests h','obtain ⟨i,e,form⟩ := dNormalForm h',
        'rw [form]','apply dCommProduct','exact dCommPower _ _ tests.1 _','cases e',
        'exact (mul_one z).trans (one_mul z).symm','exact tests.2'],
      options:{exact:['tests.1','tests.2']},invalid:['constructor\nintro h\nexact h'],
    },
    {
      number:13,
      name:'dCenterRotation',title:['中心能包含反射吗？', 'Can a reflection be central?'],
      intro:['若一个翻转与 r 交换，把等式两边的旋转坐标取出来，就必须有 −1=1。利用 n≥3 排除这种可能。','A flip commuting with r would force −1=1 after comparing translation coordinates. Use n≥3 to exclude it.'],
      hint:['取 z*r=r*z 的第一坐标，交换加数后消去 z 的位移。与不翻转时的符号比较即可。','Take the first coordinate of z*r=r*z. Commute the sum and cancel the translation of z, then compare with the unflipped sign.'],
      takeaway:['n≥3 时只有旋转还有可能处在中心。','For n≥3 only rotations can belong to the center.'],
      binders:nondegenerate+' (z : Dih n) (central : dCentral z)',goal:'z.2 = false',steps:[
        'have eq := congrArg Prod.fst (central (dGen n))','change z.1 + dSign z.2 1 = 1 + z.1 at eq',
        'rw [dAddComm 1 z.1] at eq','apply dSignRead hn z.2 false','exact dAddCancel z.1 eq'],
      options:{exact:['central','eq']},invalid:['rfl'],
    },
    {
      number:14,
      name:'dCenterCoordinate',title:['旋转处在中心的同余条件', 'The central rotation congruence'],
      intro:['对纯旋转，唯一剩下的检查来自 s。模 n 意义下 i=−i，标准代表为 0 或满足 2i=n。把这条判据写成双向证明。','For a rotation, the only remaining test comes from s. A residue equal to its negative is zero or has representative i with 2i=n. Prove both directions.'],
      hint:['正向先排除翻转，再用 dRotRefTest。反向证明旋转与 r、s 都交换。','Exclude flips, then use dRotRefTest. For the converse, check commutation with r and s.'],
      takeaway:['问题化成了 2i≡0 mod n 的解。这里标准代表满足 0≤i<n。','The remaining problem is 2i≡0 modulo n with the canonical residue 0≤i<n.'],
      binders:nondegenerate+' (z : Dih n)',goal:'dCentral z ↔ z.2=false ∧ (z.1.val=0 ∨ 2*z.1.val=n)',steps:['constructor', 'intro central', 'have flag := dCenterRotation hn z central', 'constructor',
        'exact flag', 'have comm := central (dRef n)', 'have rot := dRotationOfFlag z flag', 'rw [rot] at comm',
        'exact (dFixedIff _).mp ((dRotRefTest _).mp comm)', 'intro h', 'have rot := dRotationOfFlag z h.1',
        'apply (dCenterTest z).mpr', 'rw [rot]', 'constructor', 'exact dRotGenComm _',
        'exact (dRotRefTest _).mpr ((dFixedIff _).mpr h.2)'],
      options:{exact:['h.2']},invalid:['constructor\nintro h\nexact h'],
    },
    {
      number:15,
      title:['奇数边多边形的中心', 'The center of an odd polygon'],
      intro:['n 为奇数时，2i=n 不可能。排除这一解后，还要验证剩下的单位元确实在中心。','For odd n, the equation 2i=n is impossible. After excluding it, check the converse for the surviving identity.'],
      hint:['使用上一关和 dIsIdentity。若 2i=n，对两边取模 2，左边余 0，右边余 1。','Use the coordinate test and dIsIdentity. If 2i=n, take remainders modulo two: the two sides have remainders zero and one.'],
      takeaway:['奇数 n≥3 时 Z(Dₙ)={1}，特别地，正三角形的全对称群中心平凡。','For odd n≥3 the center is trivial, including the full symmetry group of the equilateral triangle.'],
      binders:nondegenerate+' (odd : n % 2 = 1) (z : Dih n)',goal:'dCentral z ↔ z=1',
      steps:['rw [dCenterCoordinate hn, dIsIdentity]', 'constructor', 'intro h', 'constructor', 'exact h.1',
        'rcases h.2 with zero | twice', 'exact zero', 'have modEq := congrArg (fun t : Nat => t % 2) twice',
        'rw [Nat.mul_mod_right, odd] at modEq', 'exact False.elim (Nat.zero_ne_one modEq)', 'intro h',
        'exact ⟨h.1, Or.inl h.2⟩'],
      options:{exact:['h.2']},invalid:['rfl'],
    },
    {
      number:16,
      title:['偶数边多边形的半转', 'The half-turn in the even case'],
      intro:['n 为偶数时，半转的位移是 n/2。证明中心恰好由单位元与半转组成，特别检查半转确实通过中心测试。','For even n the half-turn has displacement n/2. Prove that the identity and the half-turn exhaust the center, including the reverse implication for the half-turn.'],
      hint:['用 dIsHalf 把“是半转”翻译成坐标等式；偶数时 2*(n/2)=n。','Use dIsHalf to translate the half-turn into coordinates. For even n, twice its half is exactly n.'],
      takeaway:['偶数 n≥3 时 Z(Dₙ)={1,rⁿᐟ²}。正方形的 180° 旋转与每一个反射都交换。','For even n≥3 the center is {1,r^(n/2)}. The 180° rotation of a square commutes with each reflection.'],
      binders:nondegenerate+' (even : n % 2 = 0) (z : Dih n)',goal:'dCentral z ↔ z=1 ∨ z=dRot (dHalf n)',
      steps:['rw [dCenterCoordinate hn, dIsIdentity, dIsHalf]', 'constructor', 'intro h',
        'rcases h.2 with zero | twice', 'exact Or.inl ⟨h.1, zero⟩', 'right', 'constructor', 'exact h.1',
        'have halves := congrArg (fun k : Nat => k/2) twice', 'exact (Nat.mul_div_cancel_left _ (Nat.zero_lt_succ 1)).symm.trans halves', 'intro h',
        'rcases h with unit | half', 'exact ⟨unit.1, Or.inl unit.2⟩', 'constructor', 'exact half.1', 'right',
        'rw [half.2, Nat.mul_comm]', 'exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero even)'],
      options:{exact:['unit','half']},invalid:['left\nrfl'],
    },
  ],
});
