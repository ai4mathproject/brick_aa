export const sdInternalTheory = `

def sdConjugate {G : Type} [Group G] (h x : G) := (h * x) * h⁻¹

def SdNormal {G : Type} [Group G] (S : CourseSubgroup G) :=
  ∀ h x, S.mem x → S.mem (sdConjugate h x)

theorem sdConjugateMove {G : Type} [Group G] (h x y : G) :
    sdConjugate h x * (h * y) = (h * x) * y := by
  change ((h * x) * h⁻¹) * (h * y) = _
  rw [mul_assoc (h * x), undoLeft G h y]

theorem sdConjugateMul {G : Type} [Group G] (h x y : G) :
    sdConjugate h (x * y) = sdConjugate h x * sdConjugate h y := by
  unfold sdConjugate
  rw [mul_assoc h y h⁻¹, mul_assoc (h * x) h⁻¹, undoLeft G h (y * h⁻¹)]
  rw [mul_assoc h (x * y), mul_assoc x y, mul_assoc h x]

theorem sdConjugateTwice {G : Type} [Group G] (h k x : G) :
    sdConjugate (h * k) x = sdConjugate h (sdConjugate k x) := by
  unfold sdConjugate
  rw [reverseProduct G h k, ← mul_assoc ((h * k) * x), mul_assoc h k x,
    mul_assoc h (k * x)]

-- Restrict conjugation to the normal subgroup. Pulling it back along j
-- covers both inclusion of a complement and a homomorphic section.
def sdActionAlong {G H : Type} [Group G] [Group H] (N : CourseSubgroup G)
    (normal : SdNormal N) (j : H → G) (hj : PreservesMul j) : SdAction (Members N) H where
  act h x := ⟨sdConjugate (j h) x.val, normal (j h) x.val x.property⟩
  act_one x := by
    apply Subtype.ext
    change (j 1 * x.val) * (j 1)⁻¹ = x.val
    have hi := inv_mul (1 : G)
    rw [mul_one] at hi
    rw [homUnit j hj, one_mul, hi, mul_one]
  act_mul h k x := by
    apply Subtype.ext
    change sdConjugate (j (h * k)) x.val = _
    rw [hj]
    exact sdConjugateTwice _ _ _
  map_one h := by
    apply Subtype.ext
    change (j h * 1) * (j h)⁻¹ = 1
    rw [mul_one, mul_inv]
  map_mul h a b := Subtype.ext (sdConjugateMul (j h) a.val b.val)

def sdInclude {G : Type} [Group G] (S : CourseSubgroup G) (x : Members S) : G := x.val

theorem sdIncludeMul {G : Type} [Group G] (S : CourseSubgroup G) :
    PreservesMul (sdInclude S) := by intro x y; rfl

def sdAssemble {G H : Type} [Group G] (N : CourseSubgroup G) (j : H → G)
    (p : Members N × H) : G := p.1.val * j p.2

theorem sdShiftFactors {G : Type} [Group G] {a b h k : G} (e : a * h = b * k) :
    b⁻¹ * a = k * h⁻¹ := by
  have t := congrArg (fun z => (b⁻¹ * z) * h⁻¹) e
  change (b⁻¹ * (a * h)) * h⁻¹ = (b⁻¹ * (b * k)) * h⁻¹ at t
  rw [← mul_assoc b⁻¹ a h, mul_assoc (b⁻¹ * a), mul_inv, mul_one, undoLeft] at t
  exact t

theorem sdDifferenceOne {G : Type} [Group G] {a b : G} (e : b⁻¹ * a = 1) : a = b := by
  apply cancelLeft G (b⁻¹)
  rw [e, inv_mul]

theorem sdDiffLeft {G : Type} [Group G] {S : CourseSubgroup G} (a b : Members S) :
    S.mem (b.val⁻¹ * a.val) := S.product (S.inverse b.property) a.property

theorem sdDiffRight {G : Type} [Group G] {S : CourseSubgroup G} (h k : Members S) :
    S.mem (k.val * h.val⁻¹) := S.product k.property (S.inverse h.property)

theorem sdAssembleProduct {G H : Type} [Group G] [Group H] (N : CourseSubgroup G)
    (normal : SdNormal N) (j : H → G) (hj : PreservesMul j) (p q : Members N × H) :
    sdAssemble N j (sdMul (sdActionAlong N normal j hj) p q) =
      sdAssemble N j p * sdAssemble N j q := by
  change (p.1.val * sdConjugate (j p.2) q.1.val) * j (p.2 * q.2) =
    (p.1.val * j p.2) * (q.1.val * j q.2)
  rw [hj, mul_assoc p.1.val, sdConjugateMove, mul_assoc (j p.2), mul_assoc p.1.val]

structure SdSplit (G Q : Type) [Group G] [Group Q] where
  proj : G → Q
  lift : Q → G
  proj_mul : PreservesMul proj
  lift_mul : PreservesMul lift
  section_law (q : Q) : proj (lift q) = q

def sdSplitKernel {G Q : Type} [Group G] [Group Q] (E : SdSplit G Q) : CourseSubgroup G where
  mem x := E.proj x = 1
  unit := homUnit _ E.proj_mul
  product := by
    intro x y hx hy
    rw [E.proj_mul, hx, hy, mul_one]
  inverse := by
    intro x hx
    rw [homInverse _ E.proj_mul, hx]
    have t := inv_mul (1 : Q)
    rwa [mul_one] at t

theorem sdSplitNormal {G Q : Type} [Group G] [Group Q] (E : SdSplit G Q) :
    SdNormal (sdSplitKernel E) := by
  intro h x hx
  change E.proj x = 1 at hx
  change E.proj ((h * x) * h⁻¹) = 1
  rw [E.proj_mul, E.proj_mul, hx, mul_one, homInverse _ E.proj_mul, mul_inv]

def sdResidual {G Q : Type} [Group G] [Group Q] (E : SdSplit G Q) (g : G) := g * (E.lift (E.proj g))⁻¹`;

const internal = '{G : Type} [Group G] (N H : CourseSubgroup G)';
const meet = '(meet : ∀ x, N.mem x → H.mem x → x = 1)';
const cover = '(cover : ∀ g : G, ∃ a b : G, N.mem a ∧ H.mem b ∧ a * b = g)';
const internalAction = 'sdActionAlong N normal (sdInclude H) (sdIncludeMul H)';
const build = 'sdAssemble N (sdInclude H)';
const split = '{G Q : Type} [Group G] [Group Q] (E : SdSplit G Q)';
const coords = 'Members (sdSplitKernel E) × Q';
const join = 'sdAssemble (sdSplitKernel E) E.lift';
const splitAction = 'sdActionAlong (sdSplitKernel E) (sdSplitNormal E) E.lift E.lift_mul';

export const sdInternalLessons = [
  {
    name:'sdInternalUnique',
    title:['为什么分解唯一？','Why are the two factors unique?'],
    intro:['设 N 和 H 的交只有单位元。如果 a h = b k，其中 a、b 在 N 中，h、k 在 H 中，先找出一个同时在两边的元素。',
      'Suppose N and H meet only at the identity. Given a h = b k with a,b in N and h,k in H, find an element belonging to both subgroups.'],
    hint:['sdShiftFactors 把等式整理为 b⁻¹a = kh⁻¹。用交平凡推出 b⁻¹a = 1，再消去公共左因子。',
      'Use sdShiftFactors to get b⁻¹a = kh⁻¹. Trivial intersection gives b⁻¹a = 1. Then cancel the common left factor.'],
    takeaway:['同一元素的两种分解具有相同的 N 因子和 H 因子。','Two decompositions of one element have the same N factor and the same H factor.'],
    binders:internal + ' ' + meet, goal:'Function.Injective (sdAssemble N (sdInclude H))',
    steps:['intro p q e', 'have eqn : p.1.val * p.2.val = q.1.val * q.2.val := e',
      'have shift := sdShiftFactors eqn','have inH : H.mem (q.1.val⁻¹ * p.1.val) := shift.symm ▸ sdDiffRight p.2 q.2',
      'have first := sdDifferenceOne (meet _ (sdDiffLeft p.1 q.1) inH)','rw [first] at eqn',
      'apply Prod.ext', 'apply Subtype.ext', 'exact first', 'apply Subtype.ext', 'exact cancelLeft G q.1.val eqn'],
    options:{exact:['Subtype.ext first', 'shift']}, invalid:['intro p q e\nexact e'],
  },
  {
    title:['识别内部半直积','Recognize the internal semidirect product'],
    intro:['现在 N 正规，每个 g 都能写为 n h。外半直积采用 H 在 N 上的共轭作用。验证装配映射 (n,h) ↦ nh 保乘、单射且满射。',
      'Now N is normal and every g factors as nh. Give the external product the conjugation action of H on N. Verify that assembling (n,h) as nh preserves products and is bijective.'],
    hint:['保乘的关键是把 h 移过下一个 N 因子，sdAssembleProduct 记录了这条换序计算。满射需要把 cover 给出的两个元素和各自的成员证明打包。',
      'Moving h past the next N factor is the computation in sdAssembleProduct. For surjectivity, package both factors from cover with their membership proofs.'],
    takeaway:['正规性确定作用，交平凡确定唯一性，覆盖确定满射。这三个条件给出 N ⋊ H 与 G 的同构。',
      'Normality supplies the action, trivial intersection gives uniqueness, and coverage gives surjectivity. Together they identify N ⋊ H with G.'],
    binders:internal+' (normal : SdNormal N) '+meet+' '+cover,
    goal:'(∀ p q, '+build+' (sdMul ('+internalAction+') p q) = '+build+' p * '+build+' q) ∧ Function.Injective ('+build+') ∧ Function.Surjective ('+build+')',
    steps:['constructor', 'exact sdAssembleProduct N normal (sdInclude H) (sdIncludeMul H)', 'constructor',
      'exact sdInternalUnique N H meet','intro g','obtain ⟨a, b, ha, hb, eqn⟩ := cover g','use (⟨a, ha⟩, ⟨b, hb⟩)', 'exact eqn'],
    options:{exact:['sdInternalUnique H N meet']}, invalid:['constructor\nexact sdInternalUnique N H meet'],
  },
  {
    name:'sdResidualKernel',
    title:['截面剥离商坐标','Remove the quotient coordinate with a section'],
    intro:['π 是满同态，t 是同态截面，满足 π(t q)=q。给定 g，拿掉 t(π g) 后所剩的因子应当落入核中。验证这一点。',
      'The surjective homomorphism π has a homomorphic section t with π(t q)=q. Remove t(π g) from g and show that the remaining factor lies in the kernel.'],
    hint:['把 π 作用到 g·t(πg)⁻¹ 上，依次用保持乘法、保持逆元和截面公式。',
      'Apply π to g·t(πg)⁻¹. Use preservation of products, preservation of inverses and the section identity.'],
    takeaway:['分解中的核坐标是 g·t(πg)⁻¹，商坐标是 πg。',
      'The kernel coordinate is g·t(πg)⁻¹, while the quotient coordinate is πg.'],
    binders:split+' (g : G)',goal:'(sdSplitKernel E).mem (sdResidual E g)',
    steps:['change E.proj (g * (E.lift (E.proj g))⁻¹) = 1','rw [E.proj_mul]','rw [homInverse _ E.proj_mul]','rw [E.section_law]','exact mul_inv (E.proj g)'],
    options:{rw:['E.lift_mul'],exact:['inv_mul (E.proj g)']},invalid:['exact E.section_law (E.proj g)'],
  },
  {
    title:['核与截面的像在哪里相交？','Where does the kernel meet the section image?'],
    intro:['设 x 既被 π 送到 1，又写成某个 t(q)。从两个条件推出 x = 1。',
      'Suppose x maps to 1 under π and also has the form t(q). Use both pieces of information to identify x.'],
    hint:['拆出 q，然后对 t(q) 应用 π 确定 q；最后用 t 保持单位元。',
      'Extract q and apply π to t(q) to determine q. Finish using preservation of the identity by t.'],
    takeaway:['核与截面的像只有单位元这个公共元素，内部判据的交条件随之成立。',
      'The kernel and the image of the section share only the identity, giving the intersection condition of the internal criterion.'],
    binders:split+' (x : G) (hk : E.proj x = 1) (hr : ∃ q, E.lift q = x)',goal:'x = 1',
    steps:['obtain ⟨q, eqn⟩ := hr','rw [← eqn] at hk','rw [E.section_law] at hk','rw [← eqn, hk]','exact homUnit _ E.lift_mul'],
    options:{exact:['hk','homUnit _ E.proj_mul']},invalid:['exact hk'],
  },
  {
    title:['从分裂扩张得到同构','Build the isomorphism from a split extension'],
    intro:['把 (n,q) 送到 n·t(q)。亲自构造反向映射 back，核对两个复合都为恒等，再验证乘法相容。这里 q 通过 t(q) 的共轭作用于核。',
      'Send (n,q) to n·t(q). Construct the inverse back, check both composites, and verify the product law. The action of q on the kernel is conjugation by t(q).'],
    hint:['用前一关构造的核因子和商坐标作为 back(g)。在第一复合中逆元相邻；在第二复合中先求 π(n·t(q))。',
      'Use the residual kernel factor and the quotient coordinate for back(g). Adjacent inverses cancel in the first composite. In the other one first compute π(n·t(q)).'],
    takeaway:['截面给出 G 与 ker(π) ⋊ Q 的显式同构。截面的共轭作用决定扭曲乘法。',
      'The section gives an explicit isomorphism G ≅ ker(π) ⋊ Q. Conjugation through the section determines its twisted multiplication.'],
    prelude:`theorem sdProjectPair {G Q : Type} [Group G] [Group Q] (E : SdSplit G Q)
    (p : Members (sdSplitKernel E) × Q) : E.proj (p.1.val * E.lift p.2) = p.2 := by
  have kernel : E.proj p.1.val = 1 := p.1.property
  rw [E.proj_mul, kernel, E.section_law, one_mul]

theorem sdUndoRight {G : Type} [Group G] (g h : G) : (g * h⁻¹) * h = g := by
  rw [mul_assoc, inv_mul, mul_one]

def splitCoordinates {G Q : Type} [Group G] [Group Q] (E : SdSplit G Q) (g : G) :
    Members (sdSplitKernel E) × Q :=
  (⟨sdResidual E g, sdResidualKernel E g⟩, E.proj g)`,
    binders:split, goal:'∃ back : G → '+coords+', (∀ g, '+join+' (back g) = g) ∧ (∀ p, back ('+join+' p) = p) ∧ ∀ p q, '+join+' (sdMul ('+splitAction+') p q) = '+join+' p * '+join+' q',
    steps:['use splitCoordinates E', 'constructor',
      'intro g','exact sdUndoRight g (E.lift (E.proj g))','constructor','intro p','have quotient := sdProjectPair E p',
      'apply Prod.ext', 'apply Subtype.ext',
      'change (p.1.val * E.lift p.2) * (E.lift (E.proj (p.1.val * E.lift p.2)))⁻¹ = p.1.val',
      'rw [quotient]', 'rw [mul_assoc]', 'rw [mul_inv]', 'rw [mul_one]','exact quotient','exact sdAssembleProduct _ _ _ _'],
    options:{rw:['E.section_law','mul_inv'],exact:['p.1.property','E.proj_mul']},invalid:['use fun g => (1, E.proj g)\nconstructor\nintro g\nrfl'],
  },
];
