import { algebraWorld } from './lesson.js';
import { cosetPrelude, homPrelude } from './theory.js';
import { inclusionPrinciple, quotientPrinciples } from './quotient-principles.js';
import { groupResults } from './foundations.js';

const group = '{G : Type} [Group G]';
const subset = group + ' (S : G → Prop)';
const divisionTest = subset + ' (closed : DivClosed S) (inhabited : ∃ x, S x)';

const cosets = algebraWorld({
  id: 'algebra-cosets', title: ['子群与陪集', 'Subgroups and cosets'], prelude: cosetPrelude + `

${inclusionPrinciple}`,
  lessons: [
    {
      title: ['从一个元素找出单位元', 'Find the identity from one element'],
      intro: ['S 是群里一个非空子集。只知道 S 对 a * b⁻¹ 封闭，怎样找出 S 里的单位元？',
        'Suppose a nonempty subset S contains a * b⁻¹ whenever it contains a and b. Find the identity in S.'],
      hint: ['从非空性取出 x，再把同一个 x 放进封闭律的两个位置。',
        'Take x from the nonemptiness witness. Use that same x in both slots of the closure law.'],
      takeaway: ['任取 S 的一个元素，x * x⁻¹ 就给出了 1。', 'Any element x of S gives the identity as x * x⁻¹.'],
      name: 'unitFromDivision', binders: divisionTest, goal: 'S 1',
      steps: ['obtain ⟨x, hx⟩ := inhabited', 'have he := closed x x hx hx', 'rw [mul_inv] at he', 'exact he'],
      options: { rw: ['inv_mul', 'one_mul'], exact: ['hx', 'inhabited'] },
      invalid: ['obtain ⟨x, hx⟩ := inhabited\nexact hx'],
    },
    {
      title: ['从单位元取逆', 'Recover inverses'],
      intro: ['继续使用同一个判别法。已知 a 在 S 里，找一对元素，使它们的商正好是 a⁻¹。',
        'Continue the subgroup test. Given a in S, choose two members whose quotient is a⁻¹.'],
      hint: ['用上一关得到的 1 作第一个元素。', 'Use the identity from the previous level as the first element.'],
      takeaway: ['1 * a⁻¹ 属于 S，因此 S 对逆封闭。', 'Since 1 * a⁻¹ belongs to S, the subset is closed under inversion.'],
      name: 'inverseFromDivision', binders: divisionTest + ' (a : G) (ha : S a)', goal: 'S (a⁻¹)',
      steps: ['have h1 := unitFromDivision S closed inhabited', 'have hi := closed 1 a h1 ha', 'rw [one_mul] at hi', 'exact hi'],
      options: { have: ['hi := closed a 1 ha h1'], exact: ['ha', 'h1'] },
      invalid: ['exact ha'],
    },
    {
      title: ['把乘法写成除法', 'Recover products'],
      intro: ['剩下的子群条件是对乘法封闭。判别法的第二个位置会取逆，那里该放什么？',
        'The last subgroup condition is closure under multiplication. What should go in the second slot of the division law?'],
      hint: ['先用上一关证明 b⁻¹ 在 S 中，再选择它作除数。', 'Obtain membership of b⁻¹ from the previous level, then use it as the divisor.'],
      takeaway: ['非空且对 a * b⁻¹ 封闭，就能依次推出单位元、逆元和乘积都在 S 中。',
        'Nonemptiness and closure under a * b⁻¹ together give all three subgroup conditions.'],
      binders: divisionTest + ' (a b : G) (ha : S a) (hb : S b)', goal: 'S (a * b)',
      steps: ['have hi := inverseFromDivision S closed inhabited b hb', 'have hp := closed a (b⁻¹) ha hi', 'rw [doubleInv] at hp', 'exact hp'],
      options: { have: ['hp := closed a b ha hb'], exact: ['hi', 'hb'] },
      invalid: ['exact closed a b ha hb'],
    },
    {
      title: ['找出陪集中的见证', 'Find the coset witness'],
      intro: ['x 属于左陪集 gS，意思是能写出 x = g * h 且 h 属于 S。现在你知道 g⁻¹ * x 在 S 中。',
        'Membership of x in the left coset gS asks for h in S with g * h = x. You know that g⁻¹ * x lies in S.'],
      hint: ['选择 g⁻¹ * x 作见证，然后把括号移向左边以消去 g⁻¹。', 'Choose g⁻¹ * x as the witness and reassociate to cancel on the left.'],
      takeaway: ['乘上 g⁻¹ 就把寻找陪集代表的问题带回了 S。', 'Multiplication by g⁻¹ takes the representative problem back into S.'],
      binders: subset + ' (g x : G) (hx : S (g⁻¹ * x))', goal: 'LeftCoset S g x',
      steps: ['use g⁻¹ * x', 'constructor', 'exact hx', 'rw [← mul_assoc]', 'rw [mul_inv, one_mul]'],
      options: { rw: ['mul_assoc', 'inv_mul'] },
      invalid: ['exact ⟨x, hx, rfl⟩'],
    },
    {
      title: ['平移陪集代表', 'Shift a coset representative'],
      intro: ['设 S 对乘法封闭，h 属于 S。若 x = (g * h) * k 且 k 属于 S，怎样把 x 写成 g 乘以 S 的元素？',
        'Suppose S is closed under products and contains h. If x = (g * h) * k for k in S, express x as g times an element of S.'],
      hint: ['拆开陪集成员 hx，合并 h 和 k 作为新的见证。', 'Unpack the coset witness in hx. Combine h and k to obtain a new witness.'],
      takeaway: ['把代表 g 换成 g * h 后，所得陪集包含在原来的陪集中。', 'Replacing g by g * h gives a coset contained in the original coset.'],
      name: 'shiftInto', binders: subset + ' (mulClosed : ∀ a b, S a → S b → S (a * b)) (g h x : G) (hh : S h) (hx : LeftCoset S (g * h) x)',
      goal: 'LeftCoset S g x',
      steps: ['obtain ⟨k, hk, he⟩ := hx', 'use h * k', 'constructor', 'exact mulClosed h k hh hk', 'rw [← mul_assoc]', 'exact he'],
      options: { rw: ['mul_assoc'] },
      invalid: ['obtain ⟨k, hk, he⟩ := hx\nexact ⟨k, hk, he⟩'],
    },
    {
      name: 'cosetAfterShift',
      title: ['证明两个陪集相等', 'Prove that the cosets coincide'],
      intro: ['上一关给出了一个包含方向。若 S 还对逆封闭，证明把代表 g 换成 g * h 后陪集完全相同。',
        'One containment is already available. If S is also closed under inverses, prove that changing g to g * h gives exactly the same coset.'],
      hint: ['用 h⁻¹ 把代表移回来。(g * h) * h⁻¹ 化简成 g，上一关的包含关系就能再用一次。',
        'Shift back by h⁻¹. The representative (g * h) * h⁻¹ simplifies to g, so the previous containment applies a second time.'],
      takeaway: ['同一陪集可以有多个代表。逆元给出了反向包含。',
        'A coset can have many representatives. The inverse shift supplies the reverse containment.'],
      binders: subset + ' (mulClosed : ∀ a b, S a → S b → S (a * b)) (invClosed : ∀ a, S a → S (a⁻¹)) (g h : G) (hh : S h)',
      goal: 'LeftCoset S (g * h) = LeftCoset S g',
      steps: ['apply sameSetByInclusions', 'intro x', 'exact shiftInto S mulClosed g h x hh', 'intro x hx',
        'apply shiftInto S mulClosed (g * h) (h⁻¹) x (invClosed h hh)', 'rw [mul_assoc]', 'rw [mul_inv]', 'rw [mul_one]', 'exact hx'],
      options: { apply: ['shiftInto S mulClosed g h x hh'], rw: ['inv_mul', '← mul_assoc'] },
      invalid: ['rfl'],
    },
    {
      title: ['给六个剩余类分桌', 'Partition the six residues'],
      intro: ['在加法群 ℤ/6 中取子群 H = {0,3}。cosetPair r 列出 r 与 r + 3。已有代表 0，请再选两个，使三张名单合起来每个元素恰好出现一次。',
        'In the additive group ℤ/6 take H = {0,3}. The list cosetPair r contains r and r + 3 modulo six. Pick two representatives besides 0 so each residue appears exactly once across the three lists.'],
      hint: ['0 和 3 已同桌。为剩下的两桌各选一个代表，再用 decide 检查全部六个元素。',
        'The first table already seats 0 and 3. Choose one representative for each remaining table and use decide to check all six residues.'],
      takeaway: ['三个陪集各有两个元素，六个元素各出现一次。这就是本例中的拉格朗日公式 6 = 3 × 2。',
        'Each of the three cosets contributes two elements, with no overlap. This is Lagrange’s formula 6 = 3 × 2 in this example.'],
      prelude: 'def cosetPair (r : Fin 6) : List (Fin 6) := [r, r + 3]',
      binders: '', goal: '∃ a b : Fin 6, ∀ x : Fin 6, (cosetPair 0 ++ cosetPair a ++ cosetPair b).count x = 1',
      steps: ['use 1', 'use 2', 'decide'],
      invalid: ['use 1\nuse 4\ndecide'],
    },
  ],
});

const map = '{G K : Type} [Group G] [Group K] (f : G → K) (hm : PreservesMul f)';

// The relation uses the kernel subgroup; the previous level proves that it
// agrees with equality of images. That proof supplies all three Setoid laws.
const kernelClasses = quotientPrinciples + `

def kernelClasses {G K : Type} [Group G] [Group K] (f : G → K) (hm : PreservesMul f) : Setoid G where
  r x y := Kernel f (x⁻¹ * y)
  iseqv := {
    refl := fun x => (kernelFiber f hm x x).mpr rfl
    symm := fun {x y} h => (kernelFiber f hm y x).mpr ((kernelFiber f hm x y).mp h).symm
    trans := fun {x y z} h k =>
      (kernelFiber f hm x z).mpr (((kernelFiber f hm x y).mp h).trans ((kernelFiber f hm y z).mp k))
  }`;

export const cosetProduct = kernelClasses + `

def cosetProduct {G K : Type} [Group G] [Group K] (f : G → K) (hm : PreservesMul f)
    (q r : Quotient (kernelClasses f hm)) : Quotient (kernelClasses f hm) :=
  Quotient.liftOn₂ q r (fun a b => Quotient.mk _ (a * b)) (by
    intro a b c d hac hbd
    apply Quotient.sound
    apply (kernelFiber f hm (a * b) (c * d)).mpr
    rw [hm, hm, (kernelFiber f hm a c).mp hac, (kernelFiber f hm b d).mp hbd])`;

const hom = algebraWorld({
  id: 'algebra-hom', title: ['同态、核与商', 'Homomorphisms, kernels and quotients'], prelude: homPrelude, uses: groupResults,
  lessons: [
    {
      title: ['只凭乘法找出 f 1', 'Determine f 1 from multiplication'],
      intro: ['f 只承诺保持乘法。比较 f (1 * 1) 的两种写法，推出 f 把单位元送到单位元。',
        'The only promise about f is that it preserves products. Compare two ways to evaluate f (1 * 1) to find the image of the identity.'],
      hint: ['用消去律在两边同时乘上 f 1。新目标的左侧可折回 f (1 * 1)。',
        'Use left cancellation with f 1 as the common factor. The product on the left can then be folded into f (1 * 1).'],
      takeaway: ['一个保持群乘法的映射必然保持单位元。', 'A map preserving group multiplication must preserve the identity.'],
      name: 'homUnit', binders: map, goal: 'f 1 = 1',
      steps: ['apply cancelLeft K (f 1)', 'rw [← hm 1 1]', 'rw [mul_one, mul_one]'],
      options: { apply: ['cancelLeft K (1 : K)'], rw: ['hm 1 1', 'one_mul'] },
      invalid: ['exact hm 1 1'],
    },
    {
      title: ['同态保持逆元', 'Transport inverses'],
      intro: ['要比较 f (x⁻¹) 与 (f x)⁻¹，可以先在它们前面放上同一个因子，让两边都化为单位元。',
        'To compare f (x⁻¹) and (f x)⁻¹, put the same factor in front of each and reduce both sides to the identity.'],
      hint: ['选 f x 作左因子，把 f x * f (x⁻¹) 折回源群计算。', 'Choose f x as the left factor, then fold f x * f (x⁻¹) back into the source group.'],
      takeaway: ['保持乘法也足以保持逆。这个事实会用来计算共轭的像。',
        'Multiplicativity also forces preservation of inverses. You can now compute the image of a conjugate.'],
      name: 'homInverse', binders: map + ' (x : G)', goal: 'f (x⁻¹) = (f x)⁻¹',
      steps: ['apply cancelLeft K (f x)', 'rw [← hm x (x⁻¹)]', 'rw [mul_inv]', 'rw [homUnit f hm]', 'rw [mul_inv]'],
      options: { apply: ['cancelLeft K ((f x)⁻¹)'], rw: ['homUnit f hm', 'inv_mul'] },
      invalid: ['exact hm x (x⁻¹)'],
    },
    {
      packFull: true,
      title: ['用子群判别法检验核', 'Apply the subgroup test to the kernel'],
      intro: ['用子群判别法证明核是子群。先在核里找一个元素，再检验两个核元素的商仍在核里。',
        'Use the subgroup test on the kernel. Exhibit a member, then show that dividing two members gives another.'],
      hint: ['1 在核里。对封闭性，观察到 a 和 b 的像都等于 1，因此它们的像相等。',
        'The identity belongs to the kernel. For closure, the images of a and b are both 1, so they agree.'],
      takeaway: ['核非空且对 a * b⁻¹ 封闭，满足「子群与陪集」中证明的子群判别法。',
        'The kernel is nonempty and closed under a * b⁻¹, precisely the conditions of the subgroup test.'],
      binders: map, goal: '(∃ x, Kernel f x) ∧ ∀ a b, Kernel f a → Kernel f b → Kernel f (a * b⁻¹)',
      steps: ['constructor', 'use 1', 'exact homUnit f hm', 'intro a b ha hb',
        'change f a = 1 at ha', 'change f b = 1 at hb', 'have e := ha.trans hb.symm', 'change f (a * b⁻¹) = 1', 'rw [hm]', 'rw [homInverse f hm]', 'rw [e]', 'rw [mul_inv]'],
      options: { exact: ['homUnit f hm'], rw: ['inv_mul', 'one_mul'] },
      invalid: ['constructor\nexact ⟨1, homUnit f hm⟩'],
    },
    {
      title: ['共轭把核留在原处', 'Keep the kernel closed under conjugation'],
      intro: ['核由所有被 f 送到 1 的元素组成。给定核中的 n 和任意 g，检查共轭 g * n * g⁻¹ 的像。',
        'The kernel consists of elements sent to 1 by f. Compute the image of g * n * g⁻¹ for n in the kernel and arbitrary g.'],
      hint: ['把成员关系展开成等式，分两次展开乘积的像，再代入 f n = 1。',
        'Read kernel membership as an equation. Expand the image of the product twice, then substitute f n = 1.'],
      takeaway: ['核在任意共轭下封闭，这给出了核作为子群的正规性条件。',
        'The kernel is closed under conjugation by every group element, the normality condition for a subgroup.'],
      binders: map + ' (n g : G) (hn : Kernel f n)', goal: 'Kernel f ((g * n) * g⁻¹)',
      steps: ['change f ((g * n) * g⁻¹) = 1', 'rw [hm, hm]', 'change f n = 1 at hn', 'rw [hn, mul_one]', 'rw [homInverse f hm, mul_inv]'],
      options: { rw: ['one_mul', 'inv_mul', '← mul_assoc'] },
      invalid: ['exact hn'],
    },
    {
      packFull: true,
      title: ['何时有相同的像？', 'When do two elements have the same image?'],
      intro: ['把 a 和 b 之间的差写成 a⁻¹ * b。证明差在核里，恰好等价于 a 和 b 的像相同。',
        'Measure the difference between a and b by a⁻¹ * b. Prove that this difference belongs to the kernel exactly when the images of a and b agree.'],
      hint: ['展开后左边出现 (f a)⁻¹ * f b = 1。从这个等式出发，可以在待证等式两边放上 (f a)⁻¹ 再改写。',
        'After expansion the left side reads (f a)⁻¹ * f b = 1. For the forward implication use (f a)⁻¹ as the common left factor in cancellation.'],
      takeaway: ['同态的纤维就是核的左陪集。这条等价关系让商映射可以直接使用之前的等式证明。',
        'The fibers of a homomorphism are the left cosets of its kernel. The equivalence gives a test for changing representatives.'],
      name: 'kernelFiber', binders: map + ' (a b : G)', goal: 'Kernel f (a⁻¹ * b) ↔ f a = f b',
      steps: ['change f (a⁻¹ * b) = 1 ↔ f a = f b', 'rw [hm, homInverse f hm]', 'constructor', 'intro h',
        'apply cancelLeft K ((f a)⁻¹)', 'rw [inv_mul, h]', 'intro e', 'rw [e, inv_mul]'],
      options: { apply: ['cancelLeft K (f b)'], rw: ['mul_inv', '← e'] },
      invalid: ['constructor\nintro h\nexact h'],
    },
    {
      title: ['在核的商集上定义映射', 'Construct the map out of the quotient'],
      intro: ['kernelClasses 按 a⁻¹ * b 是否在核中来分组。请构造一个从这些类到 K 的映射，使 [x] 映到 f x。',
        'The relation kernelClasses identifies a and b when a⁻¹ * b lies in the kernel. Construct a map from these classes to K that sends [x] to f x.'],
      hint: ['用 descendFrom 指定代表元上的公式 f，然后说明满足核关系的两个代表元有相同的像。',
        'Use descendFrom to select f as the formula on representatives. Then use the forward direction of kernelFiber to show that the formula respects the relation.'],
      takeaway: ['f 分解为两步：先取核陪集，再在类上取值。良定义性是这个构造所需的证明。',
        'The original map factors through the projection onto kernel cosets. Well-definedness is the proof needed to construct the factor.'],
      prelude: kernelClasses, binders: map,
      goal: '∃ F : Quotient (kernelClasses f hm) → K, ∀ x, F (Quotient.mk _ x) = f x',
      steps: ['apply descendFrom (kernelClasses f hm) f', 'intro a b hab', 'exact (kernelFiber f hm a b).mp hab'],
      options: { exact: ['(kernelFiber f hm b a).mp hab'] },
      invalid: ['use fun _ => 1\nintro x\nrfl'],
    },
    {
      title: ['分解所得的映射保持乘法', 'Show the factor preserves products'],
      intro: ['商上的乘法用代表元来算：[a] * [b] = [a * b]。设 F [x] = f x。把这个公式用于两个任意的类，推出 F 保持乘法。',
        'Multiplication of classes is defined by [a] * [b] = [a * b]. Given F [x] = f x, use this formula to show F preserves products of arbitrary classes.'],
      hint: ['对两个类作商归纳，得到代表元 a、b。现在可在等号两边使用 hf。',
        'Use quotient induction on both classes to obtain representatives a and b. Then use hf on each side of the equation.'],
      takeaway: ['核上取商保留了乘法。前一关构造的分解映射也是同态。',
        'The quotient by the kernel carries multiplication. The factor constructed in the preceding level is itself multiplicative.'],
      prelude: cosetProduct, binders: map + ' (F : Quotient (kernelClasses f hm) → K) (hf : ∀ x, F (Quotient.mk _ x) = f x) (q r : Quotient (kernelClasses f hm))',
      goal: 'F (cosetProduct f hm q r) = F q * F r',
      steps: ['apply onRepresentativePairs q r', 'intro a b',
        'change F (Quotient.mk _ (a * b)) = F (Quotient.mk _ a) * F (Quotient.mk _ b)', 'rw [hf]', 'rw [hf]', 'rw [hf]', 'exact hm a b'],
      options: { exact: ['hm b a', 'hf a'] },
      invalid: ['rfl'],
    },
    {
      title: ['证明分解唯一', 'Prove the factor is unique'],
      intro: ['F 和 T 都在每个代表元的类上取值 f x。证明它们在整个商集上相等。',
        'Two maps F and T both take the value f x on the class of every representative x. Prove that they agree on the entire quotient.'],
      hint: ['函数外延性给你一个任意的类 q。对 q 使用商归纳，就可以选回一个代表元。',
        'Function extensionality gives an arbitrary class q. Quotient induction lets you work with a representative.'],
      takeaway: ['商集的每个元素都有代表元，因此在所有代表元上的取值唯一决定了分解映射。',
        'Every quotient element has a representative. Agreement on representatives therefore determines the factor map uniquely.'],
      prelude: kernelClasses, binders: map + ' (F T : Quotient (kernelClasses f hm) → K) (hf : ∀ x, F (Quotient.mk _ x) = f x) (ht : ∀ x, T (Quotient.mk _ x) = f x)',
      goal: 'F = T', steps: ['funext q', 'apply onRepresentatives q', 'intro x', 'exact (hf x).trans (ht x).symm'],
      options: { exact: ['hf x', 'ht x', '(ht x).trans (hf x).symm'] },
      invalid: ['funext q\nrfl'],
    },
  ],
});

export { cosets as cosetLevels, hom as homLevels };
export const quotientLevels = [...cosets, ...hom];

export const homResults = [...groupResults, ...hom.map(level => level.provedTheorem).filter(Boolean)];
