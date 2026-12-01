import { algebraWorld } from './lesson.js';
import { cosetProduct, homResults } from './quotients.js';
import { homPrelude } from './theory.js';

const groupMap = '{G K : Type} [Group G] [Group K] (f : G → K) (hm : PreservesMul f)';
const quotient = 'Quotient (kernelClasses f hm)';
const image = 'ImageOf f';
const factorMap = '(F : ' + quotient + ' → ' + image + ')';
const onReps = '(hf : ∀ x, F (Quotient.mk _ x) = imagePoint f x)';
const product = 'imageProduct (imageClosed f hm)';
const factor = groupMap + ' ' + factorMap + ' ' + onReps;

// Supply the type of image elements and the constructors. The closure proof
// needed to turn multiplication in K into a product on the image is level 2.
export const multiplicativeIsoDefinition = `structure IsMultiplicativeIso {A B : Type} (opA : A → A → A) (opB : B → B → B)
    (F : A → B) : Prop where
  injective : Function.Injective F
  surjective : Function.Surjective F
  map_product : ∀ a b, F (opA a b) = opB (F a) (F b)`;

export const imageDefinitions = `def ImageOf {G K : Type} (f : G → K) := { y : K // ∃ x, f x = y }

def imagePoint {G K : Type} (f : G → K) (x : G) : ImageOf f :=
  ⟨f x, x, rfl⟩

def imageProduct {G K : Type} [Group K] {f : G → K}
    (closed : ∀ u v : ImageOf f, ∃ a, f a = u.val * v.val) (u v : ImageOf f) : ImageOf f :=
  ⟨u.val * v.val, closed u v⟩`;

const imageTheory = [cosetProduct,imageDefinitions,multiplicativeIsoDefinition].join('\n\n');

export const switchGroups = `instance : Group Bool where
  mul := xor
  ofNat := false
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

instance (P : Bool × Bool → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff _ Prod.forall.symm

instance : Group (Bool × Bool) where
  mul a b := (xor a.1 b.1, xor a.2 b.2)
  ofNat := (false, false)
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide
`

const switches = switchGroups + `

def firstSwitch (p : Bool × Bool) : Bool := p.1

theorem firstSwitchMul : PreservesMul firstSwitch := by intro a b; rfl

abbrev switchClass (p : Bool × Bool) :=
  Quotient.mk (kernelClasses firstSwitch firstSwitchMul) p

theorem switchClassIff (p q : Bool × Bool) : switchClass p = switchClass q ↔ p.1 = q.1 :=
  sameKernelClass firstSwitch firstSwitchMul p q`;

export const isomorphismLevels = algebraWorld({
  id: 'algebra-isomorphism', title: ['第一同构定理', 'The first isomorphism theorem'],
  description: ['构造从核陪集到像的乘法双射，再算出双开关群的两个商类。',
    'Build a multiplicative bijection from kernel cosets to the image, then identify the two quotient classes of a pair of switches.'],
  prelude: homPrelude, uses: homResults, afterUses: imageTheory,
  lessons: [
    {
      title: ['给输出配上原像', 'Give an output a preimage'],
      intro: ['ImageOf f 的元素携带两样东西：一个输出值，以及它有原像的证明。已知 f a = y，把 y 装进像中。',
        'An element of ImageOf f stores a value and evidence that someone maps to it. Given f a = y, package y as an element of the image.'],
      hint: ['先填入值 y，留下成员证明。再选择 a，利用给出的等式。',
        'Fill the value slot with y and leave the membership proof open. Choose a as its witness and use the given equality.'],
      takeaway: ['z.val 取出像元素的值，z.property 给出一个原像存在的证据。',
        'The field z.val recovers the value. The field z.property records the existence of a preimage.'],
      binders: '(G K : Type) (f : G → K) (a : G) (y : K) (ha : f a = y)',
      goal: '∃ z : ImageOf f, z.val = y',
      steps: ['refine ⟨⟨y, ?_⟩, rfl⟩', 'exact ⟨a, ha⟩'],
      options: { exact: ['ha', '⟨a, ha.symm⟩'] },
      invalid: ['refine ⟨⟨y, ?_⟩, rfl⟩\nexact ha'],
    },
    {
      title: ['在像中做乘法', 'Multiply inside the image'],
      intro: ['u 和 v 各自带有原像。找出一个输入，它的像恰好是 u.val * v.val。',
        'Each of u and v comes with a preimage. Find a single input whose image is u.val * v.val.'],
      hint: ['从两份成员证明中拆出原像 a、b，然后按输出乘法的顺序相乘。',
        'Unpack preimages a and b from their membership proofs. Multiply them in the same order as the output values.'],
      takeaway: ['像对乘法封闭。imageProduct 用这个封闭性证明给乘积配上成员证据。',
        'The image is closed under multiplication. The operation imageProduct uses this closure proof to equip a product with its membership evidence.'],
      name: 'imageClosed', binders: groupMap + ' (u v : ImageOf f)', goal: '∃ x, f x = u.val * v.val',
      steps: ['obtain ⟨a, ha⟩ := u.property', 'obtain ⟨b, hb⟩ := v.property', 'refine ⟨a * b, ?_⟩',
        'rw [hm]', 'rw [ha, hb]'],
      options: { refine: ['⟨b * a, ?_⟩'], exact: ['hm b a'] },
      invalid: ['obtain ⟨a, ha⟩ := u.property\nobtain ⟨b, hb⟩ := v.property\nrefine ⟨b * a, ?_⟩\nrw [hm, hb, ha]'],
    },
    {
      title: ['把核陪集送入像', 'Send a kernel coset into the image'],
      intro: ['用 imagePoint f 把代表 x 送到像中的 f x。要让这成为商集上的映射 F，必须说明换代表元得到相同的像元素。',
        'On a representative x, use imagePoint f to return f x in the image. To descend to a map F on the quotient, show that equivalent representatives give equal image elements.'],
      hint: ['Quotient.lift 要求代表无关性。Subtype.ext 将像元素的相等化为值相等，上一章的 kernelFiber 正好给出这个等式。',
        'Quotient.lift asks for independence of representatives. Subtype.ext reduces equality in the image to equality of values. The previous chapter proved exactly the needed implication with kernelFiber.'],
      takeaway: ['这给出了标准映射 [x] ↦ f x。下面只需它在代表元上的取值公式。',
        'This constructs the canonical map [x] ↦ f x. Its evaluation rule on representatives will suffice for the remaining proofs.'],
      name: 'imageFactorExists', binders: groupMap,
      goal: '∃ F : ' + quotient + ' → ImageOf f, ∀ x, F (Quotient.mk _ x) = imagePoint f x',
      steps: ['refine ⟨Quotient.lift (imagePoint f) ?_, ?_⟩', 'intro a b hab', 'apply Subtype.ext',
        'exact (kernelFiber f hm a b).mp hab', 'intro x', 'rfl'],
      options: { refine: ['⟨imagePoint f, ?_⟩'], exact: ['hab', '(kernelFiber f hm a b).mpr hab'] },
      invalid: ['exact ⟨imagePoint f, fun _ => rfl⟩'],
    },
    {
      number: 9, name: 'sameKernelClass',
      title: ['用输出判别两个核陪集', 'Recognize equal kernel cosets by their outputs'],
      intro: ['给定两个代表元 a、b。把商类的等式翻译成 f a 与 f b 的等式，再证明可以反向翻译。',
        'Take representatives a and b. Translate equality of their quotient classes into an equation between f a and f b, then prove the converse.'],
      hint: ['Quotient.exact 取出代表元的关系，Quotient.sound 把关系变回类等式。用 kernelFiber 连接这个关系与像相等。','Quotient.exact recovers the relation on representatives, and Quotient.sound turns it back into equality of classes. Use kernelFiber to relate it to equality of images.'],
      takeaway: ['现在可以直接比较输出，判定两个代表元是否给出同一个核陪集。','Equality of outputs is now a test for equality of kernel cosets.'],
      binders: groupMap + ' (a b : G)',
      goal: 'Quotient.mk (kernelClasses f hm) a = Quotient.mk _ b ↔ f a = f b',
      steps: ['constructor', 'intro e', 'exact (kernelFiber f hm a b).mp (Quotient.exact e)',
        'intro h', 'apply Quotient.sound', 'exact (kernelFiber f hm a b).mpr h'],
      options: { exact: ['e', 'h'], apply: ['Quotient.exact'] }, invalid: ['constructor\nintro e\nexact e'],
    },
    {
      number: 4,
      title: ['相同的像只来自一个商类', 'Equal images come from one quotient class'],
      intro: ['若 F 在两个核陪集上取值相同，证明这两个类相等。想一想等式在代表元上说了什么。',
        'Suppose F takes the same value on two kernel cosets. Show the cosets are equal by interpreting that equation on representatives.'],
      hint: ['对两个类一起作商归纳。在代表元情形先改写 F 的值，再用 congrArg Subtype.val 取出值的等式。',
        'Induct on both classes together. On representatives rewrite the two values of F, then apply congrArg Subtype.val to compare their underlying values.'],
      takeaway: ['商掉核恰好消除了重合的原像。取商后的映射是单射。',
        'Quotienting by the kernel identifies exactly the inputs that collided. The resulting map is injective.'],
      name: 'imageFactorInj', binders: factor, goal: 'Function.Injective F',
      steps: ['intro p q', 'refine Quotient.inductionOn₂ p q ?_', 'intro a b h', 'rw [hf, hf] at h',
        'apply (sameKernelClass f hm a b).mpr', 'exact congrArg Subtype.val h'],
      alternatives: [['intro p q', 'refine Quotient.inductionOn₂ p q ?_', 'intro a b h', 'rw [hf, hf] at h',
        'apply Quotient.sound', 'apply (kernelFiber f hm a b).mpr', 'exact congrArg Subtype.val h']],
      options: { apply: ['Quotient.exact'], exact: ['h'] },
      invalid: ['intro p q h\nexact h'],
    },
    {
      number: 5,
      title: ['为像元素找一个商类', 'Find a quotient class over an image element'],
      intro: ['给定像中的 y，找一个陪集被 F 送到 y。y 本身保存了所需原像的线索。',
        'Given y in the image, find a coset that F sends to y. The image element itself carries the evidence you need.'],
      hint: ['打开 y.property 得到 x，使 f x = y.val。选择 [x] 作满射所需的见证。',
        'Open y.property to obtain x with f x = y.val. Use the class [x] as the witness for surjectivity.'],
      takeaway: ['把陪域收缩到像以后，每个输出都有原像。这个步骤给出了满射。',
        'Restricting the codomain to the image gives every output a preimage, establishing surjectivity.'],
      name: 'imageFactorSurj', binders: factor, goal: 'Function.Surjective F',
      steps: ['intro y', 'obtain ⟨x, hx⟩ := y.property', 'refine ⟨Quotient.mk _ x, ?_⟩',
        'rw [hf]', 'apply Subtype.ext', 'exact hx'],
      options: { refine: ['⟨x, ?_⟩', '⟨Quotient.mk _ 1, ?_⟩'] },
      invalid: ['intro y\nobtain ⟨x, hx⟩ := y.property\nexact ⟨x, hx⟩'],
    },
    {
      number: 6,
      title: ['两种乘积相容', 'Match the two products'],
      intro: ['左侧先乘陪集再取像，右侧先取像再用 imageProduct 做乘法。验证得到同一个像元素。',
        'On the left, multiply two cosets and then take their image. On the right, take images first and use imageProduct. Show that these give the same element of the image.'],
      hint: ['对两个类同时选择代表元。像元素相等只需要底层值相等，最后回到 f 的乘法公式。',
        'Work with representatives for both classes. Equality of image elements follows from equality of their values, where the product law for f applies.'],
      takeaway: ['标准双射保持群运算，这为第一同构定理补上了代数结构。',
        'The canonical bijection preserves the operation, supplying the algebraic part of the first isomorphism theorem.'],
      name: 'imageFactorMul', binders: factor + ' (p q : ' + quotient + ')',
      goal: 'F (cosetProduct f hm p q) = ' + product + ' (F p) (F q)',
      steps: ['refine Quotient.inductionOn₂ p q ?_', 'intro a b',
        'change F (Quotient.mk _ (a * b)) = imageProduct (imageClosed f hm) (F (Quotient.mk _ a)) (F (Quotient.mk _ b))',
        'rw [hf, hf, hf]', 'apply Subtype.ext', 'exact hm a b'],
      options: { exact: ['hm b a', 'hf (a * b)'] }, invalid: ['rfl'],
    },
    {
      number: 7, name: 'firstIsomorphism',
      title: ['组装第一同构定理', 'Assemble the first isomorphism theorem'],
      intro: ['证明 G 对核的商与 f 的像同构。选出标准映射，把它是单射、满射和保持乘法的三份证明装入 IsMultiplicativeIso。',
        'Prove that the quotient of G by the kernel is isomorphic to the image of f. Choose the canonical map and assemble its injectivity, surjectivity and product law into IsMultiplicativeIso.'],
      hint: ['imageFactorExists 同时给出 F 和计算规则 hf。保留 hf 来识别这个同构在代表元上的作用。',
        'Unpack both F and its evaluation rule hf from imageFactorExists. Keep hf to specify how the isomorphism acts on representatives.'],
      takeaway: ['G/ker f 与 im f 的标准同构把 [x] 送到 f x。两边的群运算在这个对应下相容。',
        'The canonical isomorphism G/ker f ≅ im f sends [x] to f x and carries products on one side to products on the other.'],
      binders: groupMap, goal: '∃ F : ' + quotient + ' → ImageOf f, IsMultiplicativeIso (cosetProduct f hm) (' + product + ') F ∧ ∀ x, F (Quotient.mk _ x) = imagePoint f x',
      steps: ['obtain ⟨F, hf⟩ := imageFactorExists f hm', 'refine ⟨F, ?_, hf⟩', 'constructor',
        'exact imageFactorInj f hm F hf', 'exact imageFactorSurj f hm F hf', 'exact imageFactorMul f hm F hf'],
      options: { exact: ['hf', 'imageFactorExists f hm'] },
      invalid: ['obtain ⟨F, hf⟩ := imageFactorExists f hm\nexact ⟨F, hf, hf⟩'],
    },
    {
      number: 8,
      title: ['两个开关留下几个商类？', 'How many classes survive two switches?'],
      intro: ['双开关群按位异或，firstSwitch 只读取第一个开关。为它的核陪集选两个代表，证明每个状态落入其一，并验证两个代表的类确实不同。',
        'Two switches form a group under bitwise XOR. The homomorphism firstSwitch reads the first switch. Show that two chosen representatives cover all kernel cosets and give distinct classes.'],
      hint: ['按第一个开关的值分类。switchClassIff 是 sameKernelClass 在本例中的写法。选用它的正向或反向，把开关值与商类等式联系起来。',
        'Split on the first switch. The earlier sameKernelClass criterion specializes to switchClassIff. Choose its forward or backward direction to pass between classes and switch values.'],
      takeaway: ['四个开关状态形成两个核陪集，分别对应输出 false 和 true。两个输出按异或相乘，这给出了第一同构定理的一个四阶算例。',
        'The four switch states form two kernel cosets, one for false and one for true. The outputs combine by XOR, giving a four-element example of the first isomorphism theorem.'],
      prelude: switches, binders: '', goal: '(∀ p, switchClass p = switchClass (false, false) ∨ switchClass p = switchClass (true, false)) ∧ switchClass (false, false) ≠ switchClass (true, false)',
      steps: ['constructor', 'intro p', 'cases h : p.1',
        'exact Or.inl ((switchClassIff p _).mpr h)', 'exact Or.inr ((switchClassIff p _).mpr h)',
        'intro e', 'have conflict := (switchClassIff _ _).mp e', 'exact (by decide : false ≠ true) conflict'],
      alternatives: [['constructor', 'intro p', 'cases h : p.1', 'left', 'apply Quotient.sound',
        'exact (kernelFiber firstSwitch firstSwitchMul p (false, false)).mpr h', 'right', 'apply Quotient.sound',
        'exact (kernelFiber firstSwitch firstSwitchMul p (true, false)).mpr h', 'intro e',
        'have impossible := (kernelFiber firstSwitch firstSwitchMul (false, false) (true, false)).mp (Quotient.exact e)',
        'exact (by decide : false ≠ true) impossible']],
      options: { cases: ['h : p.2'], exact: ['rfl', 'e'], apply: ['Quotient.exact'] },
      invalid: ['constructor\nintro p\nleft\nrfl'],
    },
  ],
});
