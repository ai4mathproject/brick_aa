import { algebraWorld } from './lesson.js';
import { powersAndTurns } from './cyclic.js';
import { groupResults } from './foundations.js';
import { homDefinitions, homPrelude } from './theory.js';
import { homLevels } from './quotients.js';
import { switchGroups } from './isomorphism.js';
import { dihedralWordPrelude } from './dihedral-theory.js';
import { subgroupData } from './quotient-theory.js';

export { orderApplicationLevels } from './order-applications.js';

const chapter = {
  id:'algebra-map-examples', title:['辨认群同构','Recognizing group isomorphisms'],
  description:['写出四阶循环群的两个模型之间的映射，并用元素阶区别同阶的群。',
    'Write maps between models of the four-cycle, then distinguish groups of equal size using element orders.'],
};
const maps='{G K : Type} [Group G] [Group K] (f : G → K) (hm : PreservesMul f)';
const homLaws = [...groupResults, ...homLevels.map(l=>l.provedTheorem).filter(f=>f && ['homUnit','homInverse'].includes(f.name))];

const concrete = algebraWorld({ ...chapter, prelude:powersAndTurns+'\n\n'+homDefinitions, lessons:[
  {
    title:['串联两个群同态','Compose two homomorphisms'],
    intro:['f 将第一个群映到第二个群，g 再映到第三个群。要把 g ∘ f 作用在乘积上，先展开内层映射还是外层映射？',
      'The map f lands in a second group, then g maps into a third. Decide which product law can first be used on the composite.'],
    hint:['先把 f (a*b) 拆成 f a * f b。现在 g 的乘法公式才能用于这个表达式。',
      'Expand f (a*b) into f a * f b. This creates the product to which the law for g applies.'],
    takeaway:['保持乘法的映射可以按定义域与陪域的顺序串联。','Product-preserving maps compose whenever their domains and codomains match.'],
    name:'mapComposition', binders:maps+' {L : Type} [Group L] (g : K → L) (hg : PreservesMul g)',
    goal:'PreservesMul (g ∘ f)', steps:['intro a b','change g (f (a*b)) = g (f a) * g (f b)','rw [hm]','exact hg _ _'],
    options:{rw:['hg'],exact:['hm a b']},invalid:['intro a b\nexact hm a b'],
  },
  {
    title:['用剩余类给四种转动编号','Label the four turns by residues'],
    intro:['Turn 中的四个元素依次编号 0、1、2、3。选出一个逆向解码器，验证两个方向都还原，再检查转动相乘怎样变成模 4 加法。',
      'Label the four elements of Turn by 0, 1, 2 and 3. Choose a decoder, check both round trips and show how multiplication becomes addition modulo four.'],
    hint:['Turn.ofTicks 接受自然数。用 i.val 读取剩余类的代表。readTurnTicks 给出按模 4 取回的标号，Fin.eq_of_val_eq 允许直接比较标号。',
      'Turn.ofTicks accepts a natural count. Read a residue using i.val. The lemma readTurnTicks computes the label modulo four and Fin.eq_of_val_eq lets you compare labels.'],
    takeaway:['这个显式同构把四分之一转送到 [1]₄，把转动的复合送到模加法。','This explicit isomorphism sends a quarter-turn to [1]₄ and rotation composition to modular addition.'],
    prelude:`def turnIndex (t : Turn) : Fin 4 := ⟨t.ticks, by cases t <;> decide⟩

theorem readTurnTicks (k : Nat) : (Turn.ofTicks k).ticks = k % 4 := by
  have readReduced : ∀ i : Fin 4, (Turn.ofTicks i.val).ticks = i.val := by decide
  have read := readReduced (Fin.ofNat 4 k)
  change (Turn.ofTicks (k % 4)).ticks = k % 4 at read
  have reduced : Turn.ofTicks (k % 4) = Turn.ofTicks k := by
    unfold Turn.ofTicks
    rw [Nat.mod_mod]
  rw [reduced] at read
  exact read`,
    binders:'',goal:'∃ back : Fin 4 → Turn, (∀ t, back (turnIndex t) = t) ∧ (∀ i, turnIndex (back i) = i) ∧ ∀ a b, turnIndex (a*b) = turnIndex a + turnIndex b',
    steps:['use fun i => Turn.ofTicks i.val', 'constructor','intro t','cases t','rfl','rfl','rfl','rfl','constructor','intro i','apply Fin.eq_of_val_eq',
      'exact (readTurnTicks i.val).trans (Nat.mod_eq_of_lt i.isLt)','intro a b','apply Fin.eq_of_val_eq','exact readTurnTicks (a.ticks + b.ticks)'],
    invalid:['use fun _ => Turn.still\nconstructor\nintro t\nrfl'],
  },
]});

const rotations = algebraWorld({ ...chapter, prelude:dihedralWordPrelude, afterUses:`abbrev SquareRotation := {g : Dih 4 // g.2 = false}

def squareTurn (i : Fin 4) : SquareRotation := ⟨dRot i,rfl⟩

def rotateProduct (x y : SquareRotation) : SquareRotation :=
  ⟨dMul x.val y.val, by change xor x.val.2 y.val.2 = false; rw [x.property,y.property]; rfl⟩`, lessons:[
  {
    number:3,title:['在正方形里找出这个循环群','Identify the cyclic group inside the square'],
    intro:['squareTurn i 把剩余类 i 送到正规形 (i,false)。给所有旋转构造逆映射，同时证明模加法对应正方形的乘法。',
      'The map squareTurn sends i to the normal form (i,false). Give its inverse on all rotations and prove that modular addition corresponds to the square’s group operation.'],
    hint:['旋转的正规形只有第一坐标可变。第二坐标的证据在 x.property 中。',
      'Only the first coordinate varies in a rotational normal form. The evidence about the second is x.property.'],
    takeaway:['旋转子群等于 C₄ 的一个具体模型。整个 D₄ 还包含翻转标志为 true 的四个元素。',
      'The rotation subgroup realizes C₄. The full D₄ also contains the four elements whose flip flag is true.'],
    binders:'',goal:'∃ back : SquareRotation → Fin 4, (∀ i, back (squareTurn i) = i) ∧ (∀ x, squareTurn (back x) = x) ∧ ∀ i j, squareTurn (i+j) = rotateProduct (squareTurn i) (squareTurn j)',
    steps:['use fun x => x.val.1', 'constructor','intro i','rfl','constructor','intro x','apply Subtype.ext','apply Prod.ext','rfl',
      'exact x.property.symm','intro i j','apply Subtype.ext','exact (dRotAdd i j).symm'],
    options:{exact:['x.property']},invalid:['use fun _ => 0\nconstructor\nintro i\nrfl'],
  },
]});

const properties = algebraWorld({...chapter, prelude:powersAndTurns+'\n\n'+homDefinitions, uses:homLaws, lessons:[
  {
    number:4, title:['逆向映射为什么也保乘法？','Why is the inverse multiplicative?'],
    intro:['f 保持乘法，r 是它的双侧逆。要证明 r 保持乘法，可以先用 f 比较两个候选输入的像。',
      'Suppose f preserves products and r is its two-sided inverse. Compare the images under f of the two candidate inputs to prove that r preserves products.'],
    hint:['把 r 与 f 的左逆关系变成 f 的单射性。右逆关系随后能把 f (r u) 化成 u。',
      'The left inverse makes f injective. Use the right inverse to rewrite f (r u) to u.'],
    takeaway:['保持乘法的双射一旦有了逆函数，逆函数的保乘性就随之确定。',
      'Once a multiplicative bijection has an inverse function, the product law for the inverse follows.'],
    binders:maps+' (r : K → G) (leftInv : ∀ x, r (f x) = x) (rightInv : ∀ y, f (r y) = y)',goal:'PreservesMul r',
    steps:['intro u v','have inj : Function.Injective f := Function.LeftInverse.injective leftInv','apply inj','rw [hm]', 'rw [rightInv]', 'rw [rightInv]', 'rw [rightInv]'],
    options:{rw:['leftInv'],exact:['hm _ _']},invalid:['intro u v\nexact (hm (r u) (r v)).symm'],
  },
  {
    number:5, name:'imageOfPower',title:['同态怎样搬运每一步幂？','Transport each step of a power'],
    intro:['把 g 连乘 k 次，再用 f 取像。证明与先取像再连乘 k 次的结果相同。',
      'Multiply g by itself k times, then apply f. Prove that taking the image first and multiplying k times gives the same result.'],
    hint:['k=0 用 f 保持单位元。后继步先拆开最后一个乘积，再用归纳假设。',
      'For k=0 use preservation of the identity. For the successor, expose the final product before using the induction hypothesis.'],
    takeaway:['f (gᵏ)=(f g)ᵏ 对所有自然数 k 成立，因此同态把周期送到周期。','The equality f (gᵏ)=(f g)ᵏ holds for every natural k, so a homomorphism sends a period to a period.'],
    binders:maps+' (g : G)',goal:'∀ k, f (gpow g k) = gpow (f g) k',
    steps:['apply Nat.rec','exact homUnit f hm','intro k ih','change f (gpow g k * g) = gpow (f g) k * f g','rw [hm, ih]'],
    options:{rw:['← ih'],exact:['mul_one (f g)']},invalid:['apply Nat.rec\nrfl'],
  },
  {
    number:6, name:'sameReturns', title:['在单射下读回周期','Read a return time back through an injection'],
    intro:['同态 f 还具有单射性。证明 g 在第 k 步回到单位元，当且仅当 f g 在第 k 步回到单位元。',
      'Assume f is also injective. Show that g returns to the identity at step k exactly when f g does.'],
    hint:['反方向先应用单射性，再用上一关把 f (gᵏ) 改写成 (f g)ᵏ。',
      'In the reverse direction, apply injectivity and rewrite f (gᵏ) as (f g)ᵏ using the preceding level.'],
    takeaway:['同构保留了一个元素的全部回归次数，也就保留最早的正回归次数。',
      'An isomorphism preserves every return time of an element and therefore the first positive return time.'],
    binders:maps+' (inj : Function.Injective f) (g : G) (k : Nat)',goal:'gpow g k = 1 ↔ gpow (f g) k = 1',
    steps:['constructor','intro returns','rw [← imageOfPower f hm]', 'rw [returns]', 'rw [homUnit f hm]',
      'intro returns','apply inj','simpa only [imageOfPower f hm, homUnit f hm] using returns'],
    options:{rw:['← returns'],exact:['returns']},invalid:['constructor\nintro returns\nexact returns'],
  },
  {
    number:7, name:'preserveExactOrder', title:['同构保留元素的阶','Preserve the exact order'],
    intro:['HasOrder g d 同时记录 d>0、第 d 步返回和每个更小正指数都不返回。把三项证据分别搬到 f g 上。',
      'HasOrder g d records positivity, a return at d and the absence of earlier positive returns. Transfer each of these three pieces to f g.'],
    hint:['最小性需要反向使用 sameReturns：若像元素提前返回，原元素也会提前返回。',
      'Use sameReturns backwards for minimality. An early return of the image would force an early return of the original element.'],
    takeaway:['任意单射群同态都保持有限元素阶，群同构自然也具有这一性质。','Every injective homomorphism preserves finite element orders, in particular every group isomorphism.'],
    binders:maps+' (inj : Function.Injective f) (g : G) (d : Nat) (ord : HasOrder g d)',goal:'HasOrder (f g) d',
    steps:['obtain ⟨pos, returns, first⟩ := ord','constructor', 'exact pos', 'constructor', 'exact (sameReturns f hm inj g d).mp returns','intro k hk earlier','apply first k hk','exact (sameReturns f hm inj g k.val).mpr earlier'],
    options:{exact:['earlier']},invalid:['exact ord'],
  },
  {
    number:8,title:['排除 C₄ 与克莱因四元群的同构','Rule out an isomorphism C₄ ≅ V₄'],
    intro:['两个群各有四个元素。V₄ 的每个元素做两次就返回；Turn.quarter 做两次只转了半圈。用这个差异排除同构。',
      'Both groups have four elements. Every element of V₄ returns after two steps, while two quarter-turns only make a half-turn. Use that difference to rule out an isomorphism.'],
    hint:['假设有单射同态 f，先算 f Turn.quarter 的平方，再通过 sameReturns 把这个周期带回源群。',
      'Assume an injective homomorphism f. Square f Turn.quarter in the target, then transfer that return time back using sameReturns.'],
    takeaway:['同样的群阶不能决定群结构。两群在元素阶上的差别排除了任何同构。','The cardinality of a group does not determine its structure. The difference in element orders rules out every isomorphism.'],
    prelude:switchGroups + `

theorem allSwitchSquares : ∀ y : Bool × Bool, gpow y 2 = 1 := by decide
theorem quarterSquareMoves : gpow Turn.quarter 2 ≠ 1 := by decide`, binders:'',goal:'¬ ∃ f : Turn → Bool × Bool, PreservesMul f ∧ Function.Injective f',
    steps:['intro claimed','obtain ⟨f, hm, inj⟩ := claimed','have squares := allSwitchSquares (f Turn.quarter)',
      'have early := (sameReturns f hm inj Turn.quarter 2).mpr squares','exact quarterSquareMoves early'],
    options:{have:['early := squares (f Turn.half)']},invalid:['intro claimed\nobtain ⟨f, hm, inj⟩ := claimed\nexact inj rfl'],
  },
  {
    number:9,name:'kernelTrivialIffInjective',title:['用核检验单射','Detect injectivity from the kernel'],
    intro:['同态 f 的核是所有被送到单位元的元素。证明核里只有单位元当且仅当 f 是单射。',
      'The kernel consists of the inputs sent to the identity. Prove that it contains only the identity exactly when f is injective.'],
    hint:['若 f x = f y，考虑 x⁻¹*y。把它的像化为 1，然后从核条件推出 x⁻¹*y=1。',
      'If f x = f y, consider x⁻¹*y. Compute its image as 1 and apply the hypothesis on the kernel.'],
    takeaway:['一个同态丢失的信息由它的核测量。核平凡时，相同的像只可能来自同一个输入。',
      'The kernel detects collisions of a homomorphism. A trivial kernel forces inputs with the same image to agree.'],
    prelude:`theorem equalImagesGiveKernelDifference {G K : Type} [Group G] [Group K]
    (f : G → K) (hm : PreservesMul f) {x y : G} (same : f x = f y) : Kernel f (x⁻¹ * y) := by
  change f (x⁻¹ * y) = 1
  rw [hm, homInverse f hm, same, inv_mul]`,
    binders:maps,goal:'(∀ x, Kernel f x → x = 1) ↔ Function.Injective f',
    steps:['constructor','intro trivialKer x y eqn',
      'have unit := trivialKer (x⁻¹*y) (equalImagesGiveKernelDifference f hm eqn)',
      'exact cancelLeft G x⁻¹ ((inv_mul x).trans unit.symm)',
      'intro inj x hx','exact inj (Eq.trans hx (homUnit f hm).symm)'],
    options:{apply:['cancelLeft G x'],rw:['mul_inv']},invalid:['constructor\nintro h x y e\nexact h x e'],
  },
]});
export const mapExampleLevels=[...concrete,...rotations,...properties];

const obstructTheory=`theorem quarterNotBack : (1 : Fin 4) ≠ -1 := by decide

def mirrorAxis : CourseSubgroup (Dih 4) where
  mem g := g.1 = 0
  unit := rfl
  product := by
    intro a b ha hb
    change a.1 + dSign a.2 b.1 = 0
    rw [ha,hb,dSignZero,Fin.add_zero]
  inverse := by
    intro a ha
    change dSign a.2 (-a.1) = 0
    rw [ha,dNegZero,dSignZero]

abbrev mirrorClass (g : Dih 4) := Quotient.mk (cosetSetoid mirrorAxis) g`;

export const obstructionLevels=algebraWorld({
  id:'algebra-obstructions',title:['陪集乘法的障碍','An obstruction to coset multiplication'],
  description:['在正方形的一条反射轴上选取代表元，找出不正规的子群为何无法形成商群。','Use a reflection subgroup of the square to see why multiplying representatives can fail on cosets.'],
  prelude:dihedralWordPrelude, uses:groupResults, afterUses:subgroupData+'\n\n'+obstructTheory, lessons:[
    {
      title:['同一陪集，右乘以后呢？','Do equal cosets survive right multiplication?'],
      intro:['H 由单位和反射 s 组成。1 与 s 属于同一左陪集。右乘四分之一转 r 以后，比较 r 与 sr 的左陪集。',
        'The subgroup H consists of the identity and reflection s. The elements 1 and s lie in one left coset. Multiply each on the right by a quarter-turn r, then compare the cosets of r and sr.'],
      hint:['若 r 与 sr 同类，就有 k∈H 使 rk=sr。k 的转角为零，但这个等式的第一坐标会要求 [1]₄=[−1]₄。',
        'If the classes agreed, rk=sr for some k in H. Its angular coordinate is zero, so the first coordinates would force [1]₄=[−1]₄.'],
      takeaway:['换第一个因子的代表元会改变乘积所在的陪集，这里已经看见良定义性的障碍。',
        'Changing the representative of the first factor changes the coset of the product. This is the obstruction to well-definedness.'],
      name:'mirrorObstruction',binders:'',goal:'SameCoset mirrorAxis 1 (dRef 4) ∧ ¬ SameCoset mirrorAxis (dGen 4) (dRef 4 * dGen 4)',
      steps:['constructor', 'use dRef 4', 'constructor', 'rfl', 'exact one_mul _','rintro ⟨k, hk, ek⟩',
        'have angle : (1 : Fin 4) + k.1 = -1 := congrArg Prod.fst ek',
        'change k.1 = 0 at hk', 'rw [hk, Fin.add_zero] at angle','exact absurd angle quarterNotBack'],
      options:{have:['angle := congrArg Prod.snd ek'],exact:['hk']},invalid:['exact ⟨⟨dRef 4, rfl, one_mul _⟩, fun h => h⟩'],
    },
    {
      title:['商集上为何无法定义这个乘法？','Why can this product not descend?'],
      intro:['假设商集上有运算 op，对所有代表都满足 op [a] [b]=[ab]。在这个公式中依次选 1 与 s 作第一个因子，找出矛盾。',
        'Suppose an operation op on the quotient set satisfies op [a] [b]=[ab] for every choice of representatives. Use 1 and s successively as the first factor to reach a contradiction.'],
      hint:['先由 Quotient.sound 得到 [1]=[s]。把函数 c ↦ op c [r] 应用于等式两边，再用 Quotient.exact 读回陪集关系。',
        'Use Quotient.sound to get [1]=[s]. Apply the function c ↦ op c [r] to both sides. Quotient.exact then reads the resulting equation back as a coset relation.'],
      takeaway:['左陪集总能形成商集。要让代表元乘法下降为群运算，需要正规性。',
        'Left cosets always form a quotient set. Normality is the condition that lets the group operation descend to it.'],
      binders:'',goal:'¬ ∃ op : Quotient (cosetSetoid mirrorAxis) → Quotient (cosetSetoid mirrorAxis) → Quotient (cosetSetoid mirrorAxis), ∀ a b, op (mirrorClass a) (mirrorClass b) = mirrorClass (a*b)',
      steps:['intro claimed','obtain ⟨op, rule⟩ := claimed','have same : mirrorClass 1 = mirrorClass (dRef 4) := Quotient.sound mirrorObstruction.1',
        'have products := congrArg (fun c => op c (mirrorClass (dGen 4))) same','change op (mirrorClass 1) (mirrorClass (dGen 4)) = op (mirrorClass (dRef 4)) (mirrorClass (dGen 4)) at products','rw [rule] at products', 'rw [rule] at products', 'rw [one_mul] at products','apply mirrorObstruction.2','exact Quotient.exact products'],
      options:{apply:['Quotient.sound']},invalid:['intro claimed\nexact mirrorObstruction.2 claimed'],
    },
  ],
});
