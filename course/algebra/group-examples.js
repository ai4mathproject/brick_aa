import { algebraWorld } from './lesson.js';
import { groupPrelude } from './theory.js';
import { groupResults } from './foundations.js';

// The chosen operation, identity and inverse remain visible when the group
// record is assembled. Each remaining goal is one of the five group laws.
export const groupConstructor = `def groupFromLaws {A : Type}
    (op : A → A → A) (e : A) (invFn : A → A)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (leftId : ∀ a, op e a = a) (rightId : ∀ a, op a e = a)
    (leftInv : ∀ a, op (invFn a) a = e) (rightInv : ∀ a, op a (invFn a) = e) :
    Group A where
  mul := op
  ofNat := e
  inv := invFn
  mul_assoc := assoc
  one_mul := leftId
  mul_one := rightId
  inv_mul := leftInv
  mul_inv := rightInv`;

const chapter = {
  id:'algebra-group-examples', title:['辨认与构造群', 'Recognize and construct groups'],
  description:['亲自选择单位元、逆运算和群公理的证据。', 'Choose the identity, inversion and the evidence for each group law.'],
};
const examples = algebraWorld({
  ...chapter, prelude:groupPrelude + '\n\n' + groupConstructor,
  lessons:[
    {
      title:['沿数轴撤销移动', 'Undo a move on the number line'],
      intro:['一次移动用带符号的整数表示，先走 a 再走 b 共走 a+b。选择一个返程，同时检验它放在去程前后都能回到原位。','A signed integer measures a displacement. Following a by b gives a+b. Choose a return trip that cancels the move in both orders.'],
      hint:['a 的相反数沿同一路径反向行走。','The opposite of a retraces the path.'],
      takeaway:['在加法记号中，群单位元写作 0，逆元写作 −a。','In additive notation the identity is 0 and the inverse is −a.'],
      binders:'(a : Int)', goal:'∃ b : Int, a + b = 0 ∧ b + a = 0',
      steps:['refine ⟨-a, ?_, ?_⟩','omega','omega'], options:{refine:['⟨a, ?_, ?_⟩','⟨0, ?_, ?_⟩']},
      invalid:['refine ⟨0, ?_, ?_⟩\nomega'],
    },
    {
      title:['哪条群公理失败？', 'Find the failed group law'],
      intro:['自然数相加满足结合律，还有单位元 0。如果它是群，1 的逆元也应是自然数。找出这个要求中的矛盾。','Addition of natural numbers is associative with identity 0. If it defined a group, the inverse of 1 would have to be a natural number. Find the obstruction.'],
      hint:['将假想的逆元写成 k，观察 1+k 的下界。','Call the alleged inverse k and bound 1+k from below.'],
      takeaway:['群要求每个元素都有逆元，单个反例就足以否定这个公理。','A group must provide an inverse for every element. One counterexample defeats the axiom.'],
      binders:'',goal:'¬ ∃ k : Nat, 1 + k = 0',steps:['intro claimed','obtain ⟨k, hk⟩ := claimed','omega'],
      options:{exact:['False.elim','hk']},invalid:['intro claimed\nexact claimed'],
    },
    {
      title:['组装整数加法群', 'Build the additive group of integers'],
      intro:['交出一份整数群结构，其中乘法字段记录加法、单位元字段记录 0、取逆字段记录相反数。groupFromLaws 要求你为所选运算验证五条公理。','Build a group on the integers whose operation is addition, identity is zero and inversion is negation. Supply the five laws requested by groupFromLaws.'],
      hint:['先选择 Int.add、0、Int.neg。结合律与左右单位律已有整数等式，两个逆元等式可用整数算术验证。','Choose Int.add, zero and Int.neg. Use integer associativity and the two identity laws, then check the inverse equations by arithmetic.'],
      takeaway:['整数自带多种运算；这份群结构明确记录了你选择的是哪一种。','A carrier may support many operations. This group structure records your specific choice.'],
      binders:'',goal:'∃ s : Group Int, s.mul = Int.add ∧ s.ofNat = 0 ∧ s.inv = Int.neg',
      steps:['refine ⟨groupFromLaws Int.add 0 Int.neg ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl⟩','exact Int.add_assoc','exact Int.zero_add','exact Int.add_zero','exact Int.add_left_neg','exact Int.add_right_neg'],
      options:{refine:['⟨groupFromLaws Int.add 1 Int.neg ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl⟩']},
      invalid:['refine ⟨groupFromLaws Int.add 1 Int.neg ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl⟩'],
    },
  ],
});
const exponentTwo = algebraWorld({
  ...chapter, prelude:groupPrelude, uses:groupResults,
  lessons:[
    {
      number:4, name:'squareImpliesSelfInverse', title:['平方等于 1 的元素', 'An element whose square is one'],
      intro:['现在改用乘法记号。已知 x*x=1，怎样通过逆元的唯一性比较 x 和它的逆？','Switch to multiplicative notation. Given x*x=1, use uniqueness of the inverse to identify x with its inverse.'],
      hint:['identifyInverse G a b 要求 a*b=1。这里两个位置都填 x。','The lemma identifyInverse G a b needs a*b=1. Use x in both slots.'],
      takeaway:['若一个元素的平方为单位元，则它本身正是它的逆。','An element with square one is its own inverse.'],
      binders:'(G : Type) [Group G] (x : G) (square : x * x = 1)',goal:'x⁻¹ = x',
      steps:['symm','apply identifyInverse G x','exact square'], options:{exact:['square.symm']},invalid:['exact square'],
    },
    {
      number:5, title:['平方恒为 1 的群必交换', 'When every square is one'],
      intro:['群中每个元素的平方都是 1。算一次整个乘积 ab 的逆，再分别算 a 和 b 的逆，把这两种计算对照起来。','Every element squares to one. Invert the product ab as a single element, then invert it factor by factor.'],
      hint:['先把 a*b 写成自己的逆。上一关对 a、b、a*b 都适用。','Write a*b as its own inverse. The preceding lemma applies to the product and to each factor.'],
      takeaway:['证明只用了群公理，因此有限群和无限群都满足这个结论。','Only the group laws entered this argument. It applies to finite and infinite groups alike.'],
      binders:'(G : Type) [Group G] (squares : ∀ x : G, x * x = 1) (a b : G)',goal:'a * b = b * a',
      steps:['rw [← squareImpliesSelfInverse G (a * b) (squares (a * b))]','rw [reverseProduct G a b]','rw [squareImpliesSelfInverse G b (squares b)]','rw [squareImpliesSelfInverse G a (squares a)]'],
      options:{exact:['squares a','squares (a * b)']},invalid:['exact squares (a * b)'],
    },
  ],
});
export const groupExampleLevels = [...examples, ...exponentTwo];
