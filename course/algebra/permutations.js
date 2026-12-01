import { algebraWorld } from './lesson.js';
import { groupPrelude } from './theory.js';
import { groupConstructor } from './group-examples.js';

export const permutationTheory = `structure MotionMap (A : Type) where
  run : A → A
  back : A → A
  undo (x : A) : back (run x) = x
  redo (x : A) : run (back x) = x

def permCompose {A : Type} (p q : MotionMap A) : MotionMap A where
  run x := p.run (q.run x)
  back x := q.back (p.back x)
  undo x := by rw [p.undo, q.undo]
  redo x := by rw [q.redo, p.redo]

def permStay (A : Type) : MotionMap A := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
def permReverse {A : Type} (p : MotionMap A) : MotionMap A := ⟨p.back, p.run, p.redo, p.undo⟩

theorem motionExt {A : Type} {p q : MotionMap A} (h : ∀ x, p.run x = q.run x) : p = q := by
  have hf : p.run = q.run := funext h
  have hb : p.back = q.back := by
    funext y
    have e := congrArg p.back (q.redo y)
    rw [← h (q.back y), p.undo] at e
    exact e.symm
  cases p
  cases q
  cases hf
  cases hb
  rfl`;

const swaps = `def swap01 (i : Fin 3) : Fin 3 := if i=0 then 1 else if i=1 then 0 else 2
def swap12 (i : Fin 3) : Fin 3 := if i=0 then 0 else if i=1 then 2 else 1
def next3 (i : Fin 3) := i + 1`;
const square = `def turn4 (i : Fin 4) := i+1
def flip4 (i : Fin 4) := -i`;

export const permutationLevels = algebraWorld({
  id:'algebra-permutations', title:['置换与对称','Permutations and symmetries'],
  description:['复合可逆映射，在顶点上读取换位和旋转的乘积。','Compose reversible maps and read products of swaps and rotations on individual vertices.'],
  prelude:groupPrelude+'\n\n'+groupConstructor+'\n\n'+permutationTheory,
  lessons:[
    {
      title:['动态地找到原像', 'Use a reverse move to find a preimage'],
      intro:['置换 p 保存正向 run、反向 back 以及两次往返规律。先从这些规律推导出 run 是双射。','A permutation p stores a forward map run, a backward map back and the two round-trip laws. Use these laws to prove bijectivity of run.'],
      hint:['对相同输出同时施加 back，再用 undo。要找给定输出 b 的原像，试试 back b 并验证 redo。','Apply back to equal outputs and use undo. For a target b, try back b and verify redo.'],
      takeaway:['可逆变换的往返规律同时给出了单射性和满射性。','The round-trip laws of an invertible move give injectivity and surjectivity.'],
      binders:'(A : Type) (p : MotionMap A)',goal:'Function.Injective p.run ∧ Function.Surjective p.run',
      steps:['constructor','intro a b h','have eq := congrArg p.back h','rw [p.undo, p.undo] at eq','exact eq','intro b','exact ⟨p.back b, p.redo b⟩'],
      options:{exact:['⟨p.run b, p.undo b⟩','h']}, invalid:['constructor\nexact p.undo'],
    },
    {
      title:['撤销复合时先做哪一步？', 'Which move do you undo first?'],
      intro:['从 x 开始，先用 q 再用 p。构造复合的逆函数，验证无论从去程还是返程起步都能回到原点。','From x, act first by q and then by p. Construct the reverse composite and check both round trips.'],
      hint:['把最后执行的 p 先撤销，依次使用 p.undo 与 q.undo。返程使用相反顺序的 redo。','Undo the last move p first. Use p.undo followed by q.undo. Reverse the order of the redo laws on the return trip.'],
      takeaway:['p ∘ q 的逆等于 q⁻¹ ∘ p⁻¹。', 'The inverse of p ∘ q is q⁻¹ ∘ p⁻¹.'],
      binders:'(A : Type) (p q : MotionMap A)',goal:'∃ back : A → A, (∀ x, back (p.run (q.run x)) = x) ∧ (∀ y, p.run (q.run (back y)) = y)',
      steps:['refine ⟨fun z => q.back (p.back z), ?_, ?_⟩','intro x','exact (congrArg q.back (p.undo (q.run x))).trans (q.undo x)',
        'intro y','exact (congrArg p.run (q.redo (p.back y))).trans (p.redo y)'],
      options:{refine:['⟨fun z => p.back (q.back z), ?_, ?_⟩']},invalid:['refine ⟨fun z => p.back (q.back z), ?_, ?_⟩\nintro x\nrfl'],
    },
    {
      title:['所有置换组成一个群', 'Make all permutations into a group'],
      intro:['任意集合 A 上的全部可逆变换组成对称群。选复合、恒等变换和反向变换作为结构，再证明公理。','Build the symmetric group on an arbitrary type A. Choose composition, the identity move and reversal, then verify the laws.'],
      hint:['结合律和单位律按定义成立。逆元律用 motionExt 转到每个输入，再提交已有的往返等式。','Associativity and identity reduce by definition. For each inverse law, use motionExt and supply the appropriate round-trip equation.'],
      takeaway:['对有 n 个元素的集合取这一构造，得到对称群 Sₙ。','On an n-element set this construction gives the symmetric group Sₙ.'],
      binders:'(A : Type)',goal:'∃ s : Group (MotionMap A), s.mul = permCompose ∧ s.ofNat = permStay A ∧ s.inv = permReverse',
      steps:['refine ⟨groupFromLaws permCompose (permStay A) permReverse ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl⟩',
        'exact fun _ _ _ => rfl','exact fun _ => rfl','exact fun _ => rfl','intro p','exact motionExt p.undo','intro p','exact motionExt p.redo'],
      options:{exact:['p.undo','p.redo','rfl']},invalid:['refine ⟨groupFromLaws permCompose (permStay A) id ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl⟩'],
    },
    {
      title:['读出两个换位的积', 'Read the product of two transpositions'],
      intro:['三个标号为 0、1、2。swap01 交换 0 和 1，swap12 交换 1 和 2。从右向左执行 (0 1)(1 2)。选择这个乘积并验证做三次回到原点。','On labels 0,1,2, swap01 exchanges zero and one, and swap12 exchanges one and two. Execute (0 1)(1 2) right to left. Identify the product and verify its third power.'],
      hint:['追踪 0→1→2→0。next3 表示模 3 前进一步。','Track the cycle 0→1→2→0. The map next3 advances by one modulo three.'],
      takeaway:['两个换位的乘积可以成为一个三循环。','Two transpositions can compose to a three-cycle.'],
      prelude:swaps,binders:'',goal:'∃ step : Fin 3 → Fin 3, (∀ i, swap01 (swap12 i) = step i) ∧ (∀ i, step (step (step i)) = i)',
      steps:['refine ⟨next3, ?_, ?_⟩','decide','decide'],options:{refine:['⟨swap01, ?_, ?_⟩','⟨swap12, ?_, ?_⟩','⟨id, ?_, ?_⟩']},invalid:['refine ⟨swap01, ?_, ?_⟩\ndecide'],
    },
    {
      title:['一个标号区分两种排列', 'One label distinguishes two products'],
      intro:['把刚才两个换位的执行顺序颠倒。用一个输入的不同去向证明两个乘积不同。','Reverse the order of those two transpositions. Exhibit an input whose two destinations disagree.'],
      hint:['若两个复合函数相等，congrFun 会给出它们在 0 处同值。请计算两边。','Equal functions would agree at zero by congrFun. Evaluate the two sides.'],
      takeaway:['S₃ 中出现非交换性；证明两个函数不相等只需一个区分它们的输入。','The symmetric group S₃ is noncommutative. A single differing input distinguishes two functions.'],
      prelude:swaps,binders:'',goal:'swap01 ∘ swap12 ≠ swap12 ∘ swap01',
      steps:['intro eq','have atZero := congrFun eq 0','exact (by decide : swap01 (swap12 0) ≠ swap12 (swap01 0)) atZero'],
      options:{exact:['atZero']},invalid:['intro eq\nexact eq'],
    },
    {
      title:['在正方形上指定一个置换', 'Specify a permutation of square vertices'],
      intro:['把正方形四个顶点按顺序标为 0 到 3。turn4 走到下一个顶点。为它选择一个逆向操作，并证明两者构成可逆变换。','Number the square vertices cyclically from zero to three. The move turn4 goes to the next vertex. Choose its reverse move and certify the permutation.'],
      hint:['多走三步与后退一步到同一点。用四个有限的输入检验往返。','Advancing three vertices returns to the previous one. Check the round trips on all four inputs.'],
      takeaway:['可逐点核验的置换给出了几何旋转的精确模型。','An explicitly checked permutation models the geometric rotation.'],
      prelude:square,binders:'',goal:'∃ p : MotionMap (Fin 4), p.run = turn4 ∧ p.back = (fun i => i+3)',
      steps:['refine ⟨⟨turn4, fun i => i+3, ?_, ?_⟩, rfl, rfl⟩','decide','decide'],
      options:{refine:['⟨⟨turn4, turn4, ?_, ?_⟩, rfl, rfl⟩']},invalid:['refine ⟨⟨turn4, turn4, ?_, ?_⟩, rfl, rfl⟩'],
    },
  ],
});
