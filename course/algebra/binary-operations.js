import {algebraWorld} from './lesson.js';

export const binaryOperationLevels = algebraWorld({
  id: 'algebra-binary',
  title: ['二元运算', 'Binary operations'],
  description: ['检验一个运算是否总能把结果留在指定集合里。', 'Test whether the result of an operation always stays in the chosen set.'],
  lessons: [
    {
      title: ['两个非零整数的和会走出集合吗？', 'Can a sum leave the set of nonzero integers?'],
      intro: [
        '集合 S 上的二元运算要给每对输入一个唯一的结果，并且结果仍在 S 中。整数相加总能得到一个整数。现在把 S 缩小为所有非零整数：请从 S 中选两个数，使它们的和落在 S 外。用两次 use 分别填入这两个数。',
        'A binary operation on S gives each pair of inputs a unique result in S. Adding two integers always produces an integer. Now take S to be the nonzero integers. Pick two members whose sum lies outside S. Enter each number in its own use block.',
      ],
      hint: [
        '哪个整数被排除在集合外？先选一个允许的整数，再想另一个数要是多少才能到达那个结果。',
        'Which integer is outside the set? Start with any allowed integer. What would you add to it to reach that result?',
      ],
      takeaway: [
        '这两个输入都在 S 中，和却是 0。只要有一对输入使结果落在集合外，就能推翻封闭性。判断封闭性时，要同时说清集合与运算。',
        'Both inputs belong to S, but their sum is zero. A single pair with a result outside S disproves closure. Closure depends on both the set and the operation.',
      ],
      binders: '',
      goal: '∃ a b : Int, a ≠ 0 ∧ b ≠ 0 ∧ a + b = 0',
      steps: ['use 2', 'use (-2)', 'decide'],
      invalid: ['use 0\nuse 0\ndecide', 'use 2\nuse 3\ndecide', 'use 2\ndecide'],
    },
    {
      title: ['换成乘法，结果还会走出去吗？', 'Does multiplication stay inside?'],
      intro: [
        '沿用上一关的非零整数集合，这次把运算换成乘法。a 和 b 是任意两个非零整数。要用反证法说明它们的积仍在集合里，你应该先假设什么？',
        'Keep the set of nonzero integers and switch to multiplication. Let a and b be any nonzero integers. To prove by contradiction that their product stays in the set, what would you assume?',
      ],
      hint: [
        '用 Not.intro 将否定命题化成矛盾：假设 a*b=0。整数的零乘积定理 Int.mul_eq_zero 说明至少一个因子是零。分别找出与每种情况冲突的已知条件。',
        'Apply Not.intro and assume a*b=0. The zero-product law Int.mul_eq_zero says at least one factor is zero. Find the hypothesis that contradicts each case.',
      ],
      takeaway: [
        '输入是任意的，所以乘法对非零整数封闭。一个集合配上一个二元运算，就叫原群（magma）。上一关和这一关用的是同一个集合，选择的运算决定了能否得到原群。',
        'The inputs were arbitrary, so the nonzero integers are closed under multiplication. A set equipped with a binary operation is a magma. The same set failed the closure test for addition and passed it for multiplication.',
      ],
      binders: '(a b : Int) (ha : a ≠ 0) (hb : b ≠ 0)',
      goal: 'a * b ≠ 0',
      steps: ['apply Not.intro', 'intro h', 'rcases Int.mul_eq_zero.mp h with az | bz', 'exact ha az', 'exact hb bz'],
      options: {exact: ['ha', 'hb']},
      invalid: ['apply Not.intro\nintro h\nexact ha h', 'apply Not.intro\nintro h\nrcases Int.mul_eq_zero.mp h with az | bz\nexact ha az'],
    },
    {
      title: ['把半群的两项要求分开', 'Separate the two semigroup obligations'],
      intro: ['正整数加法是半群，需要两份证据：结果总是正整数，且三个数相加满足结合律。目标中的 ∧ 表示这两件事都要证明。点 constructor，看一个目标怎样变成两个。','Positive integers form a semigroup under addition. You need two pieces of evidence: sums stay positive, and addition is associative. The symbol ∧ asks for both. Choose constructor and watch one goal become two.'],
      hint: ['构造子是建立目标的一种规则。在 P ∧ Q 这里，constructor 选中 And.intro：给它 P 的证明和 Q 的证明，就得到 P ∧ Q 的证明。第一个分支用 Int.add_pos；第二个分支沿用整数加法结合律。','A constructor is a rule for building evidence. For P ∧ Q, constructor selects And.intro: a proof of P and a proof of Q together prove the conjunction. Apply positivity in the first branch and integer associativity in the second.'],
      takeaway: ['constructor 根据目标选择构造子。本题选中 And.intro，留下封闭性、结合律两个目标；这两项目标都完成，才证明了正整数加法是半群。','constructor selects a constructor for the current goal. Here And.intro produced the closure and associativity goals. Both proofs are needed to establish the semigroup laws.'],
      binders: '', goal: '(∀ a b : Int, 0 < a → 0 < b → 0 < a+b) ∧ (∀ a b c : Int, (a+b)+c=a+(b+c))',
      steps: ['constructor', 'intro a b ha hb', 'exact Int.add_pos ha hb', 'exact Int.add_assoc'],
      invalid: ['constructor\nexact Int.add_assoc','constructor\nintro a b ha hb\nexact Int.add_pos ha hb'],
    },
    {
      title: ['正整数加法有单位元吗？', 'Can a positive integer act as an additive identity?'],
      intro: ['幺半群（monoid）是有双侧单位元的半群。如果一个正整数 e 是加法单位元，那么 e+1 必须等于 1。正整数加法能满足这条要求吗？','A monoid is a semigroup with a two-sided identity. A positive additive identity e would have to satisfy e+1=1. Test this necessary condition.'],
      hint: ['假设 e 存在，把左单位律用到 1。因为 e>0，Int.lt_add_of_pos_left 告诉你 1<e+1。','Assume e exists and apply its left identity law at 1. Since e is positive, Int.lt_add_of_pos_left gives 1<e+1.'],
      takeaway: ['连左单位元都找不到，因此正整数加法是半群却不是幺半群。0 的确能保持加数不变，但它不属于这个集合。','There is no left identity, hence no two-sided identity. Zero would leave each summand unchanged, but it is outside this set.'],
      binders: '', goal: '¬ ∃ e : Int, 0 < e ∧ ∀ a : Int, 0 < a → e+a=a',
      steps: ['apply Not.intro','rintro ⟨e, pos, leftId⟩','have bigger := Int.lt_add_of_pos_left 1 pos','rw [leftId 1 Int.zero_lt_one] at bigger','exact Int.lt_irrefl 1 bigger'],
      invalid: ['use 0','apply Not.intro\nrintro ⟨e, pos, leftId⟩\nexact pos'],
    },
    {
      title: ['把零加入集合', 'Put zero back into the set'],
      intro: ['自然数在本课中包括 0。加法封闭且满足结合律，再选出一个自然数 e，证明无论把它加在左边还是右边都不改变原数。','Here the natural numbers include zero. Addition is closed and associative. Choose a natural number e and prove it leaves every input unchanged on both sides.'],
      hint: ['use 选择 e；引入任意的 n 后，判断两个单位律各对应哪一个目标。','Choose e with use, introduce an arbitrary n, and match the two identity laws to the goals.'],
      takeaway: ['自然数加法有双侧单位元 0，因此构成幺半群。接下来检验每个自然数能否撤销自己的作用。','Natural addition has the two-sided identity 0, making it a monoid. Next test whether every natural number has an inverse.'],
      binders: '', goal: '∃ e : Nat, ∀ n : Nat, e+n=n ∧ n+e=n',
      steps: ['use 0','intro n','constructor','exact Nat.zero_add n','exact Nat.add_zero n'],
      invalid: ['use 1\nintro n\nconstructor\nexact Nat.zero_add n'],
    },
    {
      title: ['任意两次整数移动能交换吗？', 'Can any two integer moves exchange places?'],
      intro: ['群中若对任意 a、b 都有 ab=ba，就称它为阿贝尔群。整数加法群里怎样用这条性质证明：先走 a，再走 b，最后走 −a，净位移是 b？','A group is abelian if any two elements commute. In the additive group of integers, commute two moves so that the outward move a and its inverse cancel.'],
      hint: ['先换 a 和 b 的次序，再移动括号，把 a 与 −a 放在一起。','Commute a and b first. Reassociate to bring a and −a together.'],
      takeaway: ['结合律只移动括号；交换律允许改变因子的先后次序。在一般群中不能随意把两个因子对调。','Associativity moves parentheses. Commutativity changes the order of the factors, which an arbitrary group need not allow.'],
      binders: '(a b : Int)', goal: '(a+b)+(-a)=b',
      steps: ['rw [Int.add_comm a b]','rw [Int.add_assoc]','rw [Int.add_right_neg]','exact Int.add_zero b'],
      options: {rw:['Int.add_comm b (-a)']}, invalid:['exact Int.add_right_neg a'],
    },
  ],
});
