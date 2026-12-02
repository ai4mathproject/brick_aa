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
  ],
});
