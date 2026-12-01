import { algebraWorld } from './lesson.js';
import { groupPrelude, subgroupSetDefinition } from './theory.js';

export const gpowDefinition = `def gpow {G : Type} [Group G] (g : G) : Nat → G
  | 0 => 1
  | n + 1 => gpow g n * g`;

export const powerPredicates = `${gpowDefinition}

def InPowers {G : Type} [Group G] (g x : G) : Prop := ∃ n : Nat, gpow g n = x

def HasOrder {G : Type} [Group G] (g : G) (d : Nat) : Prop :=
  0 < d ∧ gpow g d = 1 ∧ ∀ k : Fin d, 0 < k.val → gpow g k.val ≠ 1`;

export const powersAndTurns = groupPrelude + `

${powerPredicates}

${subgroupSetDefinition}

inductive Turn where
  | still | quarter | half | back
  deriving DecidableEq

def Turn.ticks : Turn → Nat
  | .still => 0
  | .quarter => 1
  | .half => 2
  | .back => 3

def Turn.ofTicks (n : Nat) : Turn :=
  match n % 4 with
  | 0 => .still
  | 1 => .quarter
  | 2 => .half
  | _ => .back

instance : Group Turn where
  mul a b := Turn.ofTicks (a.ticks + b.ticks)
  ofNat := .still
  inv a := Turn.ofTicks (4 - a.ticks)
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl`;

const abstractGroup = '{G : Type} [Group G] (g : G)';

export const cyclicLevels = algebraWorld({
  id: 'algebra-cyclic',
  title: ['幂、生成元与元素阶', 'Powers, generators and order'],
  description: ['从群乘法定义幂，找出能生成正方形全部旋转的元素和只生成一半旋转的元素。',
    'Build powers from the group operation, then compare a quarter-turn and a half-turn as generators of square rotations.'],
  prelude: powersAndTurns,
  lessons: [
    {
      title: ['把平方拆成两次乘法', 'Unfold a square'],
      intro: ['gpow g 0 是单位元，每增加一次指数，就在右边再乘一个 g。展开 gpow g 2，看看最左边还留下什么。',
        'The zeroth power is the identity. Increasing the exponent by one multiplies by g on the right. Expand gpow g 2 and inspect the first factor.'],
      hint: ['展开两次得到 (1 * g) * g。用单位元公理化简括号内的乘积。',
        'Two expansions give (1 * g) * g. Apply the identity law inside the parentheses.'],
      takeaway: ['以单位元为起点，只需用群乘法就能定义所有自然数次幂。',
        'Starting at the identity, repeated multiplication defines every natural power.'],
      binders: abstractGroup, goal: 'gpow g 2 = g * g',
      steps: ['change (1 * g) * g = g * g', 'rw [one_mul]'],
      options: {rw: ['mul_one', 'mul_inv'], change: ['g * 1 = g * g']},
      invalid: ['rfl'],
    },
    {
      name: 'powerAdd',
      title: ['接上第二串因子', 'Concatenate two strings of factors'],
      intro: ['先乘 m 个 g，再乘 n 个 g。固定 m，对第二串的长度 n 归纳，证明两串连起来给出 m + n 次幂。',
        'Multiply m copies of g, followed by n more copies. Keep m fixed and use induction on the length n of the second string.'],
      hint: ['用 Nat.rec 后先处理 n = 0。归纳步把最后一个 g 留在右端，应用归纳假设以后只需移动括号。',
        'Apply Nat.rec and handle n = 0 first. In the successor step, leave the last g on the right. After the induction hypothesis, only the parentheses differ.'],
      takeaway: ['同一个群元素的两串幂相乘，指数相加。证明只用了单位元律与结合律。',
        'Multiplying two powers of one element adds the exponents. The identity and associativity laws were enough.'],
      binders: abstractGroup + ' (m : Nat)', goal: '∀ n : Nat, gpow g (m + n) = gpow g m * gpow g n',
      steps: ['apply Nat.rec', 'exact (mul_one (gpow g m)).symm', 'intro n ih',
        'change gpow g (m + n) * g = gpow g m * (gpow g n * g)', 'rw [ih]', 'exact mul_assoc _ _ _'],
      options: {exact: ['mul_one (gpow g m)', 'one_mul (gpow g m)', '(mul_assoc _ _ _).symm'], rw: ['← ih']},
      invalid: ['apply Nat.rec\nexact mul_one (gpow g m)'],
    },
    {
      name: 'powerProduct',
      title: ['为两个幂的乘积找见证', 'Find an exponent for a product'],
      intro: ['InPowers g x 表示存在自然数 n 使得 gpow g n = x。已知 x 和 y 都是 g 的自然数次幂，找出表示 x * y 的指数。',
        'InPowers g x means some natural exponent n satisfies gpow g n = x. Given an exponent for each of x and y, find one for x * y.'],
      hint: ['用 obtain 从 hx 和 hy 各取出一个指数。上关的 powerAdd 将这两个指数与你要证明的乘积联系起来。',
        'Use obtain to extract an exponent from each hypothesis. The preceding powerAdd theorem connects those exponents to your target product.'],
      takeaway: ['所有自然数次幂包含单位元，也对乘法封闭。要判定它们是否组成子群，还需要检查取逆。',
        'The natural powers contain the identity and are closed under multiplication. Subgroup closure also requires inverses.'],
      binders: abstractGroup + ' (x y : G) (hx : InPowers g x) (hy : InPowers g y)', goal: 'InPowers g (x * y)',
      steps: ['obtain ⟨m, hm⟩ := hx', 'obtain ⟨n, hn⟩ := hy', 'use m + n',
        'rw [powerAdd]', 'rw [hm]', 'rw [hn]'],
      options: {rw: ['← hm', '← hn']},
      invalid: ['obtain ⟨m, hm⟩ := hx\nobtain ⟨n, hn⟩ := hy\nuse m * n\nrw [powerAdd]'],
    },
    {
      name: 'afterPeriod',
      title: ['从指数中去掉一整圈', 'Remove a full cycle from an exponent'],
      intro: ['已知 g 的 d 次幂回到单位元。证明再走 n 步，与从单位元直接走 n 步到达同一位置。',
        'The dth power of g is the identity. Show that taking n more steps reaches the same place as taking n steps from the start.'],
      hint: ['先把 d + n 次幂拆成两段，再把第一段换成单位元。',
        'Split the power at d and use the given return to replace the first part by the identity.'],
      takeaway: ['每个回到单位元的正指数都是周期。元素的阶取这些正指数中最小的一个。',
        'Every positive exponent returning to the identity is a period. The order is the least such exponent.'],
      binders: abstractGroup + ' (d n : Nat) (hd : gpow g d = 1)', goal: 'gpow g (d + n) = gpow g n',
      steps: ['rw [powerAdd]', 'rw [hd]', 'exact one_mul _'],
      options: {rw: ['← hd', 'mul_one'], exact: ['mul_one _']},
      invalid: ['rw [hd]'],
    },
    {
      title: ['用一个四分之一转生成全部旋转', 'Generate all rotations with a quarter-turn'],
      intro: ['正方形绕中心顺时针转 0、90、180、270 度，在模型里依次叫 still、quarter、half、back。给每一种旋转选一个指数，证明它都是 quarter 的幂。',
        'The four clockwise rotations of a square through 0, 90, 180 and 270 degrees are still, quarter, half and back. Choose a power of quarter for each rotation.'],
      hint: ['对目标旋转 x 分类。每个分支填入所需的四分之一转次数，rfl 会核对旋转的乘法表。',
        'Split into cases on the target rotation x. Give its number of quarter-turns and let rfl check the multiplication.'],
      takeaway: ['同一个元素的幂遍历了整个群。这样的元素叫作生成元，正方形的旋转群就是循环群。',
        'The powers of one element cover this entire group. Such an element is a generator, and the rotation group of the square is cyclic.'],
      binders: '', goal: '∀ x : Turn, InPowers Turn.quarter x',
      steps: ['intro x', 'cases x', 'use 0', 'rfl', 'use 1', 'rfl', 'use 2', 'rfl', 'use 3', 'rfl'],
      options: {},
      invalid: ['intro x\ncases x\nuse 1\nrfl'],
    },
    {
      prelude: `theorem checkShortPowers {G : Type} [Group G] (g : G) (first : gpow g 1 ≠ 1)
    (second : gpow g 2 ≠ 1) (third : gpow g 3 ≠ 1) (k : Fin 4) (pos : 0 < k.val) : gpow g k.val ≠ 1 := by
  have small := k.isLt
  have cases : k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
  rcases cases with h | h | h
  · exact h ▸ first
  · exact h ▸ second
  · exact h ▸ third

theorem quarterNotStill : Turn.quarter ≠ 1 := by decide
theorem halfNotStill : Turn.half ≠ 1 := by decide
theorem backNotStill : Turn.back ≠ 1 := by decide
theorem oneCircuit : gpow Turn.quarter 4 = 1 := rfl
theorem twoCircuits : gpow Turn.quarter 8 = 1 := rfl`,
      title: ['找出第一次回到原位的指数', 'Find the first positive return'],
      intro: ['转四次或八次都回到原位。为 quarter 选出一个阶 d，再证明任意指数前多转 d 次都不影响结果。HasOrder 要求 d 为正、转 d 次回到原位，并排除所有更小的正指数。',
        'Four and eight quarter-turns both return to the identity. Choose the order d and prove that adding d to any exponent preserves its result. HasOrder asks for positivity, a return at d, and evidence ruling out all earlier positive returns.'],
      hint: ['四次旋转会回到起点。用 checkShortPowers 分别检查一次、两次和三次还没回来，然后用 afterPeriod 推出任意 n 的结论。',
        'Four quarter-turns return to the start. Use checkShortPowers to check that one, two and three turns do not, then apply afterPeriod for arbitrary n.'],
      takeaway: ['quarter 的阶是 4。8 同样是周期，但检查较小正指数时已经在 4 找到一次返回。',
        'The order of quarter is 4. Although 8 is a period, the test of earlier positive powers finds a return at 4.'],
      binders: '', goal: '∃ d : Nat, HasOrder Turn.quarter d ∧ ∀ n, gpow Turn.quarter (d + n) = gpow Turn.quarter n',
      steps: ['use 4', 'constructor', 'constructor', 'exact Nat.succ_pos 3', 'constructor', 'exact oneCircuit', 'apply checkShortPowers Turn.quarter', 'exact quarterNotStill', 'exact halfNotStill', 'exact backNotStill', 'intro n', 'exact afterPeriod Turn.quarter 4 n oneCircuit'],
      options: {exact: ['twoCircuits', 'Nat.succ_pos 7']},
      invalid: ['use 8\nconstructor\nconstructor\nexact Nat.succ_pos 7\nconstructor\nexact twoCircuits\nintro k hk\nexact quarterNotStill'],
    },
    {
      name: 'halfCases',
      packFull: true,
      title: ['半转的幂会落在哪里？', 'Which rotations can a half-turn reach?'],
      intro: ['从原位开始，每多做一次半转，就在原位和半转之间切换。对次数归纳，把这个观察推广到所有自然数次幂。',
        'Beginning at the identity, each additional half-turn toggles between still and half. Use induction on the exponent to account for every natural power.'],
      hint: ['零次幂给出析取的左边。归纳步先用 rcases 分别考虑上一步的两种落点，再判断多乘一次 half 后该选哪一边。',
        'At zero choose the left disjunct. In the successor step, split the two possible previous positions with rcases. Which side is reached after one more half-turn?'],
      takeaway: ['half 的任何自然数次幂都等于 still 或 half。这排除了 quarter 和 back，包括任意多次转动的情形。',
        'Every natural power of half is still or half. This rules out quarter and back even after arbitrarily many steps.'],
      binders: '', goal: '∀ n : Nat, gpow Turn.half n = 1 ∨ gpow Turn.half n = Turn.half',
      steps: ['apply Nat.rec', 'exact Or.inl rfl', 'intro n ih',
        'change gpow Turn.half n * Turn.half = 1 ∨ gpow Turn.half n * Turn.half = Turn.half',
        'rcases ih with h | h', 'rw [h]', 'exact Or.inr rfl', 'rw [h]', 'exact Or.inl rfl'],
      options: {rw: ['← h']},
      invalid: ['apply Nat.rec\nexact Or.inr rfl'],
    },
    {
      number: 9, name: 'halfPowersInv',
      title: ['半转的幂取逆后还在集合里吗？', 'Do inverses stay among the powers of half?'],
      intro: ['x 是半转的某个幂。先找出指数，再利用刚证明的 halfCases 判断 x 的逆需要转几次。','Suppose x is a power of the half-turn. Recover its exponent, then use halfCases to find a power representing its inverse.'],
      hint: ['拿到 x = still 或 x = half 后，在每个分支分别选指数 0 或 1。','Once you know whether x is still or half, choose exponent zero or one in the corresponding branch.'],
      takeaway: ['这就单独证明了取逆封闭。下一关把它和单位元、乘积封闭放在一起，再找一个遗漏的旋转。','You have proved inverse closure. Combine it with the identity and product conditions, then find a missing rotation.'],
      binders: '', goal: '∀ x, InPowers Turn.half x → InPowers Turn.half x⁻¹',
      steps: ['intro x hx', 'obtain ⟨n, hn⟩ := hx', 'rcases halfCases n with h | h',
        'rw [← hn, h]', 'use 0', 'rfl', 'rw [← hn, h]', 'use 1', 'rfl'],
      options: { exact: ['⟨1, rfl⟩', 'hx'], rw: ['hn'] }, invalid: ['intro x hx\nexact hx'],
    },
    {
      number: 8,
      prelude: 'theorem distinctQuarter : ¬ (Turn.quarter = 1 ∨ Turn.quarter = Turn.half) := by decide',
      packFull: true,
      title: ['认证一个真子群', 'Certify a proper subgroup'],
      intro: ['把 half 的自然数次幂收成集合。证明它包含单位元、对乘法和取逆封闭，再证明 quarter 落在集合之外。',
        'Collect the natural powers of half. Prove that they contain the identity, are closed under products and inverses, and leave out quarter.'],
      hint: ['用指数 0、powerProduct 和 halfPowersInv 填好三个子群条件。若 quarter 是第 n 次幂，halfCases n 允许哪些值？',
        'Use exponent zero, powerProduct and halfPowersInv for the subgroup conditions. If quarter were the nth power, which values would halfCases n allow?'],
      takeaway: ['半转生成的循环子群只有两个元素，四分之一转在它之外。接下来可以用群中的元素平移这个子群来构造陪集。',
        'The half-turn generates a cyclic subgroup of two elements, with the quarter-turn outside it. Translating this subgroup by a group element produces a coset.'],
      binders: '', goal: 'IsSubgroupSet (InPowers Turn.half) ∧ ¬ InPowers Turn.half Turn.quarter',
      steps: ['constructor', 'constructor', 'use 0', 'rfl', 'constructor', 'exact powerProduct Turn.half', 'exact halfPowersInv',
        'intro hx', 'obtain ⟨n, hn⟩ := hx', 'have positions := halfCases n', 'rw [hn] at positions',
        'exact distinctQuarter positions'],
      options: {exact: ['halfPowersInv', 'powerProduct Turn.half']},
      invalid: ['constructor\nconstructor\nuse 1\nrfl'],
    },
  ],
});
