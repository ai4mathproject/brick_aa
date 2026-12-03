// These are hypotheses of the current exercise. A card supplies a reading of
// the hypothesis, and does not add any declaration to the Lean environment.
const cards = {
  GaussPrimitiveCriterion: [
    ['', 'Gauss 引理。若整数多项式 f 本原，则 f 在 ℤ 中不能分成两个正次数因子，当且仅当它在 ℚ 中也不能这样分解。',
      'Gauss’s lemma. A primitive integer polynomial factors into positive-degree factors over ℚ exactly when it does over ℤ.'],
  ],
  EisensteinCriterion: [
    ['', 'Eisenstein 判别法。若 p 为素数，p 不整除首项系数，p 整除全部较低项系数，且 p² 不整除常数项，则此正次数整数多项式在 ℚ 上不可约。',
      'Eisenstein’s criterion. For a positive-degree integer polynomial, p prime, p not dividing the leading coefficient, p dividing all lower coefficients, and p² not dividing the constant imply irreducibility over ℚ.'],
  ],
  DimensionInvariant: [
    ['', '固定同一个基域嵌入时，有限维空间的任意两组基长度相等。因此同一扩张用两组基算出的次数相同。',
      'For the same base-field embedding, any two finite bases have the same size. Both bases therefore give the same extension degree.'],
  ],
  BoundByDimension: [
    ['', '维数为 n 的空间中，任意 n+1 个向量有一个非平凡线性关系：存在不全为零的系数 cⱼ，使 ∑cⱼvⱼ=0。',
      'Any n+1 vectors in dimension n admit coefficients cⱼ, not all zero, satisfying ∑cⱼvⱼ=0.'],
  ],
  SimpleExtensionDegree: [
    ['', '单扩张次数定理。在有限扩张 E/ℚ 中若不可约多项式 f 以 α 为根，则 ℚ⊆ℚ(α)⊆E 且 [ℚ(α):ℚ]=deg(f)。两层嵌入复合为原嵌入。',
      'If α in a finite extension E/ℚ is a root of an irreducible f, then ℚ⊆ℚ(α)⊆E and [ℚ(α):ℚ]=deg(f), compatibly with the original embedding.'],
  ],
  FiniteSpaceCount: [
    ['', '有限向量空间计数。若 E 含一个有 q 个元素的子域 F，则 |E|=qʳ，其中 r=[E:F]。每个基坐标有 q 种选择。',
      'If the finite field E contains a subfield F of size q, then |E|=qʳ for r=[E:F]. Each basis coordinate has q choices.'],
  ],
  CyclicRootCount: [
    ['', '循环群的单位根计数。在 N 元域的乘法群中，对 n>0，方程 xⁿ=1 恰有 gcd(n,N−1) 个解。',
      'For n>0 the cyclic multiplicative group of a field of size N has gcd(n,N−1) solutions to xⁿ=1.'],
  ],
  DegreeTwoCorrespondence: [
    ['', '有限伽罗瓦对应。中间域 F 对应固定它的子群 H，F=Fix(H)，[F:K]=[G:H]。在本关 |G|=4，二次中间域恰对应二阶子群。',
      'Finite Galois correspondence: F=Fix(H) and [F:K]=[G:H]. Here |G|=4, so quadratic intermediate fields correspond exactly to subgroups of order two.'],
  ],
  FifthCyclotomicLaws: [
    ['quadraticFixed', '分圆域的伽罗瓦对应。自同构对应模 5 的单位 u，由 ζ↦ζᵘ 决定。二次中间域恰是某个非恒等且平方为恒等的自同构的固定域。',
      'An automorphism corresponds to a unit u modulo five via ζ↦ζᵘ. Quadratic intermediate fields are precisely the fixed fields of the nonidentity automorphisms of order two.'],
  ],
  SimpleAlternatingFive: [
    ['', 'A₅ 是单群。正规子群只能是单位群或全群：共轭类大小为 1、15、20、12、12，含单位元的类之并若大小整除 60，只能有 1 或 60 个元素。',
      'A₅ is simple. Its conjugacy classes have sizes 1,15,20,12,12. A union containing the identity whose size divides 60 must have size 1 or 60.'],
  ],
  QuinticPermutationRules: [
    ['intervals', '多项式介值性质。每个两端异号的开区间含有一个实根；互不相交的区间给出不同的根。',
      'Opposite signs at the ends of an interval give a real polynomial root inside. Disjoint intervals yield distinct roots.'],
    ['descartes', 'Descartes 符号法则。正根数不超过 f(X) 非零系数的变号数；以 f(−X) 的变号数限制负根。本题的上界分别为 2 与 1。',
      'Descartes’s rule bounds positive roots by sign changes of f(X) and negative roots by those of f(−X). Here the bounds are two and one.'],
    ['conjugation', '复共轭固定实根。当五个不同的根中恰有三个实根时，余下两个组成一对非实共轭根，因此共轭在五个根上是一个换位。',
      'Complex conjugation fixes real roots. With three real roots among five distinct roots, it interchanges the only nonreal pair and acts as a transposition.'],
    ['primeDegreeCycle', '不可约性使群在五个根上传递，故 5 整除群阶。Cauchy 定理给出五阶元素；重新编号后它是 x↦x+1。',
      'Irreducibility makes the action on five roots transitive. Five divides the group order, so Cauchy gives a five-cycle, labeled x↦x+1.'],
    ['radicals', '特征零的根式判据。多项式可用根式解，当且仅当其分裂域的伽罗瓦群可解。可解表示导列最终为平凡群。',
      'In characteristic zero a polynomial is solvable by radicals exactly when the Galois group of its splitting field is solvable, meaning its derived series reaches the trivial group.'],
  ],
  PIDFactorizationTheorem: [
    ['', '主理想整环是唯一分解整环。每个非零非单位都有有限不可约分解，任意两份分解只差因子次序和相伴元。',
      'A PID is a UFD. Every nonzero nonunit has a finite irreducible factorization, unique up to permutation and multiplication of factors by units.'],
  ],
  HilbertBasisTheorem: [
    ['', 'Hilbert 基定理。若交换含幺环 R 诺特，则一元多项式环 R[X] 诺特。有限次重复可处理任意有限多个变量。',
      'Hilbert’s basis theorem. If the commutative unital ring R is Noetherian, then R[X] is Noetherian. Iterate for any finite number of variables.'],
  ],
  NakayamaAt: [
    ['', 'Nakayama 引理。设 (R,m) 为局部环，M 为有限生成 R 模。若 mM=M，则 M=0。取最短生成表，最后一项可写为各项的 m 系数线性组合。移项后它的系数 1−a 是单位，于是可删去最后一项。对 M/N 应用即可提升生成元。',
      'Nakayama’s lemma. For a finitely generated module M over a local ring (R,m), mM=M implies M=0. In a shortest generating list, express the last vector using coefficients in m. Its coefficient after rearranging is a unit 1−a, so the last generator could be removed. Apply the lemma to M/N to lift generators.'],
  ],
};

export function givenTheoremCards(level) {
  const result = [];
  for (const row of level.context) {
    const binder = /^(\w+)\s*:\s*(\w+)\b/u.exec(row);
    if (!binder || !Object.hasOwn(cards, binder[2])) continue;
    const [, variable, type] = binder;
    // Use the exact definition used by Lean, including all its hypotheses.
    const definition = level.prelude.match(new RegExp('^(def|structure) ' + type + '\\b[^\\n]*(?:\\n[ \\t]+[^\\n]+)*', 'mu'));
    if (!definition) throw new Error('Missing theorem-card statement for ' + type + ' in ' + level.id);
    for (const [field, zh, en] of cards[type]) {
      const name = field ? variable + '.' + field : variable;
      // Collections bundle several rules. Show the projections offered in this lesson.
      if (field && !level.blocks.some(block => block.args?.some(arg => arg.includes(name)))) continue;
      result.push({id:level.id + '/given/' + name, name, localHypothesis:variable, revisit:level.id,
        signature:name + '\n' + definition[0], source:definition[1] + ' ' + type,
        meaning:{zh,en}});
    }
  }
  return result;
}
