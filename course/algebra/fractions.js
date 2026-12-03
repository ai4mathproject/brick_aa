import {extensionWorld,exercise,factsOf} from './extension-world.js';
import {ringLaws,unitLaws} from './ring-laws.js';
import {ringMapping} from './ring-mapping-theory.js';
import {elementaryRingFacts,domainWorld} from './rings.js';
import {ringMapsWorld} from './ring-maps.js';
import {coreRingBridge,fractionPairs,fractionArithmetic,valueTools,rationalRealization} from './fraction-theory.js';

const base='{D : Type} [CommRing D] [DomainLaws D]';
const embedding=base+' {K : Type} [Field K] (f : RingEmbedding D K)';
export const fractionWorld=extensionWorld({
  key:'fractions',title:['分式域与唯一延拓','Fraction fields and unique extension'],
  description:['把非零分母组成等价类，构造分式域，证明整环嵌入域后怎样唯一延拓。','Build a field from pairs with nonzero denominator and extend embeddings of the original domain uniquely.'],
  position:[395,16],requires:['domain','ringmaps'],prelude:[ringLaws,unitLaws,ringMapping].join('\n\n'),
  uses:[...elementaryRingFacts,...factsOf(domainWorld,'domainLeftInjective'),...factsOf(ringMapsWorld,'ringMapZero')],
  afterUses:coreRingBridge+'\n\n'+fractionPairs,lessons:[
    exercise(['两个分母何时表示同一个数？','在整环中用 (a,s) 表示形式分数 a/s，要求 s≠0。分数相等的规则是 at=bs。给 2/3 找一个分母大于 3 的等价整数代表。','取一个非零倍数，同时放大分子和分母。','同一个分数往往有许多代表。对代表定义的运算必须尊重交叉相乘的等价关系。'],
      ['When do two pairs represent one fraction?','In a domain (a,s) represents a formal fraction with s≠0. The test a/s=b/t is at=bs. Give an integer representative of 2/3 whose denominator is larger than 3.','Multiply numerator and denominator by the same nonzero integer.','Fractions have many representatives. Operations must respect equality by cross multiplication.'],
      {goal:'∃ n d : Int, 3<d ∧ 2*d=n*3',steps:['use 4','use 6','decide'],invalid:['use 2\nuse 6\ndecide']}),
    exercise(['用整环的消去律证明传递性','从 p=q 与 q=r 的两个交叉乘积等式都能得到乘上中间分母的关系。证明 p=r，这里为什么一定要规定 q 的分母非零？','用 domainLeftInjective 消去 q.den。crossChain 将两条已知等式分别乘上外侧分母。','传递性依赖非零分母可消去。在有零因子的环里，局部化需要更一般的相等规则。'],
      ['Prove transitivity by cancellation','Two cross-product equations for p=q and q=r yield a common middle denominator. Cancel it to show p=r. Where is nonvanishing used?','Use domainLeftInjective with q.den. The crossChain identity multiplies the two equations by the outside denominators.','Transitivity uses cancellation of nonzero denominators. Localization of rings with zero divisors will require a more general equality rule.'],
      {name:'fractionTrans',binders:base+' {p q r : FractionPair D} (left : SameFraction p q) (right : SameFraction q r)',goal:'SameFraction p r',
        steps:['apply domainLeftInjective q.den q.nonzero','exact crossChain left right'],invalid:['exact left']}),
    exercise(['把两个不同的分母相加','用整数对表示 1/2 和 1/3。addPairs 把第一个分子乘第二个分母，把第二个分子乘第一个分母。选出和的分子分母，核对交叉乘积。','通分后相加。可以填写未约分但等价的答案。','分母相乘仍非零。已验证的 sameAddition 与 sameTimes 让这两种运算在等价类上良定义。'],
      ['Add fractions with different denominators','Use integer pairs for 1/2 and 1/3. The sum multiplies each numerator by the other denominator. Choose a numerator and denominator and check the cross product.','Use a common denominator. Equivalent unreduced answers are accepted.','The denominator product remains nonzero. The checked lemmas sameAddition and sameTimes descend the operations to classes.'],
      {extend:fractionArithmetic,goal:'∃ a b : Int, b≠0 ∧ (1*3+1*2)*b=a*(2*3)',steps:['use 5','use 6','decide'],alternatives:[{title:['不约分的表示','An unreduced representative'],note:['同时将分子和分母乘二，交叉乘积等式仍成立。','Doubling numerator and denominator preserves the cross product.'],steps:['use 10','use 12','decide']}],invalid:['use 2\nuse 5\ndecide']}),
    exercise(['非零分数的乘法逆元','有限整环的逆元来自一个原像；分式域有另一种直接构造。先取一个代表，由分数非零推出分子非零。这时可以怎样交换分子分母？','用 fracZeroIff 检验分子，再把 swapFraction 产生的代表变成商中的一个类。','乘法交换且 1≠0，每个非零元素都有逆元，所以这些分数构成域 Frac(D)。'],
      ['Invert a nonzero fraction','Here an inverse has a direct construction. Choose a representative of a nonzero fraction and prove its numerator is nonzero. How can the numerator and denominator now be exchanged?','Use fracZeroIff and form the quotient class of the swapped representative.','Multiplication commutes, 1≠0, and every nonzero element is invertible. The fractions form the field Frac(D).'],
      {name:'nonzeroFractionUnit',binders:base+' (x : Fractions D)',goal:'x≠0 → TwoSidedUnit x',
        steps:['apply fractionCases x','intro p nonzero','have nz := fun h => nonzero ((fracZeroIff p).mpr h)','use fraction (swapFraction p nz)','constructor','exact multiplySwap p nz','rw [fracComm (fraction (swapFraction p nz)) (fraction p)]','exact multiplySwap p nz'],invalid:['intro h\nuse x\nconstructor\nrfl']}),
    exercise(['为什么必须是单射？','想把整环嵌入某个域 K 后再对分式取值。若非零分母在 K 中变成零，就不能取逆。用嵌入的单射性证明这个问题不会发生。','f(0)=0。若 f(den)=0，先把它写成 f(den)=f(0)，再用单射性。','整环到域的保幺单射把所有合法分母送到单位。'],
      ['Why require an embedding?','To evaluate a fraction in another field K, the denominator must still be nonzero there. Rule out a zero image using injectivity.','Since f(0)=0, an equation f(den)=0 gives equal images of den and zero.','A unital embedding of the domain into a field takes every valid denominator to a unit.'],
      {name:'denominatorNonzero',binders:embedding+' (p : FractionPair D)',goal:'f.toFun p.den≠0',
        steps:['intro eq','apply p.nonzero','apply f.injective','exact eq.trans (ringMapZero f.toRingMap).symm'],invalid:['exact p.nonzero']}),
    exercise(['延拓怎样作用在原来的元素上？','延拓把 a/s 送到 f(a)f(s)⁻¹。原来的元素 a 表为 a/1。利用保幺条件验证新映射在 D 上与旧映射一致。','把目标写成分母为 1 时的公式，再求 1 的逆元。','给出的分式公式确实延伸了原环映射。它与代表无关，而且保持加乘。'],
      ['Evaluate the extension on the original ring','The extension sends a/s to f(a)f(s)⁻¹. The original a is represented by a/1. Verify agreement using preservation of one.','Write the formula with denominator one, then take the inverse of one.','The formula extends the original ring map, independently of representatives, and preserves both operations.'],
      {extend:valueTools,binders:embedding+' (a : D)',goal:'(extensionToField f).toFun (embedFraction.toFun a)=f.toFun a',
        steps:['change f.toFun a * (f.toFun 1)⁻¹=f.toFun a','rw [f.map_one, Field.inv_one, Semiring.mul_one]'],invalid:['exact f.map_one']}),
    exercise(['为何只有这一种延拓？','设另一个环同态 g 在 D 上也与 f 相同。对分式代表 p，在分式域中有 (a/s)·s=a。把这个等式送入 K，并消去哪个非零因子？','消去 f(s)。把 g(分数·s) 中的乘法展开，再使用 g 和 f 在原环上一致。','一旦确定了 D 中每个元素的像，分式的像就被分子、分母和乘法唯一决定。'],
      ['Why is the extension unique?','Suppose another ring map g also agrees with f on D. Inside the fraction field (a/s)·s=a. Send this equation into K. Which nonzero factor can you cancel?','Cancel f(s). Expand preservation of multiplication and substitute agreement on D.','Once the image of D is specified, the image of each fraction is forced by multiplication.'],
      {name:'extensionUnique',binders:embedding+' (g : RingMap (Fractions D) K) (agrees : ∀ a, g.toFun (embedFraction.toFun a)=f.toFun a) (x : Fractions D)',
        goal:'g.toFun x=(extensionToField f).toFun x',steps:['apply fractionCases x','intro p','apply cancelFieldRight (denominatorNonzero f p)','have eq := congrArg g.toFun (clearFraction p)','rw [g.map_mul, agrees, agrees] at eq','exact eq.trans (valueClears f p).symm'],invalid:['exact agrees x']}),
    exercise(['分式域的泛性质','给定 D 到域 K 的嵌入。选出本文构造的环同态，证明它延拓旧映射，并证明任何其他延拓逐点等于它。','合取的第一项是存在的映射满足什么，第二项是它如何唯一。','每个保幺嵌入 D→K 唯一延拓为 Frac(D)→K。这也刻画了分式域在同构意义下的唯一性。'],
      ['The universal property of a fraction field','Choose the extension of D→K and prove both its agreement on D and its pointwise uniqueness among extensions.','The first conjunct asks for agreement and the second compares every competing map.','Every unital embedding D→K extends uniquely to Frac(D)→K. This characterizes the fraction field up to isomorphism.'],
      {name:'fractionUniversal',binders:embedding,goal:'∃ h : RingMap (Fractions D) K, (∀ a, h.toFun (embedFraction.toFun a)=f.toFun a) ∧ ∀ g : RingMap (Fractions D) K, (∀ a, g.toFun (embedFraction.toFun a)=f.toFun a) → ∀ x, g.toFun x=h.toFun x',
        steps:['use extensionToField f','constructor','exact extensionAgrees f','intro g agrees x','exact extensionUnique f g agrees x'],invalid:['use extensionToField f\nconstructor\nexact extensionAgrees f']}),
    exercise(['每个有理数都被这个构造找到','Lean 的有理数 r 自带整数分子 r.num 和正分母 r.den。从它们构造整数分式，证明整数嵌入的延拓满到整个有理数域。','使用 numeratorDenominator 所提供的代表。','Frac(ℤ) 给出熟悉的有理数。同样，把多项式环 k[t] 的非零多项式当作分母，就得到有理函数域 k(t)。'],
      ['Recover every rational number','A rational r stores its integer numerator and a positive denominator. Use them to construct an integer fraction mapping to r.','Use the representative numeratorDenominator and take its quotient class.','Frac(ℤ) recovers the rationals. Applying the construction to k[t] with nonzero polynomial denominators gives k(t).'],
      {prelude:rationalRealization,goal:'Function.Surjective (extensionToField integerInRationals).toFun',steps:['intro r','use fraction (numeratorDenominator r)','exact recoverRational r'],invalid:['intro r\nuse embedFraction.toFun (0:Int)\nrfl']}),
  ],
});
