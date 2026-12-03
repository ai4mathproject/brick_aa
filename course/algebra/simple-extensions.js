import {extensionWorld,exercise,factsOf} from './extension-world.js';
import {projectionLesson} from './prime-ideals.js';
import {domainWorld} from './rings.js';
import {fractionWorld} from './fractions.js';
import {unitLaws} from './ring-laws.js';
import {coreRingBridge,fractionPairs,fractionArithmetic} from './fraction-theory.js';
import {isoConstructor} from './factor-ring-theory.js';
import {idealDefinitions} from './prime-ideal-theory.js';
import {equipCoreRing,coefficientProducts,coefficientRing} from './coefficient-rings.js';
import {divisionAlgorithms} from './polynomial-theory.js';
import {polynomialCoordinates} from './module-theory.js';
import {irrationalityTools,buildField,quadraticAlgebra,quadraticQuotient,quadraticInjection} from './quadratic-theory.js';
import {minimalPolynomialTools,fieldModels,leastPolynomialDegree,polynomialPrincipalIdeals,algebraicInverses,minimalExistence} from './minimal-polynomial-theory.js';

export const fieldPrelude=[projectionLesson.prelude,unitLaws,coreRingBridge,equipCoreRing,buildField,quadraticAlgebra].join('\n\n');
const polynomials=[divisionAlgorithms,coefficientProducts,polynomialCoordinates,coefficientRing,idealDefinitions,isoConstructor,quadraticQuotient,quadraticInjection,minimalPolynomialTools,leastPolynomialDegree,minimalExistence].join('\n\n');
const ev='{K E : Type} [Field K] [Field E] {incl : RingEmbedding K E} {a : E} (ev : Evaluation K E incl a)';
export const extensionWorldOne=extensionWorld({
  key:'simple-extensions',title:['添根、单扩张与极小多项式','Adjoining roots and minimal polynomials'],
  description:['把域嵌入更大的域，用代入的核刻画极小多项式，构造有理数添平方根的模型。','Embed a field in a larger one, find the kernel of evaluation, and construct the rational square-root extension.'],
  position:[90,19],requires:['fractions','vector-spaces','irreducible'],prelude:fieldPrelude,uses:factsOf(domainWorld,'domainLeftInjective'),lessons:[
    exercise(['为什么可以把原来的域看成子域？','域扩张使用保幺的域同态，把每个原元素识别为它的像。如果非零 x 的像是零，将 x 与它在源域中的逆元相乘会怎样？','对 x·x⁻¹ 用保持乘法的公式，左边是 1 的像。','域到域的保幺同态核为零，因而单射。扩张中可以将原域视为一个子域。'],
      ['Why can the base field be viewed as a subfield?','Field extensions use unital maps and identify old elements with their images. If a nonzero x had zero image, what would happen to the product with its inverse in the source?','Apply preservation of multiplication to x·x⁻¹, whose image is one.','A unital field map has zero kernel and is injective, allowing the base field to be viewed as a subfield.'],
      {name:'nonzeroFieldKernel',binders:'{K E : Type} [Field K] [Field E] (f : RingMap K E) (one : f.toFun 1=1) (x : K) (zero : f.toFun x=0)',goal:'x=0',
        steps:['apply Classical.byContradiction','intro nz','have eq := f.map_mul x x⁻¹','rw [Field.mul_inv_cancel nz, one, zero, Semiring.zero_mul] at eq','exact Field.zero_ne_one eq.symm'],invalid:['exact zero']}),
    exercise(['有理数里真的没有 √2 吗？','将有理数 x 写成既约分数 n/d。若 x²=2，便有 n²=2d²；奇数的平方是奇数，所以先 n 为偶数，再 d 为偶数。用最简分数的互素条件得到矛盾。','把分子和分母的公因子 2 送入它们的最大公因数，再用既约性。','必须扩大有理数域才能添入平方为 2 的元素。'],
      ['Is √2 already rational?','Write a rational x as a reduced fraction n/d. If x²=2 then n²=2d². A square of an odd integer is odd, forcing n and then d to be even. Finish with coprimality.','Put the common divisor 2 into the gcd and use the reduced-fraction property.','A square root of 2 requires an extension of the rationals.'],
      {extend:irrationalityTools+'\n\ntheorem twoNotDivideOneNat : ¬(2:Nat)∣1 := by decide',name:'sqrtTwoNotRational',binders:'(x : Rat)',goal:'x*x≠2',
        steps:['intro root','obtain ⟨a, b⟩ := reducedParity (rationalSquareTwoPair x root)','have numerator : (2:Nat) ∣ x.num.natAbs := Int.natAbs_dvd_natAbs.mpr a','have denominator := Int.natCast_dvd_natCast.mp b','have divides := Nat.dvd_gcd numerator denominator','rw [x.reduced.gcd_eq_one] at divides','exact twoNotDivideOneNat divides'],invalid:['intro h\nexact h']}),
    exercise(['添根以后怎样乘？','用一对有理数 (a,b) 表示 a+bα，规定 α²=2。选出 (1+α)(3−α) 的两个坐标。运算规则由分配律决定。','展开得 3−α+3α−α²，用关系替换最后一项。','只要出现 α² 就可换成 2，因此两个坐标足够。一般模型 Quad K s t 满足 α²=s+tα。'],
      ['How do elements multiply after adjoining a root?','Represent a+bα by a pair of rationals and impose α²=2. Choose the two coordinates of (1+α)(3−α), using distributivity.','Expand and replace the final α² by 2.','Every occurrence of α² can be reduced, so two coordinates suffice. More generally Quad K s t imposes α²=s+tα.'],
      {prelude:'theorem twoRadicalsProduct : Quad.times (⟨1,1⟩ : Quad Rat 2 0) ⟨3,-1⟩=⟨1,2⟩ := by apply Quad.ext <;> simp only [Quad.times] <;> grind',
        goal:'∃ a b : Rat, Quad.times (⟨1,1⟩ : Quad Rat 2 0) ⟨3,-1⟩=⟨a,b⟩',steps:['use 1','use 2','exact twoRadicalsProduct'],invalid:['use 5\nuse 2\nexact twoRadicalsProduct']}),
    exercise(['分母为何可以有理化？','在二次扩张中，x 乘其共轭得到基域中的范数。若 x≠0 而范数为零，从两坐标可以构造基域内原二次方程的一个根。用有理数里没有 √2 排除这种可能。','normNonzero 要求二次方程在基域没有根。对于 t=0，根条件化为 z²=2。','非零范数可逆，除以它再乘共轭就得 x 的逆元。这个坐标模型因此确实是域。'],
      ['Why does rationalizing a denominator work?','In a quadratic extension x times its conjugate is its norm in the base field. If a nonzero x had zero norm its coordinates would produce a base-field root. Exclude this over the rationals.','normNonzero requires a rootless quadratic. With t=0 the root equation reduces to z²=2.','Dividing the conjugate by the nonzero norm gives a multiplicative inverse, so the coordinate model is a field.'],
      {binders:'(x : Quad Rat 2 0) (nz : x≠0)',goal:'Quad.norm x≠0',steps:['apply Quad.normNonzero _ x nz','intro z','rw [Semiring.zero_mul, Semiring.add_zero]','exact sqrtTwoNotRational z'],invalid:['exact nz']}),
    exercise(['从代数元找首一关系','域元素 a 代数，指有非零的基域多项式在 a 处取零。Evaluation 是保加乘、在常数上等于嵌入且把 X 送到 a 的代入映射。取最低次数的消失多项式并除以首项系数。由这个已证构造提取一个首一关系。'],
      ['Find a monic relation for an algebraic element','An element a is algebraic when a nonzero base-field polynomial vanishes at a. Evaluation preserves the two operations, agrees on constants, and sends X to a. A least-degree vanishing polynomial can be scaled to be monic. Extract that monic relation.'],
      {extend:polynomials,binders:ev+' (alg : AlgebraicAt ev)',goal:'∃ m : Polynomial K, ∃ d, m.coeff d=1 ∧ Vanishing ev m',
        hint:['chooseMinimal 用次数最小原则与首项系数的逆元完成构造。取出多项式、次数和性质。','Use chooseMinimal, proved by least degree and scaling the leading coefficient. Unpack its polynomial, degree and properties.'],
        takeaway:['首一且次数最小的消失关系称为极小多项式。低于这个次数的消失多项式只能为零。','The monic least-degree vanishing relation is the minimal polynomial. A lower-degree vanishing polynomial must be zero.'],
        steps:['obtain ⟨m, d, least⟩ := chooseMinimal ev alg','use m','use d','constructor','exact least.monic','exact least.vanishes'],invalid:['use Coefficients.constant 1\nuse 0\nconstructor\nrfl']}),
    exercise(['从消失关系取出一个因子','设 f(a)=0。将 f 除以极小多项式 m。余式也在 a 处消失，且次数低于 m。给出 f 是 m 的倍数的商。','先从除法取出 q 和 r，再用极小性证明 r 为零。','每条消失关系都是极小多项式的一个倍数。'],
      ['Extract a multiple from a vanishing relation','Divide a vanishing f by the minimal polynomial m. Its remainder also vanishes and has degree below m. Give a quotient witnessing divisibility.','Take q and r from division, then apply minimality to r.','Every vanishing relation is a multiple of the minimal polynomial.'],
      {name:'vanishingMultiple',binders:ev+' (m : Polynomial K) (d : Nat) (minimal : MinimalAt ev m d) (f : Polynomial K) (zeroF : Vanishing ev f)',goal:'(principalIdeal m).mem f',
        steps:['obtain ⟨q, r, small, split⟩ := divideFormal f m d minimal.bounded (minimalLead minimal)','have zero := minimal.least r small (vanishRemainder ev split minimal.vanishes zeroF)','use q','rw [split, zero, ringAddZero]'],invalid:['use f\nrfl']}),
    exercise(['代入同态的核由什么生成？','若 f(a)=0，将 f 除以极小多项式 m。由于 m(a)=0，余式也在 a 处消失。由最小次数，余式只能为零。反方向验证 m 的每个倍数都在核中。'],
      ['Which polynomial generates the evaluation kernel?','Divide a vanishing polynomial f by the minimal polynomial m. Since m(a)=0 the remainder also vanishes. Minimal degree forces it to be zero. Conversely every multiple of m belongs to the kernel.'],
      {name:'minimalDivides',binders:ev+' (m : Polynomial K) (d : Nat) (minimal : MinimalAt ev m d) (f : Polynomial K)',goal:'Vanishing ev f ↔ (principalIdeal m).mem f',
        hint:['用 divideFormal 提取商与余式。minimal.least 需要次数上界和余式在 a 处为零两份证据。','Unpack quotient and remainder using divideFormal. For minimal.least provide both the bound and vanishing.'],
        takeaway:['代入的核是主理想 (m)，所以多项式的所有关系都由这一条首一关系产生。','The evaluation kernel is the principal ideal (m), so one monic relation generates all polynomial relations.'],
        steps:['constructor','exact vanishingMultiple ev m d minimal f','rintro ⟨q, eq⟩','change ev.toFun f=0','have hm := minimal.vanishes','change ev.toFun m=0 at hm','rw [eq, ev.map_mul, hm, Semiring.mul_zero]'],invalid:['constructor\nintro h\nuse f\nrfl']}),
    exercise(['代数元生成的子环已经是域','K[a] 的元素是 f(a)。对 f(a)≠0，理想 (m,f) 含 1，由此存在多项式 r 满足 r(a)f(a)=1。利用域中逆元唯一性，找一个多项式表示 f(a) 的逆元。','从代数性取出极小多项式，再用 polynomialValueInverse 提取 Bézout 系数。','K[a] 对非零元素取逆仍封闭，故 K[a]=K(a)。商 K[X]/(m) 与这个域同构。'],
      ['The ring generated by an algebraic element is a field','Elements of K[a] are polynomial values f(a). For f(a)≠0 the ideal (m,f) contains 1, yielding r(a)f(a)=1. Use uniqueness of inverses to express the inverse as a polynomial value.','Extract the minimal polynomial, then use polynomialValueInverse for the Bézout coefficient.','K[a] contains inverses of all its nonzero elements, so K[a]=K(a). Its presentation is the quotient K[X]/(m).'],
      {extend:polynomialPrincipalIdeals+'\n\n'+algebraicInverses,binders:ev+' (alg : AlgebraicAt ev) (f : Polynomial K) (nz : ev.toFun f≠0)',goal:'∃ r : Polynomial K, ev.toFun r=(ev.toFun f)⁻¹',
        steps:['obtain ⟨m, d, least⟩ := chooseMinimal ev alg','obtain ⟨r, inverse⟩ := polynomialValueInverse ev m d least f nz','use r','exact Field.eq_inv_of_mul_eq_one inverse'],invalid:['use f\nrfl']}),
    exercise(['从余式抄下两个坐标','给定一个代表多项式 f，将它除以首一二次多项式 X²−tX−s。找到与 f 同余的坐标对。','选择余式的常数项和一次项。用商见证多项式之差属于生成理想。','一个次数低于二的余式完全由两个系数确定。'],
      ['Read two coordinates from a remainder','Divide a representative f by the monic quadratic X²−tX−s. Choose a coordinate pair congruent to f.','Take the constant and linear coefficients of the remainder. Its quotient witnesses congruence.','Two coefficients determine a remainder of degree less than two.'],
      {name:'coordinatesOfRepresentative',binders:'{K : Type} [Field K] (s t : K) (f : Polynomial K)',goal:'∃ x : Quad K s t, Congruent (quadraticModulus s t) f (linearRepresentative x)',
        steps:['obtain ⟨n, hf⟩ := f.finite','obtain ⟨p, r, fp, small, eq⟩ := longDivision _ 2 (quadraticBound s t) (Ne.symm Field.zero_ne_one) n f.coeff hf','use ⟨r 0, r 1⟩','use ⟨p, fp⟩','intro j','rw [readLinearCoordinates s t r small]','exact eq j'],invalid:['use ⟨0,0⟩\nuse f\nintro j\nrfl']}),
    exercise(['每个商类都能写成 a+bα','g=X²−tX−s 首一且次数为二。对任意模 (g) 的类，给出余式的两个系数。这里直接在多项式环的理想商中工作，故加法和乘法都已经良定义。'],
      ['Write every residue as a+bα','The monic divisor g=X²−tX−s has degree two. Choose the two coefficients of the remainder representing an arbitrary residue. This is the ideal quotient of an actual polynomial ring, with both operations already well defined.'],
      {name:'twoCoordinateSurjection',binders:'{K : Type} [Field K] (s t : K)',goal:'Function.Surjective (sendCoordinates (s:=s) (t:=t)).toFun',
        hint:['取代表 f，做长除法，将 rem 0 和 rem 1 作为两个坐标，再用商证明同余。','Divide a representative by g, choose rem 0 and rem 1 as coordinates, and use the quotient to certify congruence.'],
        takeaway:['每个类都有一次以下的代表。两份这样的代表相等由余式唯一性保证。','Every class has a representative of degree below two. Uniqueness is exactly uniqueness of the remainder.'],
        steps:['intro q','apply fromRepresentatives (principalIdeal (quadraticModulus s t)) q','intro f','obtain ⟨x, same⟩ := coordinatesOfRepresentative s t f','use x','symm','apply Quotient.sound','exact (principalCongruent _ _ _).mpr same'],invalid:['intro q\nuse ⟨0,0⟩\nrfl']}),
    exercise(['识别 Q[X]/(X²−2)','sendCoordinates 把 a+b√2 送到 [a+bX]，保持加法与乘法。在域 Q(√2) 中每一个元素有唯一的两个有理坐标。用双射性组装环同构，再将它反向。','先取 s=2、t=0。asRingIso 使用单射性与满射性，inverseIso 给出逆同构。','Q[X]/(X²−2) 与 Q(√2) 同构。算术在唯一的余式 a+bX 上进行。'],
      ['Identify Q[X]/(X²−2)','sendCoordinates takes a+b√2 to [a+bX] and respects both operations. Elements of Q(√2) have unique rational coordinates. Package bijectivity and reverse the resulting ring isomorphism.','Set s=2 and t=0. Use the injectivity and surjectivity proofs with asRingIso, then reverse the isomorphism.','Q[X]/(X²−2) is isomorphic to Q(√2). Arithmetic uses the unique remainder a+bX.'],
      {extend:fieldModels,goal:'Nonempty (RingIso (QuadraticQuotient (2:Rat) 0) (Quad Rat 2 0))',
        steps:['apply inverseIso','exact asRingIso sendCoordinates (twoCoordinateInjection 2 0) (twoCoordinateSurjection 2 0)'],invalid:['exact twoCoordinateInjection (2:Rat) 0']}),
    exercise(['用同一种构造得到复数','在有序域里平方非负，故 X²+1 没有根。取 s=−1、t=0，在二次坐标域里添入 i。验证存在一个元素，其平方是基域中 −1 的像。以实数为基域时就是复数。','用 Quad.gen 选择新根，关系式里的 t 项为零。','复共轭把 a+bi 送到 a−bi，范数为 a²+b²。该构造也可用于其他有序域。'],
      ['Construct the complex numbers in the same way','Squares in an ordered field are nonnegative, so X²+1 has no root there. Adjoin i with s=−1 and t=0. Choose an element whose square is the image of −1. Over the real numbers this construction gives the complex numbers.','Choose the generator. The defining relation has zero linear coefficient.','Complex conjugation sends a+bi to a−bi, with norm a²+b². The same construction works over any ordered field.'],
      {prelude:'theorem imaginarySquare {K : Type} [Field K] : Quad.gen (-1:K) 0 * Quad.gen (-1:K) 0 = Quad.scalar (-1:K) := by change Quad.times (Quad.gen (-1:K) 0) (Quad.gen (-1:K) 0)=Quad.scalar (-1:K); apply Quad.ext <;> simp only [Quad.gen,Quad.times,Quad.scalar] <;> grind',
        binders:'{K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]',goal:'Quad.NoRoot (-1:K) 0 ∧ ∃ i : Quad K (-1) 0, i*i=Quad.scalar (-1)',
        steps:['constructor','exact orderedMinusOneNonsquare','use Quad.gen (-1:K) 0','exact imaginarySquare'],invalid:['constructor\nexact orderedMinusOneNonsquare\nuse Quad.scalar (0:K)\nrfl']}),
    exercise(['与添代数元不同的 t','K(t) 是多项式整环 K[X] 的分式域，t 是 X/1。把 f 代入 t 就是将 f 作为分母为 1 的分式嵌入。证明任何非零多项式都不会在 t 处消失。'],
      ['A transcendental generator','K(t) is the fraction field of K[X], with t=X/1. Evaluation at t sends f to its embedded fraction f/1. Show that no nonzero polynomial vanishes there.'],
      {prelude:[fractionPairs,...factsOf(fractionWorld,'fractionTrans').map(f=>f.source),fractionArithmetic,
          'instance polynomialCore {K : Type} [Field K] : CommRing (Polynomial K) := equipCoreRing _ Coefficients.polyComm',
          'instance rationalFunctionDomain {K : Type} [Field K] : @DomainLaws (Polynomial K) (bridgeRing _) (bridgeOne _) where\n  distinct := (polynomialDomain K).distinct\n  mul_comm := polyComm\n  product_zero := (polynomialDomain K).product_zero'].join('\n\n'),
        binders:'{K : Type} [Field K] (f : Polynomial K) (nonzero : f≠0)',goal:'(embedFraction (D:=Polynomial K)).toFun f≠0',
        hint:['若 f/1=0，用嵌入保持零与单射性推出 f=0。','If f/1=0, use preservation of zero and injectivity to force f=0.'],
        takeaway:['这个 t 是超越元。K[t] 只含多项式；K(t) 还允许所有非零多项式作为分母。','This t is transcendental. K[t] consists of polynomials, while K(t) permits every nonzero polynomial as a denominator.'],
        steps:['intro vanishes','apply nonzero','apply (embedFraction (D:=Polynomial K)).injective','exact vanishes.trans (ringMapZero (embedFraction (D:=Polynomial K)).toRingMap).symm'],invalid:['exact nonzero']}),
  ],
});
