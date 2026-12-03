import {extensionWorld,exercise} from './extension-world.js';
import {primeSize} from './theory.js';
import {densePolynomials} from './polynomial-theory.js';
import {factorTools,twoElementField,factorExamples} from './factor-polynomial-theory.js';

const field='{K : Type} [Field K]';
const checks=`theorem smallDegreePositive {n : Nat} (h : n=2 ∨ n=3) : 0<n := by omega
def binaryQuadratic : DenseNonzero (Fin 2) := .next 1 (.next 1 (.constant 1 (by decide)))
theorem oneRatPositive : (0:Rat)<1 := by decide
theorem twoRatPositive : (0:Rat)<2 := by decide
theorem twoNotDivideLead : ¬ (2:Int) ∣ quarticTwo.coeff quarticTwo.degree := by decide
theorem fourNotDivideConstant : ¬ ((2:Int)*2) ∣ quarticTwo.coeff 0 := by decide
def EisensteinCriterion : Prop := ∀ (f : DenseNonzero Int) (p : Nat),
  EisensteinAt p f → Irreducible (toRationalPolynomial f)

def PrimitivePolynomial (f : DenseNonzero Int) : Prop :=
  ∀ d : Nat, (∀ i, (d:Int) ∣ f.coeff i) → d=1

def GaussPrimitiveCriterion : Prop := ∀ f : DenseNonzero Int, PrimitivePolynomial f →
  (Irreducible (toRationalPolynomial f) ↔ Irreducible f)`;

export const irreducibleWorld=extensionWorld({
  key:'irreducible',title:['不可约多项式与判别法','Irreducible polynomials and criteria'],
  description:['用次数识别一次因子，检验无根判据的边界，再选素数使用 Eisenstein 判别法。','Use degree to detect a linear factor, find the limits of the root test, and choose a prime for Eisenstein’s criterion.'],
  position:[240,17],requires:['polynomials'],prelude:[densePolynomials,factorTools,primeSize,factorExamples,twoElementField,checks].join('\n\n'),lessons:[
    exercise(['二、三次的可约多项式为什么有根？','域上正次数的多项式若无法分成两个正次数因子就叫不可约。已给出二次或三次多项式的一个非平凡分解。两个正整数次数的和意味着什么？','由次数和找出一次因子，用 linearHasRoot 取出其根，再代回乘积。','关键是至少一个因子为一次。在系数域中，一次多项式一定有根。'],
      ['Why must a reducible quadratic or cubic have a root?','A positive-degree polynomial over a field is irreducible when it has no factorization into two positive-degree polynomials. A factorization of a quadratic or cubic is given. What follows from its two positive degrees?','Find a linear factor using the degree sum, extract its root and evaluate the product.','At least one factor is linear, and a linear polynomial has a root in the coefficient field.'],
      {name:'factorProducesRoot',binders:field+' {f p q : DenseNonzero K} (factor : Factors f p q) (small : f.degree=2 ∨ f.degree=3) (pos : 0<p.degree) (other : 0<q.degree)',goal:'∃ x, f.eval x=0',
        steps:['rcases oneDegree small (factorDegrees factor) pos other with lin | lin','obtain ⟨a, zero⟩ := linearHasRoot p lin','use a','rw [evaluateFactors factor, zero, Semiring.zero_mul]','obtain ⟨a, zero⟩ := linearHasRoot q lin','use a','rw [evaluateFactors factor, zero, Semiring.mul_zero]'],invalid:['use 0\nrfl']}),
    exercise(['无根判据的正向','已知每一个域元素代入 f 都非零。若 f 可约，上一关会给出什么证据？','假设存在两个正次数因子，把导出的根交给 noRoot。','二、三次多项式在系数域中无根就不可约。'],
      ['From absence of roots to irreducibility','Suppose every evaluation is nonzero. If f had two positive-degree factors, what witness would the preceding result supply?','Assume such a factorization, then apply noRoot to the root it produces.','A rootless quadratic or cubic over a field is irreducible.'],
      {name:'rootlessLowIrreducible',binders:field+' (f : DenseNonzero K) (small : f.degree=2 ∨ f.degree=3) (noRoot : ∀ x, f.eval x≠0)',goal:'Irreducible f',
        steps:['constructor','exact smallDegreePositive small','rintro ⟨p, q, hp, hq, factor⟩','obtain ⟨a, zero⟩ := factorProducesRoot factor small hp hq','exact noRoot a zero'],invalid:['constructor\nexact smallDegreePositive small']}),
    exercise(['找到根如何推翻不可约？','次数至少为二的 f 如果在 a 处为零，综合除法给出 X−a 与一个低一次的商。交出这两个正次数因子来反驳不可约。','区分常数和正次数的霍纳形式。商的次数由 syntheticDegree 给出。','反方向适用于所有次数至少为二的不可约多项式。与前两关合起来就是二、三次的无根判据。'],
      ['How does a root disprove irreducibility?','A root a of a polynomial of degree at least two yields X−a and a quotient of degree one lower. Supply these two positive-degree factors to contradict irreducibility.','Split the Horner form into constant and positive degree. Use syntheticDegree for the quotient.','This direction works in every degree at least two. Together the results give the quadratic and cubic root test.'],
      {name:'irreducibleHasNoRoot',binders:field+' (f : DenseNonzero K) (degree : 2≤f.degree) (irr : Irreducible f) (a : K)',goal:'f.eval a≠0',
        steps:['intro root','cases f','exact Nat.not_succ_le_zero 1 degree','rename_i c p','apply irr.2','use linear a','use p.synthetic a','constructor','exact Nat.zero_lt_succ 0','constructor','rw [DenseNonzero.syntheticDegree]','exact Nat.le_of_succ_le_succ degree','exact factorFromRoot p c a root'],invalid:['intro root\nexact irr.2 root']}),
    exercise(['为四元域选模多项式','𝔽₂ 只有 0 和 1。在这两个点核对 X²+X+1 的取值，再由它的次数证明不可约。这是以后构造四元域所需的多项式。','先选无根判据。确定次数是二，再核算所有可能的根。','𝔽₂[X] 中的 X²+X+1 不可约。'],
      ['Choose a modulus for four elements','Test X²+X+1 at 0 and 1, the two elements of 𝔽₂. Use its degree to prove irreducibility. This polynomial will construct the four-element field.','Choose the low-degree root test. Establish degree two before testing the possible roots.','X²+X+1 is irreducible in 𝔽₂[X].'],
      {name:'binaryIrreducible',goal:'Irreducible binaryQuadratic',steps:['apply rootlessLowIrreducible','left','rfl','decide'],invalid:['apply rootlessLowIrreducible\nright\nrfl']}),
    exercise(['给四次反例找到两个因子','四次多项式 X⁴+3X²+2 没有有理根，并且可约。试着填两个形如 X²+c 的因子。乘回后要逐项相等。','把 X² 暂时看作一个字母，再分解这个二次式。','次数四能分成二加二，两个因子可以都没有根。下一关验证这个反例确实无根。'],
      ['Factor a rootless quartic','The quartic X⁴+3X²+2 is reducible and has no rational root. Supply two factors of the form X²+c. Their product must match coefficientwise.','Temporarily regard X² as one letter and factor the resulting quadratic.','Four can split as two plus two, and both quadratic factors may be rootless. Next verify their lack of roots.'],
      {goal:'∃ a b : Rat, Factors quarticCounterexample (monicQuadratic a) (monicQuadratic b)',steps:['use 1','use 2','exact counterProduct'],invalid:['use 1\nuse 1\nexact counterProduct']}),
    exercise(['验证四次反例没有有理根','若两个因子的积为零，必有一个因子为零。可是对有理数 x，x²+1 与 x²+2 都为正。用零乘积定理排除两种可能。','先在假设中使用逐项分解给出的代入等式。','无根不足以裁定四次多项式的不可约性。'],
      ['Verify the quartic has no rational root','A zero product in the rationals would have a zero factor. Both x²+1 and x²+2 are positive. Exclude both branches.','Rewrite the supposed zero using evaluation of the factorization.','Absence of roots cannot decide irreducibility in degree four.'],
      {binders:'(x : Rat)',goal:'quarticCounterexample.eval x≠0',steps:['intro root','rw [evaluateFactors counterProduct] at root','rcases Field.of_mul_eq_zero root with h | h','exact squarePlusPositive x 1 oneRatPositive h','exact squarePlusPositive x 2 twoRatPositive h'],invalid:['exact oneRatPositive']}),
    exercise(['Gauss 引理怎样改变系数域？','整数多项式本原，指所有系数的正公因子只有 1。这里给出 Gauss 引理的判别形式，本原的正次数整数多项式在有理数上可分解，当且仅当能在整数上分解成正次数因子。用它把一份整数不可约证明带到有理数上。','先给定具体多项式及本原性，再决定取等价式的哪一方向。','Gauss 引理允许先清除分母，再在整数中研究因式。模素数约化判据还需保持原多项式的次数。'],
      ['Change coefficient fields with Gauss’s lemma','An integer polynomial is primitive when its only positive common coefficient divisor is 1. The supplied Gauss criterion says that positive-degree factorizations of a primitive polynomial over the rationals exist exactly when they exist over the integers. Transfer an integer irreducibility result.','Specialize the criterion to the polynomial and its primitivity before choosing a direction.','Gauss’s lemma allows denominators to be cleared. Reduction modulo a prime also has to retain the original degree when testing irreducibility.'],
      {binders:'(gauss : GaussPrimitiveCriterion) (f : DenseNonzero Int) (primitive : PrimitivePolynomial f) (whole : Irreducible f)',goal:'Irreducible (toRationalPolynomial f)',
        steps:['apply (gauss f primitive).mpr','exact whole'],invalid:['exact whole']}),
    exercise(['为什么要排除整除常数两次？','Eisenstein 判别法要求素数 p 整除所有非首项系数，且 p² 不整除常数。若两个假想因子的常数都被 p 整除，它们的积会怎样？','把两个整除式相乘，再把积改写成原多项式的常数。','模 p 时多项式只剩最高项。若有两个正次数因子且首项都保留，约化后的两个因子均为单项式，故两个常数都被 p 整除。'],
      ['Why exclude a second factor of the prime?','Eisenstein requires the prime p to divide all lower coefficients, while p² must not divide the constant. What if the constant coefficients of both proposed factors were divisible by p?','Multiply the divisibility witnesses and identify their product with the original constant.','Reduction keeps only the leading term. In a putative positive-degree factorization whose leading terms survive, both reductions must be monomials, forcing both constants to vanish modulo p.'],
      {binders:'(p a b c : Int) (weak : ¬ p*p ∣ c) (constant : a*b=c) (leftDiv : p ∣ a) (rightDiv : p ∣ b)',goal:'False',
        steps:['apply weak','rw [← constant]','exact Int.mul_dvd_mul leftDiv rightDiv'],invalid:['exact weak leftDiv']}),
    exercise(['为 X⁴−2 选择素数','EisensteinAt p f 包含四个条件。选一个素数，核对首项、所有低次系数与常数项。','首项系数是 1，常数项是 −2。需要 p 整除 −2 且 p² 不整除 −2。','这个素数给出了 X⁴−2 的 Eisenstein 证书。'],
      ['Choose a prime for X⁴−2','EisensteinAt p f has four conditions. Choose a prime and check the leading, lower and constant coefficients.','The leading coefficient is 1 and the constant is −2. The prime must divide −2 while its square must not.','This prime provides an Eisenstein certificate for X⁴−2.'],
      {name:'quarticEisenstein',goal:'∃ p, EisensteinAt p quarticTwo',steps:['use 2','constructor','exact twoPrime','constructor','exact twoNotDivideLead','constructor','exact evenBelow','exact fourNotDivideConstant'],invalid:['use 3\nconstructor\nexact twoPrime']}),
    exercise(['应用 Eisenstein 判别法','本关提供一般的 Eisenstein 判别定理。用上一关亲手建立的证书，推导 X⁴−2 在有理数上不可约。注意定理的结论换到了有理数系数。','从存在证书取出素数及已核对的四项条件。','X⁴−2 在有理数上不可约。添入它的一个根得到四次扩张，稍后可以计算它的分裂域。'],
      ['Apply Eisenstein’s criterion','The general Eisenstein criterion is supplied in this application. Use your certificate to establish irreducibility over the rationals, where the conclusion lives.','Extract the prime and its four verified conditions from the existential certificate.','X⁴−2 is irreducible over the rationals. A root generates a degree-four extension whose splitting field will reappear later.'],
      {binders:'(eisenstein : EisensteinCriterion)',goal:'Irreducible (toRationalPolynomial quarticTwo)',steps:['obtain ⟨p, test⟩ := quarticEisenstein','apply eisenstein quarticTwo p','exact test'],invalid:['exact quarticEisenstein']}),
  ],
});
