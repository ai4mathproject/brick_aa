import {extensionWorld, exercise} from './extension-world.js';
import {densePolynomials, divisionAlgorithms, rootTail} from './polynomial-theory.js';

const field='{K : Type} [Field K]';
const coeff=`def listed {K : Type} [OfNat K 0] (xs : List K) (i : Nat) : K := xs[i]?.getD 0
theorem listBound {K : Type} [OfNat K 0] (xs : List K) : Coefficients.Below (listed xs) xs.length := by
  intro i hi
  simp [listed,List.getElem?_eq_none hi]
def polynomialList {K : Type} [OfNat K 0] (xs : List K) : Coefficients.Polynomial K :=
  ⟨listed xs,xs.length,listBound xs⟩
theorem threeCoefficients (P : Fin 3 → Prop) (c : P 0) (x : P 1) (xx : P 2) : ∀ j, P j
  | ⟨0,_⟩ => c
  | ⟨1,_⟩ => x
  | ⟨2,_⟩ => xx
theorem fourCoefficients (P : Fin 4 → Prop) (c : P 0) (x : P 1) (xx : P 2) (xxx : P 3) :
    ∀ j, P j
  | ⟨0,_⟩ => c
  | ⟨1,_⟩ => x
  | ⟨2,_⟩ => xx
  | ⟨3,_⟩ => xxx`;

export const polynomialWorld=extensionWorld({
  key:'polynomials',title:['多项式、代入与带余除法','Polynomials, evaluation and division'],
  description:['从有限系数表算乘积，选择长除法的首项，用综合除法和归纳证明根数上界。','Multiply finite coefficient lists, choose the first term of a long division, and prove the root bound by synthetic division and induction.'],
  position:[240,16],requires:['modring','factor-ring'],prelude:densePolynomials+'\n\n'+divisionAlgorithms+'\n\n'+coeff,lessons:[
    exercise(['零函数一定来自零多项式吗？','列表按常数项、一次项、二次项顺序给出系数。在二元域中 X²+X 的系数为 [0,1,1]。选一个非零系数的位置，再验证它在域中每个点的值都是零。','系数从位置 0 起算。选好位置后核对两个可能的输入。','形式多项式看系数是否相同。在有限域中，两个不同多项式可以给出相同的函数。'],
      ['Does the zero function determine the zero polynomial?','Lists begin with the constant coefficient. Over the two-element field X²+X has coefficients [0,1,1]. Choose a position with nonzero coefficient, then verify that every evaluation is zero.','Coefficient positions start at zero. Check both field inputs after choosing a position.','Formal polynomials are compared coefficient by coefficient. Distinct polynomials can induce the same function on a finite field.'],
      {goal:'∃ i : Nat, listed ([0,1,1] : List (Fin 2)) i≠0 ∧ ∀ x : Fin 2, listEval [0,1,1] x=0',steps:['use 2','decide'],invalid:['use 0\ndecide']}),
    exercise(['两个表相乘时谁贡献一次项？','乘积的第 j 项系数是所有下标之和为 j 的项乘积之和。为 (1+2X)(3−X) 选择整个系数表，核对从常数到二次的三个系数。','一次项要把常数乘一次和一次乘常数的两项相加。','乘积系数按下标相加进行卷积。两个一次多项式的乘积次数至多为二。'],
      ['Where does the linear coefficient come from?','The j-th coefficient sums products whose indices add to j. Give the three coefficients of (1+2X)(3−X) and check them against convolution.','For the linear term combine constant times linear and linear times constant.','Convolution adds contributions with the same total exponent. Two linear factors give degree at most two.'],
      {goal:'∃ a b c : Int, ∀ j : Fin 3, listed [a,b,c] j.val = Coefficients.product (listed [1,2]) (listed [3,-1]) j.val',steps:['use 3','use 5','use (-2)','apply threeCoefficients','rfl','rfl','rfl'],invalid:['use 3\nuse 6\nuse (-2)\napply threeCoefficients\nrfl\nrfl\nrfl']}),
    exercise(['长除法先消哪一项？','用次数 d 的 g 除次数 n≥d 的 f。要用一项 cXᵏ 乘上 g 消去 f 的首项。选择 k 和 c，让次数和系数同时正确。','指数相减，首项系数相除。Field.inv_mul_cancel 需要 g 的首项非零。','每一步把当前最高次系数消为零。允许除以所有非零系数正是使用域的地方。'],
      ['Cancel the leading term','Divide f of degree n by g of degree d≤n. Choose k and c so that cXᵏg cancels the leading term of f, matching both degree and coefficient.','Subtract exponents and divide leading coefficients. Field.inv_mul_cancel needs the divisor’s leading coefficient to be nonzero.','Every step removes the current top coefficient. Division by a nonzero leading coefficient is where the field is used.'],
      {binders:field+' (d n : Nat) (h : d≤n) (top lead : K) (nz : lead≠0)',goal:'∃ k : Nat, ∃ c : K, k+d=n ∧ c*lead=top',
        steps:['use n-d','use top*lead⁻¹','constructor','exact Nat.sub_add_cancel h','rw [Semiring.mul_assoc, Field.inv_mul_cancel nz, Semiring.mul_one]'],invalid:['use n\nuse top\nconstructor\nrfl']}),
    exercise(['不靠猜测做一次除法','以首一多项式 X²+1 除 2X³+3X+1，商和余式都可以取整数系数。商的形状是 aX，余式至多一次，写成 bX+c。自己选三个系数，用乘法卷积核对等式。','消去 2X³ 后，看一次项还差多少。','商为 2X，余式为 X+1。余式的次数严格小于除式。'],
      ['Carry out a long division','Divide 2X³+3X+1 by the monic polynomial X²+1 using integer coefficients. The quotient is aX and the remainder has the form bX+c. Choose all three coefficients and check the coefficient equation.','After cancelling 2X³, inspect how much of the linear coefficient remains.','The quotient is 2X and the remainder X+1, of strictly smaller degree than the divisor.'],
      {goal:'∃ a b c : Int, ∀ j : Fin 4, listed [1,3,0,2] j.val=Coefficients.product (listed [0,a]) (listed [1,0,1]) j.val + listed [c,b] j.val',
        steps:['use 2','use 1','use 1','apply fourCoefficients','rfl','rfl','rfl','rfl'],invalid:['use 2\nuse 3\nuse 1\napply fourCoefficients\nrfl\nrfl\nrfl\nrfl']}),
    exercise(['一般的带余除法','多项式是一列只有有限项非零的系数。Below f n 表示从第 n 项起全是零。把逐次消去首项的归纳结果 longDivision 用于这个有限系数表，为商和余式都交出多项式。','从 f.finite 取次数上界。商已有有限性证明，余式的上界正是除式的次数 d。','对域上任何非零除式，都存在商与次数较低的余式，使得每一个系数满足被除式=商·除式+余式。'],
      ['Divide any polynomial by a nonzero polynomial','A polynomial is a coefficient sequence with finite support. Below f n means that all coefficients from n onward vanish. Apply longDivision, proved by repeatedly cancelling leading terms, and supply a polynomial quotient and remainder.','Extract a bound from f.finite. The quotient has finite support, and d bounds the remainder.','Division by any nonzero polynomial over a field gives a quotient and a lower-degree remainder, with equality at every coefficient.'],
      {name:'polynomialDivision',binders:field+' (f g : Coefficients.Polynomial K) (d : Nat) (bound : Coefficients.Below g.coeff (d+1)) (lead : g.coeff d≠0)',
        goal:'∃ q r : Coefficients.Polynomial K, Coefficients.Below r.coeff d ∧ ∀ j, f.coeff j=Coefficients.product q.coeff g.coeff j+r.coeff j',
        steps:['obtain ⟨n, upper⟩ := f.finite','obtain ⟨q, r, finiteQ, small, eq⟩ := Coefficients.longDivision g.coeff d bound lead n f.coeff upper','use ⟨q, finiteQ⟩','use ⟨r, d, small⟩','constructor','exact small','exact eq'],invalid:['use f\nuse g\nconstructor\nexact bound']}),
    exercise(['唯一性用到哪个系数？','假设两份商不同。其差的最高非零项在 e，除式的最高非零项在 d。相乘后第 e+d 项只能由这一对最高项贡献。证明该系数非零，解释它为什么不能被次数 <d 的余式抵消。','用 productTop 读出最高项，再对假设为零的乘积应用域的零乘积定理。','两份商的差不可能有非零最高项。因此商相同，再由分解除去相同的乘积，余式也相同。'],
      ['Which coefficient forces uniqueness?','If two quotients differ, suppose their difference has last nonzero coefficient at e. The divisor ends at d. Only the two leading coefficients contribute to position e+d. Prove this coefficient nonzero. Why can no remainder below d cancel it?','Read the top coefficient with productTop and apply the field zero-product law to a supposed zero.','The quotients cannot differ in any top coefficient. Equal quotients then force equal remainders.'],
      {binders:field+' (q g : Nat → K) (e d : Nat) (qe : q e≠0) (gd : g d≠0) (qb : Coefficients.Below q (e+1)) (gb : Coefficients.Below g (d+1))',
        goal:'Coefficients.product q g (e+d)≠0',steps:['rw [Coefficients.productTop q g e d qb gb]','intro zero','rcases Field.of_mul_eq_zero zero with leftZero | rightZero','exact qe leftZero','exact gd rightZero'],invalid:['intro zero\nexact qe zero']}),
    exercise(['代入的余数与因式定理','按霍纳形式写 f=c+Xp。synthetic 是综合除法算出的商；linearDivision 已经逐项证明除以 X−a 的余数为 f(a)。若 a 是根，怎么验证每个系数都等于 (X−a)q 的系数？','选综合除法的商，将给出的根代入系数公式。此处比较系数，因此在有限域上同样成立。','a 是根时 X−a 整除 f。反方向只需在乘积中代入 a，即得 f(a)=0。'],
      ['The remainder and the factor theorem','Write f=c+Xp in Horner form. Synthetic division constructs a quotient, and linearDivision proves coefficientwise that the remainder modulo X−a is f(a). If a is a root, verify every coefficient of the factorization.','Choose the synthetic quotient and substitute the root into the coefficient identity. Coefficientwise equality works over finite fields too.','A root a gives a factor X−a. Evaluating such a factorization at a gives the converse.'],
      {name:'rootGivesLinearFactor',binders:field+' (p : DenseNonzero K) (a c : K) (root : (DenseNonzero.next c p).eval a=0)',
        goal:'∃ q : DenseNonzero K, ∀ i, (DenseNonzero.next c p).coeff i = DenseNonzero.linearProduct a q i',
        steps:['use p.synthetic a','intro i','have eq := DenseNonzero.linearDivision p a c i','simpa only [root, ite_self, Semiring.add_zero] using eq'],invalid:['use p\nintro i\nrfl']}),
    exercise(['剥去一个根后，其余根去了哪里？','已知 a 与 x 是两个不同的根。把 x 代入综合除法的等式。乘积 (x−a)q(x) 为零，哪个因子必须为零？','把 f(a) 与 f(x) 都替换成零，再排除 x−a=0。','每个与 a 不同的根都是商的根。此处用到系数域没有零因子。'],
      ['Where do the other roots go?','Suppose a and x are distinct roots. Substitute x into the synthetic division identity. In the zero product (x−a)q(x), which factor must vanish?','Replace f(a) and f(x) by zero, then exclude x−a=0.','Every other root is a root of the quotient. Here we used absence of zero divisors.'],
      {name:'remainingRoots',binders:field+' (p : DenseNonzero K) (c a x : K) (root : (DenseNonzero.next c p).eval a=0) (another : (DenseNonzero.next c p).eval x=0) (apart : x≠a)',
        goal:'(p.synthetic a).eval x=0',steps:['have eq := DenseNonzero.syntheticIdentity p a x c','rw [root, another, Semiring.add_zero] at eq','rcases Field.of_mul_eq_zero eq.symm with delta | q','exact False.elim (apart (AddCommGroup.sub_eq_zero_iff.mp delta))','exact q'],invalid:['exact another']}),
    exercise(['拿走一个根，也降一次次数','一列互不重复的根以 a 开头。常数非零的多项式不可能有这个根。若多项式有正次数，则商在尾表的每个元素处为零。把尾表的归纳结论用于正确的商。','用 cases 区分非零常数与正次数。对商的根数界同时加一。','每抽掉一个不同的根，次数恰降一。重复写同一个根不能这样计数。'],
      ['Remove one root and one degree','A list of distinct roots starts with a. A nonzero constant cannot have this root. In positive degree the quotient vanishes at every remaining entry. Apply the tail induction hypothesis to the correct quotient.','Distinguish constants from positive degree using cases, then add one to both sides of the quotient bound.','Each distinct root consumes one degree. A repeated list entry cannot be counted again.'],
      {extend:rootTail,name:'rootCountStep',binders:field+' (a : K) (rs : List K) (ih : ∀ p : DenseNonzero K, rs.Nodup → (∀ x, x∈rs → p.eval x=0) → rs.length≤p.degree) (p : DenseNonzero K) (distinct : (a::rs).Nodup) (roots : ∀ x, x∈a::rs → p.eval x=0)',
        goal:'(a::rs).length≤p.degree',steps:['have atA := roots a (List.mem_cons_self ..)','cases p','rename_i c ne','exact False.elim (ne atA)','rename_i c p','have tail := rootsInTail p c a rs distinct roots','have bound := ih (p.synthetic a) (List.nodup_cons.mp distinct).2 tail','simpa only [List.length_cons, DenseNonzero.degree, DenseNonzero.syntheticDegree] using Nat.succ_le_succ bound'],invalid:['exact Nat.zero_le _']}),
    exercise(['证明根数上界','给定任意一张互不重复的根表。归纳的对象选根表，让多项式保持任意，这样归纳步才能把它换成次数更低的商。','对 xs 归纳。空表的长度为零，非空表调用刚才的降次步骤。','域上次数为 d 的非零多项式至多有 d 个不同的根。这个界将在有限域和伽罗瓦理论中再次使用。'],
      ['Prove the bound on the number of roots','Take any list of distinct roots. Induct on the list while keeping the polynomial arbitrary, so the induction step can use the smaller quotient.','Induct on xs. An empty list has length zero. For a nonempty list use the degree-reduction step.','A nonzero polynomial of degree d over a field has at most d distinct roots. This bound returns in finite fields and Galois theory.'],
      {name:'rootCount',binders:field+' (xs : List K)',goal:'∀ p : DenseNonzero K, xs.Nodup → (∀ x, x∈xs → p.eval x=0) → xs.length≤p.degree',
        steps:['induction xs','intro p distinct roots','exact Nat.zero_le _','rename_i a rs ih','exact rootCountStep a rs ih'],invalid:['intro p distinct roots\nexact Nat.zero_le _']}),
  ],
});
