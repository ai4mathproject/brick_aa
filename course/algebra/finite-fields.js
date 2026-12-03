import {extensionWorld,exercise} from './extension-world.js';
import {fieldPrelude} from './simple-extensions.js';
import {fieldModel} from './field-models.js';
import {twoElementField} from './factor-polynomial-theory.js';
import {subfieldDefinitions} from './splitting-theory.js';
import {smallFieldModel,finiteFixedSets,generalCounting,sizeOfFixedSubfield,fieldPowerLaw,finiteArithmetic,splittingFieldSize} from './finite-field-theory.js';

export const finiteFieldsWorld=extensionWorld({key:'finite-fields',title:['有限域与 Frobenius','Finite fields and Frobenius'],
  description:['从四元域中的逆元走到十六元域的不动点，再用幂与维数判定子域。','Compute inverses in four elements and fixed points in sixteen, then use powers and dimension to classify subfields.'],
  position:[90,22],requires:['splitting','irreducible'],prelude:[fieldPrelude,fieldModel,twoElementField,subfieldDefinitions,smallFieldModel,finiteArithmetic].join('\n\n'),lessons:[
    exercise(['四元域中 α 的逆元','在 𝔽₂ 上添入 α，满足 α²=α+1。元素只有 0、1、α、1+α。选一个元素作为 α 的逆元，核对乘法。','尝试把 α²+α 化简。特征二使 α+α=0。','α(α+1)=1。这个四元环中每个非零元都可逆，与模 4 的整数环不同。'],
      ['Invert α in the four-element field','Adjoin α to 𝔽₂ with α²=α+1. The elements are 0,1,α,1+α. Choose an inverse of α and check the product.','Reduce α²+α and use characteristic two.','The product α(α+1)=1. Every nonzero element is invertible, unlike the residue ring modulo four.'],
      {goal:'∃ b : Four, Quad.times alpha4 b=1',steps:['use Quad.plus alpha4 1','exact alphaInverse'],invalid:['use alpha4\nrfl']}),
    exercise(['四次 Frobenius 怎样移动 β？','再添入 β，满足 β²=β+α。每个元素写成 a+bβ，其中 a,b∈𝔽₄，所以有 16 个。选出 β⁴ 的两个坐标，也就知道它与 β 的差。','两次平方给出 β⁴=(β+α)+α²=β+1。','在特征二，Frobenius 是平方映射。它的二次迭代是四次幂。'],
      ['Where does the fourth power send β?','Adjoin β with β²=β+α. There are sixteen elements a+bβ with a,b in 𝔽₄. Find the two coordinates of β⁴.','Square twice to obtain β⁴=(β+α)+α²=β+1.','Frobenius in characteristic two is squaring. Its second iterate raises to the fourth power.'],
      {goal:'∃ a b : Four, fourth16 beta16=⟨a,b⟩',steps:['use 1','use 1','exact betaShift'],invalid:['use 0\nuse 1\nrfl']}),
    exercise(['找全十六元域中满足 x⁴=x 的元素','已验证 (a+bβ)⁴=(a+b)+bβ。比较两个坐标，找出哪个系数必须为零，再验证这个条件确实足够。','比较常数项，消去共同的 a。反方向逐坐标检验。','四次幂的不动点恰为嵌入的四元域。'],
      ['Find every fixed point in sixteen elements','The calculation gives (a+bβ)⁴=(a+b)+bβ. Identify the coefficient forced to vanish and prove the converse.','Compare constants and cancel a. Check both coordinates in the converse.','The fixed points of the fourth-power map are exactly the embedded four-element field.'],
      {name:'fourFixedIff',binders:'(x : Sixteen)',goal:'fourth16 x=x ↔ x.root=0',
        steps:['rw [frobenius16]','constructor','intro eq','have base := congrArg Quad.base eq','change x.base+x.root=x.base at base','exact cancelSum (base.trans (ringAddZero x.base).symm)','intro zero','apply Quad.ext','change x.base+x.root=x.base','rw [zero, ringAddZero]','rfl'],invalid:['constructor\nintro eq\nexact eq']}),
    exercise(['根集为什么已经是一个域？','取 Xᑫ−X 在素域上的分裂域，其中 q=pᵐ。导数为 −1，所以有 q 个不同根。q 次幂是保持加乘与逆元的 Frobenius 迭代，它的不动点构成子域。分裂域由这些根生成。证明它的全部元素正好有 q 个。'],
      ['Why do the roots form the whole field?','Take a splitting field of Xᑫ−X over the prime field, q=pᵐ. Its derivative is −1, so it has q distinct roots. The q-th power is an iterate of Frobenius; its fixed elements form a subfield. Use generation by the roots to count the entire field.'],
      {extend:finiteFixedSets+'\n\n'+splittingFieldSize,binders:'{K E : FieldModel} (i : RingEmbedding K.values E.values) (F : RingEmbedding E.values E.values) (q : Nat) (base : ∀ k,F.toFun (i.toFun k)=i.toFun k) (generated : GeneratedBy i (fun x=>F.toFun x=x)) (roots : NumberOf (fun x=>F.toFun x=x) q)',goal:'NumberOf (fun _ : E.values => True) q',
        hint:['用根数表计数，只需解释分裂域中每个元素都是不动点。','Reuse the root table after proving that every element is fixed.'],takeaway:['对每个素数幂都有有限域。反过来有限域是素域上的有限维向量空间，元素数等于 p 的幂。相同阶的有限域是同一个多项式的分裂域，因而同构。','Every prime power occurs. Conversely a finite field has prime-power size by counting coordinates over its prime field. Fields of the same size are isomorphic by uniqueness of splitting fields.'],
        steps:['apply rootCountWhole q _ roots','exact generateRoots i F base generated'],invalid:['exact roots']}),
    exercise(['由非零根转到所有不动点','有限域的非零元素构成循环群。理由是有限阿贝尔群的指数 e 由某元素达到，所有非零元又都是 Xᵉ−1 的根，根数上界迫使 e 等于群阶。现在已知 xⁿ=1 的非零根表，加上哪个元素便得到 xⁿ⁺¹=x 的全部解？','countFixedRoots 将零加入无重复的根表。为反方向选用零或消去非零因子。','若 n 整除乘法群的阶，该循环群有恰好 n 个 n 次单位根，再加零便有 n+1 个不动点。'],
      ['From nonzero roots to all fixed points','The finite multiplicative group is cyclic: some element of a finite abelian group attains its exponent e, and every nonzero element is a root of Xᵉ−1, so the root bound forces e to equal the group order. Extend the nonzero root table for xⁿ=1 to a table for xⁿ⁺¹=x.','Include zero, and in the other branch cancel the nonzero factor.','When n divides the group order, the cyclic group has exactly n roots of unity of order dividing n, giving n+1 fixed points including zero.'],
      {extend:generalCounting,binders:'{K : Type} [Field K] (n : Nat) (x : K) (fixed : x^(n+1)=x) (nz : x≠0)',goal:'x^n=1',
        steps:['rcases (zeroAndUnits n x).mp fixed with zero | unit','exact False.elim (nz zero)','exact unit.2'],invalid:['exact fixed']}),
    exercise(['子域的大小为什么限制指数？','若 pᵐ 元域含有 pᵈ 元子域，那么它在子域上有一组有限基。每个基向量的系数有 pᵈ 种选择。用坐标计数找一个整数 r，得到 m=dr。','先用 FiniteSpaceCount 得到 pᵐ=(pᵈ)ʳ，再用 p>1 消去幂的底数。','如果这样的子域存在，d 必须整除 m。'],
      ['Why do the exponents have to divide?','A field of size pᵐ containing a subfield of size pᵈ has a finite basis over that subfield. Each coordinate has pᵈ choices. Use coordinate counting to obtain m=dr.','Get pᵐ=(pᵈ)ʳ from FiniteSpaceCount, then use injectivity of exponentiation for p>1.','Existence of the subfield forces d to divide m.'],
      {name:'subfieldForcesDivisibility',binders:'{K : Type} [Field K] {p d m : Nat} (prime : 1<p) (total : NumberOf (fun _ : K => True) (p^m)) (space : FiniteSpaceCount K) (S : SubfieldIn K) (size : NumberOf S.mem (p^d))',goal:'d∣m',
        steps:['obtain ⟨r, eq⟩ := space S _ _ size total','use r','apply (Nat.pow_right_inj prime).mp','rw [Nat.pow_mul]','exact eq'],invalid:['use m\nrfl']}),
    exercise(['反向构造子域','若 d∣m，则 pᵈ−1 整除 pᵐ−1。循环群的根数和前面的加零步骤给出恰好 pᵈ 个不动点。自己选一个子域作为见证，完成子域判别法。'],
      ['Construct the subfield in the converse','If d divides m, then pᵈ−1 divides pᵐ−1. Counting roots in the cyclic multiplicative group and adjoining zero yields pᵈ fixed elements. Choose the right subfield as a witness.'],
      {extend:sizeOfFixedSubfield,binders:'{K : Type} [Field K] {p d m : Nat} (prime : 1<p) (positive : 0<d) (total : NumberOf (fun _ : K => True) (p^m)) (space : FiniteSpaceCount K) (roots : CyclicRootCount K (p^m)) (F : FrobeniusPowers K p)',goal:'(∃ S : SubfieldIn K, NumberOf S.mem (p^d)) ↔ d∣m',
        hint:['取 d 次 Frobenius 的不动子域。fixedSize 从整除条件、循环群的根数和多项式根集得到计数。','Take the fixed subfield of the d-fold Frobenius. fixedSize counts it from the divisibility and the cyclic root count.'],takeaway:['𝔽ₚᵐ 中含 𝔽ₚᵈ 当且仅当 d∣m。任何这么大的子域都必须是 Xᵖᵈ−X 的整套根。','𝔽ₚᵐ contains a subfield of order pᵈ exactly when d divides m. Any such subfield has to contain the full root set of X to the power pᵈ minus X.'],
        steps:['constructor','rintro ⟨S, size⟩','exact subfieldForcesDivisibility prime total space S size','intro div','use fixedSubfield (F.power d)','exact fixedSize prime positive roots F div'],invalid:['constructor\nrintro ⟨S, size⟩\nexact size']}),
    exercise(['十六元域只有这一个四元子域','给定任意有四个元素的子域 S。有限域中的 x 满足 xᑫ=x。先证明 S 包含于前面求出的不动点集，再用两个集合都有四个元素得到反向包含。'],
      ['Prove uniqueness of the subfield of order four','Take any four-element subfield S. Every element of a finite field satisfies xᑫ=x. Prove containment in the fixed set you computed, then use equal finite sizes to reverse the inclusion.'],
      {extend:fieldPowerLaw,binders:'(S : SubfieldIn Sixteen) (size : NumberOf S.mem 4)',goal:'∀ x, S.mem x ↔ x.root=0',
        hint:['fieldCardExponent 是用非零元素的排列与乘积证明的。equalByCount 用相同的基数封住最后一个方向。','fieldCardExponent follows by permuting and multiplying the nonzero elements. Use equalByCount to reverse containment.'],takeaway:['唯一四元子域由全部 a+0β 组成。其余十二个元素在四次 Frobenius 下移动。','All elements a+0β form the unique four-element subfield. The other twelve move under fourth powering.'],
        steps:['have inc (x : Sixteen) (h : S.mem x) : fourth16 x=x := (quarticPower x).symm.trans (fieldCardExponent S 4 size x h)','have reverse := equalByCount size fixedFourSize inc','intro x','constructor','intro hx','exact (fourFixedIff x).mp (inc x hx)','intro hz','exact reverse x ((fourFixedIff x).mpr hz)'],invalid:['intro x\nconstructor\nintro hx\nexact hx']}),
  ],
});
