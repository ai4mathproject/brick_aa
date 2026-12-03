import {extensionWorld,exercise} from './extension-world.js';
import {ringLaws,unitLaws} from './ring-laws.js';
import {ringMapping} from './ring-mapping-theory.js';
import {coreRingBridge} from './fraction-theory.js';
import {matrixTheory,oneSidedMatrices,matrixTranspose} from './matrix-theory.js';

export const matrixEnvironment=[ringLaws,unitLaws,ringMapping,coreRingBridge,matrixTheory].join('\n\n');
export const matrixWorld=extensionWorld({key:'matrix-rings',title:['矩阵环、单侧理想与中心','Matrix rings, one-sided ideals and the center'],description:['用矩阵单位看见乘法次序，并计算所有与二阶矩阵交换的矩阵。','Use matrix units to detect multiplication order and compute the center of the two-by-two matrix ring.'],
  position:[90,23],requires:['ringmaps','modules'],prelude:matrixEnvironment+'\n\n'+oneSidedMatrices,lessons:[
    exercise(['两个矩阵单位能交换吗？','Eᵢⱼ 只有第 i 行第 j 列是 1。EᵢⱼEₖₗ 仅在 j=k 时等于 Eᵢₗ，否则为零。课程用 0、1 标记两行列。分别求 E₀₁E₁₀ 与 E₁₀E₀₁。'],
      ['Do two matrix units commute?','Eᵢⱼ has a single one at row i and column j. Its product with Eₖₗ is Eᵢₗ when j=k and zero otherwise. Rows and columns here are numbered 0 and 1. Compute both product orders.'],
      {binders:'{K : Type} [Field K]',goal:'(Mat.basis 0 1 : Mat K 2)*Mat.basis 1 0=Mat.basis 0 0 ∧ (Mat.basis 1 0 : Mat K 2)*Mat.basis 0 1=Mat.basis 1 1',hint:['应用 matrixUnits 后核对中间下标。','Apply matrixUnits and check the middle indices.'],takeaway:['顺序不同，结果的 1 落在不同的对角位置，因此 M₂(k) 非交换。','Changing order moves the one to a different diagonal entry, so M₂(k) is noncommutative.'],
        steps:['constructor','exact (Mat.matrixUnits 0 1 1 0).trans (if_pos rfl)','exact (Mat.matrixUnits 1 0 0 1).trans (if_pos rfl)'],invalid:['constructor\nrfl']}),
    exercise(['左理想为什么叫左理想？','考虑所有形如 CE₀₀ 的矩阵，即第二列为零的矩阵。若 A 已在其中，任意矩阵 B 从左边相乘后要找哪个新的 C？'],
      ['Why is this a left ideal?','Consider all CE₀₀, precisely the matrices with zero second column. If A has this form and B is arbitrary, choose a witness for the product BA.'],
      {binders:'{K : Type} [Field K] (A B : Mat K 2) (inside : firstColumns A)',goal:'firstColumns (B*A)',hint:['写 A=CE₀₀，把括号移到 B 和 C 一侧。','Write A=CE₀₀ and reassociate B and C.'],takeaway:['加法与取负也封闭，故得到左理想。右乘需要单独检查。','Addition and negation are closed as well, giving a left ideal. Right multiplication is a separate test.'],steps:['obtain ⟨C, eq⟩ := inside','use B*C','rw [eq, RingLaws.mul_assoc]'],invalid:['use B\nrfl']}),
    exercise(['从右边乘会发生什么？','E₀₀ 在这个左理想里。选一个右因子使乘积的第二列不为零，从而证明它不是右理想。'],
      ['What fails on the right?','E₀₀ belongs to this left ideal. Choose a right multiplier that produces a nonzero second column, refuting the right-ideal condition.'],
      {binders:'{K : Type} [Field K]',goal:'∃ B : Mat K 2, ¬firstColumns ((Mat.basis 0 0)*B)',hint:['要将 1 移到第一行第二列，可用 E₀₁。','Move the one into the second column using E₀₁.'],takeaway:['在非交换环中，只有双边理想才同时提供了商乘法所需的两种吸收性。','Quotient multiplication needs absorption on both sides in a noncommutative ring.'],steps:['use Mat.basis 0 1','rw [rightProductUnit]','exact outsideColumn'],invalid:['use Mat.basis 0 0\nexact outsideColumn']}),
    exercise(['反环与转置','反环的加法照旧，乘法反过来。转置 Aᵀ 把行列互换。证明 (AB)ᵀ=BᵀAᵀ：先固定一个位置，再比较矩阵乘法求和中的每一项。'],
      ['Opposite rings and transpose','The opposite ring reverses multiplication and retains addition. Prove (AB)ᵀ=BᵀAᵀ by fixing an entry and comparing summands.'],
      {extend:matrixTranspose,binders:'{K : Type} [Field K] {n : Nat} (A B : Mat K n)',goal:'transpose (A*B)=transpose B*transpose A',hint:['用 matrixExt 固定 i,j，再用 funext 固定求和下标 k。交换的是域中的系数。','Fix i,j with matrixExt and k with funext. It is the field coefficients that commute.'],takeaway:['转置两次回到原矩阵，因而转置给出矩阵环到其反环的同构。','Transpose is its own inverse and identifies the matrix ring with its opposite.'],steps:['apply matrixExt','intro i j','apply congrArg totalFin','funext k','exact CommSemiring.mul_comm (A.entry j k) (B.entry k i)'],invalid:['apply matrixExt\nintro i j\nrfl']}),
    exercise(['先检验中心矩阵的三个位置','若 A 在中心，它必须与 E₀₁、E₁₀ 都交换。比较 AE₀₁ 和 E₀₁A 的 (0,0)、(0,1) 项，再用 E₁₀ 比较另一个非对角项。'],
      ['Compare three entries of a central matrix','A central matrix commutes with both E₀₁ and E₁₀. Compare the (0,0) and (0,1) entries using E₀₁, then use E₁₀ for the other off-diagonal entry.'],
      {name:'centerEntries',binders:'{K : Type} [Field K] (A : Mat K 2) (central : Mat.central A)',goal:'A.entry 1 0=0 ∧ A.entry 0 1=0 ∧ A.entry 0 0=A.entry 1 1',hint:['commutingEntry 把一个矩阵交换等式变为指定位置的等式。','commutingEntry reads one position of a matrix commutation equation.'],takeaway:['两个非对角元为零，两个对角元相同。和二面体群求中心一样，少数选得好的生成元就能逼出所有候选。','Both off-diagonal entries vanish and both diagonal entries agree. As for the dihedral group, a few well-chosen generators restrict all candidates.'],
        steps:['constructor','exact (Mat.commutingEntry 0 1 (central _) 0 0).symm','constructor','exact Mat.commutingEntry 1 0 (central _) 0 0','exact Mat.commutingEntry 0 1 (central _) 0 1'],invalid:['constructor\nexact central _']}),
    exercise(['计算 M₂(k) 的中心','现在给出中心的准确描述。正向自己选一个标量，反向需证明此标量矩阵与任意矩阵交换。'],
      ['Calculate the center of M₂(k)','Give the exact center. Choose the scalar in the forward direction. In the reverse direction show the scalar matrix commutes with every matrix.'],
      {name:'matrixCenterTwo',binders:'{K : Type} [Field K] (A : Mat K 2)',goal:'Mat.central A ↔ ∃ c : K,A=Mat.diagonal c',hint:['取左上角为 c。反向左右乘对角标量都是逐项乘 c。','Choose the upper-left entry. Left and right multiplication by the scalar diagonal both scale every entry.'],takeaway:['Z(M₂(k))={cI : c∈k}。这个环的中心自然同构于系数域。','Z(M₂(k)) consists of the scalar matrices and is naturally isomorphic to the coefficient field.'],
        steps:['constructor','intro central','obtain ⟨lo, hi, same⟩ := centerEntries A central','use A.entry 0 0','exact Mat.scalarFromEntries A lo hi same','rintro ⟨c, rfl⟩','exact Mat.scalarCentral c'],invalid:['constructor\nintro central\nuse 0\nrfl']}),
  ],
});
