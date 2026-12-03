import {extensionWorld,exercise} from './extension-world.js';
import {planeCoordinates,polynomialCoordinates} from './module-theory.js';
import {divisionAlgorithms} from './polynomial-theory.js';

const basis='{K : Type} [Field K] (g : Coefficients.Polynomial K) (d : Nat) (bound : Coefficients.Below g.coeff (d+1)) (lead : g.coeff d≠0)';
const swap = `theorem swapColumns {K : Type} [CommRing K] (x : K × K) :
    linearFromColumns (0,1) (1,0) x=(x.2,x.1) := by
  apply Prod.ext <;> simp [linearFromColumns,combineTwo,Semiring.mul_zero,Semiring.mul_one,Semiring.add_zero,AddCommMonoid.zero_add]`;
export const vectorWorld=extensionWorld({
  key:'vector-spaces',title:['向量空间、基与维数','Vector spaces, bases and dimension'],
  description:['用坐标区分张成与独立，按列读矩阵，通过余式求多项式商空间的一组基。','Separate spanning from independence, read matrices by columns, and find a quotient-space basis from remainders.'],
  position:[240,18],requires:['polynomials'],prelude:'open Lean.Grind\n\n'+planeCoordinates+'\n\n'+swap,lessons:[
    exercise(['自己选两次缩放的倍数','向量空间允许向量相加，也允许域元素缩放向量。两向量的线性组合是 su+tv。用 u=(1,0)、v=(1,1) 拼成 (3,5)，可以填负数。','第二坐标只能由 v 提供。再看第一坐标还差多少。','改变基后，同一向量的坐标会改变。这里的两个系数是 −2 和 5。'],
      ['Choose two scalars','Vectors can be added and scaled by elements of a field. A linear combination of u and v is su+tv. Make (3,5) using u=(1,0), v=(1,1). Negative scalars are allowed.','Only v contributes to the second coordinate. Then adjust the first coordinate.','Changing a basis changes the coordinates of a vector. Here the coefficients are −2 and 5.'],
      {prelude:'theorem twoBackFiveForward : (-2:Rat)+5=3 := by grind',goal:'∃ s t : Rat, combineTwo s t (1,0) (1,1)=(3,5)',steps:['use 3-5','use 5','rw [shearFormula]','rw [unshift]'],options:{rw:['twoBackFiveForward']},invalid:['use 3\nuse 5\nrw [shearFormula]\nrfl']}),
    exercise(['要张成整个平面','张成指每个向量都能表示。给你任意 (a,b)，请给出依赖 a,b 的两个系数。','利用 combineTwo s t=(s+t,t)，倒过来解两个坐标。','这两个向量张成平面。张成本身并不排除一个向量有两种坐标。'],
      ['Span the entire plane','Spanning means that every vector has an expression. For arbitrary (a,b), give two coefficients depending on a and b.','Read the formula (s+t,t) backwards.','These vectors span the plane. Spanning alone does not imply uniqueness.'],
      {name:'shearSpans',binders:'{K : Type} [Field K] (x : K × K)',goal:'∃ s t, combineTwo s t (1,0) (1,1)=x',
        steps:['use x.1-x.2','use x.2','rw [shearFormula, unshift]'],invalid:['use x.1\nuse x.2\nrw [shearFormula]\nrfl']}),
    exercise(['线性无关为什么给出唯一坐标？','同一个向量有两份坐标 (s,t) 和 (a,b)。比较第二坐标，再从第一坐标消去共同项。这里的线性无关等价于任何向量的坐标至多有一份。','用 congrArg Prod.snd 和 congrArg Prod.fst 分别读取等式。','一组向量是基，当且仅当每个向量都有唯一的坐标；基中向量的个数称为维数。'],
      ['Why are coordinates unique?','Suppose (s,t) and (a,b) represent the same vector. Compare second coordinates and cancel a common term in the first coordinates. Independence here is equivalent to each vector having at most one coordinate expansion.','Use congrArg Prod.snd and congrArg Prod.fst to read the two equations.','A basis gives each vector exactly one coordinate expansion. Its number of vectors is the dimension.'],
      {name:'shearInjects',binders:'{K : Type} [Field K] (s t a b : K) (eq : combineTwo s t (1,0) (1,1)=combineTwo a b (1,0) (1,1))',goal:'s=a ∧ t=b',
        steps:['rw [shearFormula, shearFormula] at eq','have second : t=b := congrArg Prod.snd eq','have first : s+t=a+b := congrArg Prod.fst eq','rw [second] at first','constructor','exact equalTranslated first','exact second'],invalid:['constructor\nexact eq']}),
    exercise(['两条共线向量哪里失败？','在有理平面中，u=(1,0)、v=(2,0)。要推翻独立性，本题挑一份不是全零的整数系数，使线性组合为零。','试图用 u 的倍数抵消一个 v。','数出向量的个数无法直接判断维数，还要检查张成与独立。'],
      ['Find dependence on a line','In the rational plane take u=(1,0) and v=(2,0). Disprove independence with a nonzero integer coefficient pair whose combination is zero.','Cancel one copy of v with a multiple of u.','Counting vectors alone does not determine dimension. Check both spanning and independence.'],
      {goal:'∃ s t : Int, (s≠0 ∨ t≠0) ∧ combineTwo s t (1,0) (2,0)=(0,0)',steps:['use (-2)','use 1','decide'],invalid:['use 0\nuse 0\ndecide']}),
    exercise(['先变换，再交换坐标','线性映射保持加法与标量乘法，因而由基向量的像确定。矩阵的两列就是这两幅像。先按列 (1,0),(1,1) 变换，再按列 (0,1),(1,0) 变换，求复合后的坐标。','从内层的两列读出剪切，再用外层的两列交换坐标。','矩阵乘法表示映射的复合。最右边的变换最先作用到向量上。'],
      ['Transform and then swap','A linear map preserves sums and scalar multiples, so its values on basis vectors determine it. Those values are its columns. Apply the matrix with columns (1,0),(1,1), then the one with columns (0,1),(1,0). Compute the result.','Read the inner shear and then swap its coordinates.','Matrix multiplication represents composition, with the rightmost transformation acting first.'],
      {binders:'{K : Type} [Field K] (a b : K)',goal:'linearFromColumns (0,1) (1,0) (linearFromColumns (1,0) (1,1) (a,b))=(b,a+b)',
        steps:['rw [swapColumns]','change ((combineTwo a b (1,0) (1,1)).2,(combineTwo a b (1,0) (1,1)).1)=_','rw [shearFormula]'],invalid:['rw [swapColumns]\nrfl']}),
    exercise(['用余式给每个类找坐标','在 K[X]/(g) 中，相差 g 的倍数的多项式代表同一类。设 deg g=d，把任意代表 f 除以 g，余式在第 d 次及以后全为零。自行选择 d 个系数，证明相应的多项式代表原来的类。','第 i 个坐标取余式的第 i 项系数。接下来交出长除法得到的商，作为两者相差一个倍数的见证。','1,X,…,Xᵈ⁻¹ 的类张成商空间。此处用的是多项式除法的存在性。'],
      ['Assign coordinates to every class','Polynomials differing by a multiple of g represent the same class in K[X]/(g). If deg g=d, divide a representative f by g. Its remainder vanishes in all positions from d onward. Choose the d coordinates and prove they represent the original class.','Use the coefficients of the remainder as coordinates and the quotient from division as the witness of congruence.','The classes of 1,X,…,Xᵈ⁻¹ span. This uses existence in polynomial division.'],
      {extend:divisionAlgorithms+'\n\n'+polynomialCoordinates,name:'polySpans',binders:basis+' (q : PolyCoordinates.ModPolynomial g)',
        goal:'∃ c : Fin d → K, PolyCoordinates.eqClass g (PolyCoordinates.combine c)=q',
        steps:['apply PolyCoordinates.onPolynomialClass g q','intro f','obtain ⟨n, hf⟩ := f.finite','obtain ⟨quot, rem, hq, small, formula⟩ := Coefficients.longDivision g.coeff d bound lead n f.coeff hf','use fun i => rem i.val','symm','apply Quotient.sound','use ⟨quot, hq⟩','intro j','rw [PolyCoordinates.boundedByCoordinates rem small j]','exact formula j'],invalid:['use fun _ => 0\nrfl']}),
    exercise(['为什么这 d 个系数也是唯一的？','两份长度 d 的坐标代表同一个类。余式唯一性说明两个低次多项式的系数函数相等。选任意位置 i，比较该项的系数。','用 funext 固定坐标位置，再对系数函数的等式在 i 处取值。','得到基 1,X,…,Xᵈ⁻¹，故商空间维数为 d。这一结论只需 g 非零，g 可约时也成立。'],
      ['Why are the d coordinates unique?','Two d-tuples give the same class. Uniqueness of remainders identifies the coefficient functions of the two low-degree polynomials. Evaluate at an arbitrary position i.','Use funext to fix a coordinate and congrFun to read it from the equality.','The basis is 1,X,…,Xᵈ⁻¹, so the dimension is d. The divisor need not be irreducible.'],
      {name:'uniquePolyCoords',binders:basis,goal:'Function.Injective (fun c : Fin d → K => PolyCoordinates.eqClass g (PolyCoordinates.combine c))',
        steps:['intro a b eq','have same := PolyCoordinates.sameSmall g d bound lead a b eq','funext i','have coefficient := congrFun same.symm i.val','simpa only [PolyCoordinates.readCombine] using coefficient'],invalid:['intro a b eq\nexact eq']}),
  ],
});
