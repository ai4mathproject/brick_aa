import {exercise,extensionWorld} from './extension-world.js';
import {fieldPrelude} from './simple-extensions.js';
import {densePolynomials} from './polynomial-theory.js';
import {factorExamples,factorTools,eisensteinCriterion} from './factor-polynomial-theory.js';
import {primeSize} from './theory.js';
import {towerCoordinates,finiteDegreeRelations,basedFields,countingObstruction,quadraticSteps,enclosureAndLines,cubicConstruction} from './field-degree-theory.js';

export const bases='{K L E I J : Type} [Field K] [Field L] [Field E] (i : RingEmbedding K L) (j : RingEmbedding L E) (A : ElementList I) (B : ElementList J) (U : FieldBasis i A) (V : FieldBasis j B)';
const nested='coordinatesSum (chainEmbedding i j) (pairTable B A) (fun p => j.toFun (U.vectors p.2)*V.vectors p.1)';
import {scalarSums} from './matrix-theory.js';
const cubicRules=[densePolynomials,factorTools,primeSize,factorExamples,
  eisensteinCriterion,cubicConstruction].join('\n\n');
export const degreeWorld=extensionWorld({key:'field-degree',title:['扩张次数、塔式公式与尺规','Extension degrees, towers and constructions'],
  description:['把两层基排列成矩形，用所得次数排除尺规倍立方。','Arrange two bases into a rectangle and use its size to rule out duplicating the cube.'],position:[90,20],requires:['simple-extensions','vector-spaces'],prelude:fieldPrelude+'\n\n'+towerCoordinates,lessons:[
    exercise(['两层坐标为什么能张成？','域扩张 E/K 的次数是 E 作为 K 向量空间的维数。在 K⊆L⊆E 中，先把 x 按 E/L 的基展开，再将每个系数按 L/K 的基展开。把所得矩形表还原为 x。','towerExpansion 把双重求和分组。先还原每行，再还原最外的一次展开。','所有两层基向量的乘积张成 E。'],
      ['Why do the product vectors span?','The degree of E/K is its vector-space dimension. In K⊆L⊆E expand x in the upper basis, then expand every coefficient in the lower basis. Reconstruct x from the resulting table.','Group the double sum using towerExpansion. Reconstruct the rows, then the outer sum.','Products of the lower and upper basis vectors span E over K.'],
      {name:'towerSpanning',binders:bases+' (x : E)',goal:nested+' (fun p => U.coord (V.coord x p.1) p.2)=x',
        steps:['rw [towerExpansion]','have inner : (fun k => coordinatesSum i A U.vectors (fun h => U.coord (V.coord x k) h))=V.coord x := funext (fun k => U.expand (V.coord x k))','rw [inner]','exact V.expand x'],invalid:['exact U.expand x']}),
    exercise(['逐个读回系数','给出任意一张系数表 c。如果先合成一个向量再读回，必须得到 c。先固定外层基的位置，再固定内层位置。','外层唯一性用 V.read；再从 U.read 给出的函数等式中读取一项。','坐标唯一，所以各个乘积线性无关。上下两层基的个数相乘，得到塔式公式 [E:K]=[E:L][L:K]。'],
      ['Recover each entry','Start with an arbitrary table c. Assemble one vector and recover each entry, first choosing the outer position and then the inner position.','Use V.read for the outer basis, then evaluate the equality U.read at an inner index.','Unique coordinates give independence. Counting the product basis proves [E:K]=[E:L][L:K].'],
      {name:'towerIndependent',binders:bases+' (c : J × I → K)',goal:'(fun p : J × I => U.coord (V.coord ('+nested+' c) p.1) p.2)=c',
        steps:['rw [towerExpansion, V.read]','funext p','exact congrFun (U.read (fun h => c (p.1,h))) p.2'],invalid:['funext p\nrfl']}),
    exercise(['二次塔的总次数','每添入一个已有的坐标，次数乘 1；添入一个二次元，次数乘 2。从次数一出发，对这条扩张塔归纳，给出总次数是二的幂的证明。','空塔选择指数零。多一层时用塔式公式，再按这一层的次数决定原指数是否加一。','有限步二次构造所在的域，对基域的次数是二的幂。'],
      ['Count a quadratic tower','Adjoining an existing coordinate multiplies the degree by one; adjoining a quadratic element multiplies it by two. Starting from degree one, induct on the tower.','Choose exponent zero at the bottom. Apply the tower law and inspect whether the new degree is one or two.','The degree of the whole tower is a power of two.'],
      {extend:basedFields,name:'towerPowerOfTwo',binders:'{K E : FieldModel} (T : ConstructionTower K E)',goal:'∃ k,T.total.degree=2^k',
        steps:['induction T','use 0','rfl','rename_i lower step allowed ih','change ∃ k, (joinExtensions lower.total step).degree=2^k','rw [degreeProduct]','exact multiplyOneOrTwo ih allowed'],invalid:['use 1\nrfl']}),
    exercise(['一条直线和一个圆会添入什么数？','直线 y=mx+b 交圆 (x−u)²+(y−v)²=r，r 表示半径平方。代入后 x 满足一个二次方程，自己选二次项、一次项和常数项的系数。','二次项来自 x² 与 (mx)²。整理后其系数为 1+m²，在实数中为正。竖直线可以交换两个坐标。','两直线相交只要解线性方程。两圆相减得到根轴直线，所以交点同样只需解线性或二次方程。'],
      ['What can a line–circle intersection adjoin?','Intersect y=mx+b with the circle (x−u)²+(y−v)²=r, where r is squared radius. Choose the three coefficients obtained after substitution.','The quadratic terms come from x² and (mx)². Their coefficient 1+m² is positive over the reals. Swap coordinates for a vertical line.','Two lines require linear equations. Subtracting two circle equations gives the radical axis and reduces distinct-circle intersections to a line and a circle.'],
      {extend:countingObstruction+'\n\n'+quadraticSteps+'\n\n'+enclosureAndLines,binders:'{K : Type} [Field K] (x y m b u v r : K) (line : y=m*x+b) (circle : (x-u)*(x-u)+(y-v)*(y-v)=r)',
        goal:'∃ A B C : K, A=1+m*m ∧ B=2*m*(b-v)-2*u ∧ C=(u*u+(b-v)*(b-v))-r ∧ A*(x*x)+B*x+C=0',
        steps:['use 1+m*m','use 2*m*(b-v)-2*u','use (u*u+(b-v)*(b-v))-r','constructor','rfl','constructor','rfl','constructor','rfl','exact lineCircle x y m b u v r line circle'],invalid:['use 0\nuse 0\nuse 0\nconstructor\nrfl']}),
    exercise(['从一张作图记录得到一个扩张塔','Drawn 记录从已有坐标做四则运算，或取上述二次方程的一个根。给定有限记录，证明有一个域同时容纳其中的全部坐标，且其次数为二的幂。','drawnEnclosed 的归纳构造保留旧坐标，每次把新根写为 a+bα。取出它给出的塔后，再计数。','每个可作数都在某个二次塔中。属于一个次数为二的幂的扩张是必要条件。'],
      ['Enclose a drawing in one tower','Drawn records field operations on known coordinates and choices of roots of the intersection quadratics. Place every coordinate in one field and prove its degree is a power of two.','The induction drawnEnclosed retains all earlier coordinates, adjoining a root with coordinates a+bα when necessary. Extract the tower and count it.','Every constructible number lies in a quadratic tower. This provides a necessary condition.'],
      {binders:'{K E : FieldModel} (i : RingEmbedding K.values E.values) (xs : List E.values) (drawing : Drawn i xs)',
        goal:'∃ (L : FieldModel) (T : ConstructionTower K L) (j : RingEmbedding L.values E.values) (n : Nat), T.total.degree=2^n ∧ ∀ x,x∈xs → inImage j x',
        steps:['obtain ⟨L, T, j, base, coordinates⟩ := drawnEnclosed i drawing','obtain ⟨n, power⟩ := towerPowerOfTwo T','use L','use T','use j','use n','exact ⟨power, coordinates⟩'],invalid:['use E\nuse ConstructionTower.start']}),
    exercise(['一个三次中间域能嵌进去吗？','若中间域的次数为 3，则从这个中间域计算同一个总次数会得到 3 的倍数。维数不依赖所选基：逐个用独立向量替换一组生成元，独立向量数至多是生成元数，交换两组基便得相等。用这一维数定理比较两组基。','把塔式公式与二次塔计数同时代入，再明确写出 3 整除这个二次幂的商。','三次中间域不可能出现在有限二次塔中。'],
      ['Can a cubic intermediate field fit?','A degree-three intermediate field makes the same total degree a multiple of three. Dimension is basis-independent: exchanging independent vectors into a spanning set bounds their number by its size, and exchanging the bases reverses the bound. Compare the two bases using this theorem.','Substitute the tower law and the power-of-two count. Give the quotient witnessing divisibility by three.','A finite quadratic tower cannot contain a cubic intermediate field.'],
      {name:'noCubicIntermediate',binders:'{K M E : FieldModel} (T : ConstructionTower K E) (lower : BasedExtension K M) (upper : BasedExtension M E) (cubic : lower.degree=3) (same : ∀ k,T.total.embed.toFun k=(joinExtensions lower upper).embed.toFun k) (dimension : DimensionInvariant)',goal:'False',
        steps:['obtain ⟨n, hn⟩ := towerPowerOfTwo T','have factor := dimension T.total (joinExtensions lower upper) same','rw [degreeProduct, cubic, hn] at factor','apply threeCannotDivideTwoPower n','use upper.degree','exact factor.trans (Nat.mul_comm ..)'],invalid:['exact cubic']}),
    exercise(['尺规不能倍立方','若能将单位立方体的体积加倍，新边长 x 就满足 x³=2。Eisenstein 判别法给出 X³−2 不可约。单扩张次数定理把根生成的域的次数识别为极小多项式的次数；它来自 1,X,… 的余式基。用这两条定理和刚建立的塔排除该作图。','反设作图成功，先把边长移到同一二次塔中。选择 X³−2 作为次数定理的多项式。','倍立方失败的原因在于次数 3 无法整除任何 2ⁿ。'],
      ['Prove cube duplication impossible','A cube with twice unit volume needs an edge x with x³=2. Eisenstein gives irreducibility of X³−2. The simple-extension degree theorem identifies the degree of the generated field with the minimal polynomial degree via the remainder basis. Combine these results with the tower obstruction.','Assume a construction and place its edge in one tower. Use X³−2 in the simple-extension degree theorem.','The obstruction is that three cannot divide any power of two.'],
      {extend:cubicRules,binders:'(eisenstein : EisensteinCriterion) (simple : SimpleExtensionDegree) (dimension : DimensionInvariant)',goal:'¬ CanDoubleCube',
        steps:['rintro ⟨E, i, xs, drawing, x, inside, cube⟩','obtain ⟨L, T, z, volume⟩ := cubeInPastTower i (drawnEnclosed i drawing) x inside cube','have irr := eisenstein cubicTwo 2 cubeTest','obtain ⟨M, lower, upper, deg, same⟩ := simple T.total cubicOverQ irr z (cubicVanishes _ z volume)','exact noCubicIntermediate T lower upper deg same dimension'],invalid:['intro drawing\nexact drawing']}),
    exercise(['有限扩张一定代数吗？','若 [E:K]=n，任意 n+1 个向量线性相关。对一个给定的 a∈E，挑哪 n+1 个向量，才能把线性关系直接读为在 a 处消失的非零多项式？'],
      ['Why is every finite extension algebraic?','In dimension n any n+1 vectors are dependent. For a given a in E, choose n+1 vectors so that the dependence gives a nonzero polynomial vanishing at a.'],
      {extend:scalarSums+'\n\n'+finiteDegreeRelations,binders:'{K E : Type} [Field K] [Field E] (i : RingEmbedding K E) (n : Nat) (dimensionBound : BoundByDimension i n) (a : E)',goal:'finiteLinearRelation i a',
        hint:['取 1,a,…,aⁿ。至少一个系数非零，线性组合为零。','Use 1,a,…,aⁿ. At least one coefficient is nonzero and the sum is zero.'],takeaway:['有限扩张必代数。反方向失败：ℚ 的代数闭包包含每个 Xⁿ−2 的根（n≥1），Eisenstein 给出无界的次数，故代数闭包不是有限扩张。','Finite extensions are algebraic. The algebraic closure of ℚ contains roots of Xⁿ−2 for every n≥1. Eisenstein gives unbounded degrees, so this algebraic extension is infinite.'],
        steps:['obtain ⟨c, nonzero, relation⟩ := dimensionBound (fun j => a^j.val)','use n+1','use c','exact ⟨nonzero, relation⟩'],invalid:['use 0\nuse fun _ => 0\nconstructor\nintro j']}),
  ],
});
