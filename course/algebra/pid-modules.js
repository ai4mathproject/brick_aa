import {extensionWorld,exercise,factsOf} from './extension-world.js';
import {moduleEnvironment,moduleWorld} from './modules.js';
import {integerAction,submoduleRelation,quotientModule} from './module-quotient-theory.js';
import {residueTheory} from './residues.js';
import {moduleProducts,smithRelation,smithQuotient} from './smith-theory.js';
export const quotientModuleEnvironment=[moduleEnvironment,integerAction,submoduleRelation,...factsOf(moduleWorld,'scalarRespectsSub').map(f=>f.source),quotientModule].join('\n\n');
export const smithWorld=extensionWorld({key:'pid-modules',title:['主理想整环上的有限生成模','Finitely generated modules over a PID'],description:['从关系矩阵做可逆变换，读出自由部分、不变因子与商模坐标。','Perform invertible operations on a relation matrix and identify its free part, invariant factors and quotient coordinates.'],
  position:[395,20],requires:['factorization','modules'],prelude:[quotientModuleEnvironment,residueTheory,moduleProducts,smithRelation].join('\n\n'),lessons:[
    exercise(['可逆列变换改变了哪些关系？','用两列 (2,0),(2,6) 给出 ℤ² 的关系。把第二列减去第一列，得到 (0,6)。对旧参数 a,b，自己选新参数，使同一关系向量由新列表示。反向也要恢复旧参数。'],
      ['What does a column operation change?','Present relations in ℤ² by columns (2,0),(2,6). Subtract the first from the second to get (0,6). Choose new parameters expressing the same relation, and recover the old ones in the converse.'],
      {name:'diagonalSmith',binders:'(x : Int×Int)',goal:'oldRelation x ↔ diagRelation x',
        hint:['前向用 m=a+b、n=b，反向用 a=m−n、b=n。','Forward take m=a+b and n=b; backward take a=m−n and b=n.'],takeaway:['列变换更换关系的生成元。可逆行变换更换环境自由模的基。二者都保留被表示的模的同构类型。','Column operations change the relation generators. Invertible row operations change the basis of the ambient free module. Both preserve the presented isomorphism type.'],
        extend:'theorem restoreFirstCoordinate (m n : Int) : 2*m=2*(m-n)+2*n := by omega',
        steps:['constructor','rintro ⟨a, b, first, second⟩','constructor','use a+b','exact first.trans (Int.mul_add ..).symm','use b','exact second','rintro ⟨⟨m, first⟩, ⟨n, second⟩⟩','use m-n','use n','constructor','exact first.trans (restoreFirstCoordinate m n)','exact second'],invalid:['constructor\nrintro ⟨a, b, first, second⟩\nconstructor\nuse a\nexact first']}),
    exercise(['读出 Smith 不变因子','对角元还满足前一个整除后一个，才是 Smith 标准形。在这个表示中选出整除的商，以及使两个标准生成元消失的两个系数。','2 和 6 已经在整除链上。两个方向的关系分别用一列即可。','对角元为单位的坐标消失，非单位给出挠因子，未被非零对角元约束的坐标给出自由部分。本例自由秩为零。'],
      ['Read the Smith invariant factors','Smith diagonal entries form a divisibility chain. Give the quotient certifying 2 divides 6 and the two diagonal relations on the standard generators.','The two relations each use a single diagonal column.','A unit diagonal contributes nothing, nonunits contribute torsion, and unconstrained coordinates are free. Here the free rank is zero.'],
      {goal:'∃ k : Int,6=2*k ∧ diagRelation (2,0) ∧ diagRelation (0,6)',steps:['use 3','constructor','rfl','constructor','exact ⟨Int.dvd_refl 2, Int.dvd_zero 6⟩','exact ⟨Int.dvd_zero 2, Int.dvd_refl 6⟩'],invalid:['use 2\nconstructor\nrfl']}),
    exercise(['什么时候两个代表给出相同读数？','将第一坐标模 2、第二坐标模 6。若这两个读数都相同，差向量落在原关系子模中。给定两个类的像相等，证明它们在商模中相等。'],
      ['When do representatives have the same readings?','Reduce the first coordinate modulo 2 and the second modulo 6. If both readings agree, their difference belongs to the original relation module. Use this to prove the quotient map injective.'],
      {extend:smithQuotient,name:'readSmithInjective',goal:'Function.Injective readSmith',
        hint:['先对两个商类选代表，再用 sameSmith 把两项同余换回子模关系。','Choose representatives of both classes, then use sameSmith to convert the two congruences into the submodule relation.'],takeaway:['模 2、模 6 的一对坐标完全区分商模中的元素。','The pair of readings distinguishes every element in the quotient.'],
        steps:['intro x y','apply quotientPairProof x y','intro a b eq','apply Quotient.sound','exact (sameSmith a b).mpr eq'],invalid:['intro x y eq\nexact eq']}),
    exercise(['识别商模的全部元素','前面已得到单射。任意一对读数都可以用两个标准整数代表提升回去。组装保持加法的双射。对整数模，保持加法也就保持整数标量乘法。'],
      ['Identify the entire quotient module','Use injectivity, lift any reading pair by its two standard integer representatives, and assemble the additive bijection. An additive map of integer modules preserves all integer multiples.'],
      {goal:'∃ f : ModuleQuotient presentedSub → Fin 2×Fin 6, Function.Injective f ∧ Function.Surjective f ∧ ∀ x y, f (x+y)=((f x).1+(f y).1,(f x).2+(f y).2)',
        hint:['选择 readSmith。分别验证单射、满射、保持加法。','Choose readSmith and certify injectivity, surjectivity and addition.'],takeaway:['给定的模是 ℤ/2 ⊕ ℤ/6，共 12 个元素。一般结构定理把 PID 上的有限生成模写成自由部分与 R/(dᵢ) 的直和，非单位不变因子按整除排列，并在相伴意义下唯一。','The presented module is ℤ/2 ⊕ ℤ/6, of order twelve. In general a finitely generated PID module splits into a free part and summands R/(dᵢ); the nonunit invariant factors form a divisibility chain unique up to association.'],
        steps:['use readSmith','constructor','exact readSmithInjective','constructor','exact liftSmithSurjective','exact smithAdd'],invalid:['use readSmith\nconstructor\nexact smithAdd']}),
    exercise(['还有自由坐标时怎样读结构？','若给先前的关系矩阵补一个全零坐标，则得到 ℤ ⊕ ℤ/2 ⊕ ℤ/6。一个元素是挠元，指有正整数倍使它为零。证明这种元素恰好是自由坐标为零的那些。'],
      ['Read a presentation with a free coordinate','A new unrestricted coordinate gives ℤ ⊕ ℤ/2 ⊕ ℤ/6. A torsion element is killed by a positive integer. Show that these elements are precisely those whose free coordinate is zero.'],
      {binders:'(z : Int) (u : Fin 2) (v : Fin 6)',goal:'(∃ k : Nat,0<k ∧ (k:Int)*z=0 ∧ (Fin.ofNat 2 k)*u=0 ∧ (Fin.ofNat 6 k)*v=0) ↔ z=0',hint:['正整数乘法在 ℤ 中可消去。另一个方向可以用一个同时消灭两个有限坐标的整数。','Cancel a nonzero integer on the free coordinate. In the converse choose a common annihilator of the two finite coordinates.'],takeaway:['不变因子给出挠部分，秩记录不受非零整数消灭的自由方向。','Invariant factors give the torsion part; the rank records the free directions.'],
        steps:['constructor','rintro ⟨k, pos, killed, hu, hv⟩','rcases Int.mul_eq_zero.mp killed with kz | zz','exact False.elim ((Nat.ne_of_gt pos) (Int.natCast_eq_zero.mp kz))','exact zz','intro zz','use 6','constructor','decide','rw [zz, Int.mul_zero]','exact ⟨rfl, Fin.zero_mul u, Fin.zero_mul v⟩'],invalid:['constructor\nintro t\nexact t']}),
  ],
});
