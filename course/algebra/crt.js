import {idealGeneration} from './ideal-generation.js';
import {idealProductLaws} from './ideal-correspondence-theory.js';
import {idealDefinitions} from './prime-ideal-theory.js';
import {extensionWorld, exercise} from './extension-world.js';
import {projectionLesson} from './prime-ideals.js';
import {isoConstructor} from './factor-ring-theory.js';
import {crtDefinitions} from './crt-theory.js';
import {clockFacts} from './ring-maps.js';
import {clockRingInstances} from './ring-mapping-theory.js';

const rings='{R : Type} [RingLaws R] [RingWithOne R] (I J : Ideal R)';
const clocks=`def twinReadings (x : Fin 12) : Fin 3 × Fin 4 :=
  (⟨x.val%3,Nat.mod_lt _ (by decide)⟩,⟨x.val%4,Nat.mod_lt _ (by decide)⟩)
def restoreTwelve (pair : Fin 3 × Fin 4) : Fin 12 := ⟨(4*pair.1.val+9*pair.2.val)%12,Nat.mod_lt _ (by decide)⟩
def twinMap : RingMap (Fin 12) (Fin 3 × Fin 4) where
  toFun := twinReadings
  map_add := by decide
  map_mul := by decide
theorem readRestore : ∀ pair : Fin 3 × Fin 4, twinReadings (restoreTwelve pair)=pair := by
  rintro ⟨a,b⟩
  exact (by decide : ∀ i : Fin 3, ∀ j : Fin 4, twinReadings (restoreTwelve (i,j))=(i,j)) a b
theorem restoreRead : ∀ x : Fin 12, restoreTwelve (twinReadings x)=x := by decide`;

export const crtWorld=extensionWorld({
  key:'crt',title:['直积环与中国剩余定理','Product rings and the Chinese remainder theorem'],
  description:['用两个开关分别控制两个余数，再找出同时满足两条同余式的数。','Find two selectors that independently control two remainders and use them to reconstruct an input.'],
  position:[240,15],requires:['factor-ring'],prelude:projectionLesson.prelude,uses:[projectionLesson.provedTheorem],
  afterUses:crtDefinitions+'\n\n'+isoConstructor,lessons:[
    exercise(['两个钟面同时读数','要同时得到模 3 的 1 和模 4 的 2。从 0 至 11 选一个代表。','可以从 1 开始每次加 3，看看模 4 的读数。','10 是一个解，加 12 后两个读数都会恢复。'],
      ['Read two clocks at once','Choose a representative from 0 to 11 giving 1 modulo 3 and 2 modulo 4.','Start at 1 and add 3, watching the other reading.','Ten works. Adding twelve preserves both readings.'],
      {goal:'∃ x : Fin 12, x.val%3=1 ∧ x.val%4=2',steps:['use 10','decide'],invalid:['use 7\ndecide']}),
    exercise(['共极大条件给出两个开关','理想和 I+J 由 u+v（u∈I、v∈J）组成。I+J=R 时可选 u+v=1。在 R/I 里 u 消失，在 R/J 里 v 消失。余下的类是什么？','对等式 u+v=1 分别施加两个自然投影。','u 在第一坐标为零、第二坐标为一。v 的两个坐标相反。'],
      ['Extract two selectors from comaximality','The ideal sum I+J consists of sums u+v with u∈I and v∈J. If I+J=R choose u+v=1. In R/I the u disappears and in R/J the v disappears. What remains?','Apply each projection to u+v=1.','The class of u selects the second coordinate and the class of v selects the first.'],
      {name:'selectors',binders:rings+' (u v : R) (hu : I.mem u) (hv : J.mem v) (sum : u+v=1)',goal:'classOf I v=1 ∧ classOf J u=1',
        steps:['constructor','have eq := congrArg (classOf I) sum','rw [classSum, (projectionKernel I u).mpr hu] at eq','change 0 + classOf I v=1 at eq','rw [RingLaws.zero_add] at eq','exact eq','have eq := congrArg (classOf J) sum','rw [classSum, (projectionKernel J v).mpr hv] at eq','change classOf J u+0=1 at eq','rw [ringAddZero] at eq','exact eq'],invalid:['constructor\nexact hu']}),
    exercise(['拼出指定的余数','给定要显示的 a 和 b。用刚才的两个开关组成一个见证，使它在第一坐标只留下 a，在第二坐标只留下 b。','先想应当给 a 乘 u 还是 v。选好公式才核对两坐标。','共极大让两个余数可以独立指定。'],
      ['Patch prescribed residues','Given readings a and b, combine the two selectors into a witness keeping a in the first coordinate and b in the second.','Decide whether a needs the coefficient u or v before checking the two readings.','Comaximality makes the two residues independently specifiable.'],
      {name:'patchReadings',binders:rings+' (a b : R) (comax : Comaximal I J)',goal:'∃ x, classOf I x=classOf I a ∧ classOf J x=classOf J b',
        steps:['obtain ⟨u, v, hu, hv, sum⟩ := comax','obtain ⟨vi, uj⟩ := selectors I J u v hu hv sum','have ui : classOf I u=0 := (projectionKernel I u).mpr hu','have vj : classOf J v=0 := (projectionKernel J v).mpr hv','use a*v+b*u','constructor','rw [classSum, classProduct, classProduct, vi, ui, RingWithOne.mul_one, ringMulZero, ringAddZero]','rw [classSum, classProduct, classProduct, vj, uj, ringMulZero, RingWithOne.mul_one, RingLaws.zero_add]'],invalid:['use a\nconstructor\nrfl\nrfl']}),
    exercise(['余数对能分清哪些类？','若两个物件在两个钟上的读数都相同，它们的差落在 I 与 J 中。证明模交理想的类相同。','取差 a−b 为误差。取有序对的第一、第二坐标来分别说明成员关系。','自然映射在 R/(I∩J) 上单射。单射部分对任意两个理想都成立。'],
      ['Which classes do two residues distinguish?','Equal readings in both quotients put the difference in both I and J. Prove equality modulo the intersection.','Take a−b as the error and use each coordinate to prove membership.','The natural map is injective on R/(I∩J) for any two ideals.'],
      {name:'splitInjective',binders:rings,goal:'Function.Injective (splitResidues I J).toFun',
        steps:['intro p q','apply fromRepresentativePairs (meetIdeal I J) p q','intro a b eq','apply Quotient.sound','use a + -b','constructor','constructor','exact inDifference I (congrArg Prod.fst eq)','exact inDifference J (congrArg Prod.snd eq)','exact (diffUndo a b).symm'],invalid:['intro p q eq\nexact eq']}),
    exercise(['每对类都来自一个数','在两个商里各选目标类的一个代表。用拼接公式得到同时有这两个读数的 x，交出它模交理想的类。','Quotient.exists_rep 提供任意类的代表。用 Prod.ext 比较两个坐标。','自然映射也满射。它保持加乘，因此是环同构。'],
      ['Hit every pair of classes','Choose a representative of each target, patch the two values into x, and give its class modulo the intersection.','Use Quotient.exists_rep to pick representatives and Prod.ext to compare coordinates.','The canonical ring map is also surjective and hence is an isomorphism.'],
      {name:'splitSurjective',binders:rings+' (comax : Comaximal I J)',goal:'Function.Surjective (splitResidues I J).toFun',
        steps:['intro y','obtain ⟨a, ha⟩ := Quotient.exists_rep y.1','obtain ⟨b, hb⟩ := Quotient.exists_rep y.2','obtain ⟨x, hx, hy⟩ := patchReadings I J a b comax','use classOf (meetIdeal I J) x','exact Prod.ext (hx.trans ha) (hy.trans hb)'],invalid:['intro y\nuse y.1']}),
    exercise(['中国剩余定理','选择刚完成的双射环同态，给出 R/(I∩J) 到 (R/I)×(R/J) 的同构，并写清代表的像。直积环的加乘逐坐标计算。','用 asRingIso 为选好的自然映射装配两个证明。','当 I+J=R 时，模 I∩J 的一个数等价于两个独立的余数。'],
      ['The Chinese remainder theorem','Package the bijective ring map into an isomorphism R/(I∩J)→(R/I)×(R/J), and specify what it does to representatives. The product ring operates coordinatewise.','Apply asRingIso to the canonical map and its two proofs.','When I+J=R one class modulo I∩J is equivalent to two independent residues.'],
      {name:'chineseRemainder',binders:rings+' (comax : Comaximal I J)',goal:'∃ e : RingIso (FactorRing (meetIdeal I J)) (FactorRing I × FactorRing J), ∀ a, e.toFun (classOf (meetIdeal I J) a)=(classOf I a,classOf J a)',
        steps:['use asRingIso (splitResidues I J) (splitInjective I J) (splitSurjective I J comax)','intro a','rfl'],invalid:['use splitResidues I J']}),
    exercise(['恢复十二格上的原数','模 12 的 4 与 9 分别在两个坐标显示 (1,0) 和 (0,1)。restoreTwelve 用 4a+9b 恢复原数。用往返等式证明这个具体的环同态是双射。','单射用逆向恢复函数作用在等式两边。满射题自己交出恢复的值。','Z/12 和 Z/3×Z/4 环同构。4 和 9 是对应两个坐标的幂等元。'],
      ['Reconstruct the twelve-hour reading','Four and nine have readings (1,0) and (0,1). The formula restoreTwelve uses 4a+9b. Use its two round trips to prove that this explicit ring map is bijective.','Apply the restoration function to an equality for injectivity. Submit the restored value for surjectivity.','Z/12 and Z/3×Z/4 are isomorphic rings. Four and nine are the idempotents selecting the two coordinates.'],
      {prelude:[...clockFacts.map(f=>f.source),clockRingInstances,clocks].join('\n\n'),goal:'Function.Injective twinMap.toFun ∧ Function.Surjective twinMap.toFun',
        steps:['constructor','intro x y eq','have back := congrArg restoreTwelve eq','change restoreTwelve (twinReadings x)=restoreTwelve (twinReadings y) at back','simpa only [restoreRead] using back','intro pair','use restoreTwelve pair','exact readRestore pair'],invalid:['constructor\nintro x y eq\nexact eq']}),
    exercise(['两个读数会互相冲突吗？','把模数改为 2 和 4。找两个目标余数，使任何整数都无法同时达到。为什么只检查四个代表就足够？','模 4 已确定奇偶。用两个 use 指定目标，再对四个代表穷举。','不互素的模数可能要求同一个数既奇又偶，余数对不再总能任意指定。'],
      ['Can two readings be incompatible?','Change the moduli to 2 and 4. Pick residues that no integer can attain simultaneously. Why is checking four representatives enough?','The residue modulo 4 fixes parity. Enter both targets, then check the four representatives.','With noncoprime moduli a pair can demand opposite parities, so some pairs are impossible.'],
      {goal:'∃ a : Fin 2, ∃ b : Fin 4, ∀ x : Fin 4, ¬(x.val%2=a.val ∧ x=b)',steps:['use 0','use 1','decide'],invalid:['use 0\nuse 2\ndecide']}),
    exercise(['共极大理想的交等于积','在交换环中，IJ 是由 ab（a∈I、b∈J）生成的理想，天然包含于交。反过来，给 x∈I∩J，写 1=u+v，展示 x 是两个合法乘积之和。'],
      ['Why do the intersection and product agree?','In a commutative ring IJ is generated by ab with a∈I and b∈J; this puts it in the intersection. Conversely, for x in both ideals, use 1=u+v to write x as a sum of two allowed products.'],
      {extend:[idealGeneration,idealDefinitions,idealProductLaws].join('\n\n'),binders:'{R : Type} [RingLaws R] [RingWithOne R] [CommProduct R] (I J : Ideal R) (both : Comaximal I J) (x : R)',goal:'(I.mem x ∧ J.mem x) ↔ IdealSpan (fun w=>∃ a b,I.mem a ∧ J.mem b ∧ w=a*b) x',hint:['选择 ux 和 xv。前一个乘积中 x 来自 J，后一个乘积中 x 来自 I。','Use ux and xv. The first uses x in J and the second uses x in I.'],takeaway:['I+J=R 时 I∩J=IJ，因此中国剩余定理的左边也可写作 R/IJ。','For comaximal ideals I∩J=IJ, so the Chinese remainder theorem can be written using R/IJ.'],
        prelude:'theorem splitByOne {R : Type} [RingLaws R] [RingWithOne R] [CommProduct R] (u v x : R) (h : u+v=1) : x=u*x+x*v := by rw [CommProduct.comm u x, ← RingLaws.mul_add, h, RingWithOne.mul_one]',
        steps:['constructor','rintro ⟨hi, hj⟩','obtain ⟨u, v, hu, hv, eq⟩ := both','exact (splitByOne u v x eq) ▸ IdealSpan.add (IdealSpan.generator ⟨u, x, hu, hj, rfl⟩) (IdealSpan.generator ⟨x, v, hi, hv, rfl⟩)','exact productIdealIntoIntersection I J'],invalid:['constructor\nrintro ⟨hi, hj⟩\nexact hi']}),
  ],
});
