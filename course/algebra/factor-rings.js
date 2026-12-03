import {idealCorrespondenceLessons} from './ideal-correspondence.js';
import {extensionWorld} from './extension-world.js';
import {ringLaws} from './ring-laws.js';
import {ringMapping, clockRingInstances, clockProjection} from './ring-mapping-theory.js';
import {factorRelation, factorOperations, mapToImage, isoConstructor} from './factor-ring-theory.js';
import {elementaryRingFacts} from './rings.js';
import {mapFacts, clockFacts} from './ring-maps.js';

const ideal = '{R : Type} [RingLaws R] (I : Ideal R)';
const map = '{R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S)';
export const factorWorld = extensionWorld({
  key:'factor-ring',title:['理想、商环与第一同构定理','Ideals, quotient rings and the first isomorphism theorem'],
  description:['亲手更换乘积的两个代表，构造从核的商到像的环同构。','Change both representatives of a product and build a ring isomorphism from the quotient by a kernel to the image.'],
  position:[240,14],requires:['ringmaps','quotients'],prelude:ringLaws+'\n\n'+ringMapping,
  uses:[...elementaryRingFacts,...mapFacts],afterUses:factorRelation,lessons:[
    {
      name:'replaceLeftFactor',title:['更换左边的代表','Replace the left representative'],
      intro:['理想 I 中的元素可以视为误差。SameMod I a b 表示 a=b+i，其中 i∈I。把 a 和 b 都从右边乘 c，自己选出新误差，并说明它仍然在 I 中。','Think of elements of I as errors. SameMod I a b means a=b+i for some i∈I. Multiply both representatives on the right by c. Choose the new error and prove it lies in I.'],
      hint:['展开 (b+i)c 时不要交换因子。选择右吸收律。','Expand (b+i)c without commuting any factors. Use absorption on the right.'],
      takeaway:['更换左因子时，良定义性需要理想吸收右乘。','Replacing the left factor uses closure of the ideal under right multiplication.'],
      binders:ideal+' {a b : R} (c : R) (ab : SameMod I a b)',goal:'SameMod I (a*c) (b*c)',
      steps:['obtain ⟨i, hi, eq⟩ := ab','use i*c','constructor','exact I.right c hi','rw [eq, RingLaws.add_mul]'],invalid:['obtain ⟨i, hi, eq⟩ := ab\nuse c*i\nconstructor\nexact I.left c hi\nrw [eq, RingLaws.add_mul]'],
    },
    {
      name:'replaceRightFactor',title:['更换右边的代表','Replace the right representative'],
      intro:['现在固定左因子 a，更换右因子。哪一种次序的乘积会成为误差？','Fix the left factor a and change the right factor. In which order do the factors of the new error occur?'],
      hint:['a(b+j) 的展开式里，误差在 a 的右侧。','In a(b+j), the error j appears on the right of a.'],
      takeaway:['要在一般环的商上定义乘法，需要双边理想。','A two-sided ideal supplies both absorption laws needed for quotient multiplication.'],
      binders:ideal+' (a : R) {b c : R} (bc : SameMod I b c)',goal:'SameMod I (a*b) (a*c)',
      steps:['obtain ⟨j, hj, eq⟩ := bc','use a*j','constructor','exact I.left a hj','rw [eq, RingLaws.mul_add]'],invalid:['obtain ⟨j, hj, eq⟩ := bc\nuse j*a\nconstructor\nexact I.right a hj\nrw [eq, RingLaws.mul_add]'],
    },
    {
      name:'productSameMod',title:['让商上的乘法良定义','Make multiplication on the quotient well defined'],
      intro:['若 a 与 b 同类，c 与 d 同类，要说明 ac 与 bd 同类。选一个中间乘积，把前两关连起来。之后便可定义 [a][c]=[ac]。','Suppose a and b represent one class and c and d another. To relate ac to bd choose an intermediate product and link the previous two results. This makes [a][c]=[ac] well defined.'],
      hint:['先更换左因子，再更换右因子。中间的代表是 bc。','First replace the left factor and then the right one. The middle representative is bc.'],
      takeaway:['加法、取负和乘法于是可以在等价类上计算。自然投影 a↦[a] 保持加乘且满射。','Addition, negation and multiplication now descend to classes. The natural projection a↦[a] is a surjective ring map.'],
      binders:ideal+' {a b c d : R} (ab : SameMod I a b) (cd : SameMod I c d)',goal:'SameMod I (a*c) (b*d)',
      steps:['apply modTrans I (replaceLeftFactor I c ab)','exact replaceRightFactor I b cd'],invalid:['exact replaceLeftFactor I c ab'],
    },
    {
      extend:factorOperations,name:'projectionKernel',title:['自然投影抹掉哪些元素？','What does the projection erase?'],
      intro:['把 I 中所有元素都当作零。证明 [a]=[0] 当且仅当 a∈I。正向从等价类相等取出误差，逆向自己选择误差。','Prove [a]=[0] exactly when a∈I. Extract an error from equality of classes in one direction. Choose an error yourself in the other.'],
      hint:['Quotient.exact 将类相等转回代表的关系，Quotient.sound 沿相反方向走。','Quotient.exact recovers the relation between representatives. Quotient.sound goes back from a relation to class equality.'],
      takeaway:['理想 I 正好是自然投影 R→R/I 的核。每个双边理想都可以这样实现为一个核。','The kernel of R→R/I is precisely I, so every two-sided ideal occurs as a kernel.'],
      binders:ideal+' (a : R)',goal:'classOf I a=classOf I 0 ↔ I.mem a',
      steps:['constructor','intro eq','obtain ⟨i, hi, same⟩ := Quotient.exact eq','rw [RingLaws.zero_add] at same','rw [same]','exact hi','intro ha','apply Quotient.sound','use a','constructor','exact ha','exact (RingLaws.zero_add a).symm'],invalid:['constructor\nintro eq\nexact eq'],
    },
    {
      name:'kernelCongruence',title:['什么时候两个代表有同一个像？','When do two representatives have the same image?'],
      intro:['用核作为理想。若 a=b+i 且 f(i)=0，则 f(a)=f(b)。反过来，由像相等要自己找一个在核里的误差 i。','Take the kernel as the ideal. If a=b+i and f(i)=0 then the images agree. Conversely, use equal images to choose an error lying in the kernel.'],
      hint:['用 a+(−b) 作误差。mapDifference 计算它的像，diffUndo 将它加回 b。','Use a+(−b) as the error. mapDifference computes its image, and diffUndo adds it back to b.'],
      takeaway:['同核的等价关系正好刻画 f 的纤维。这个等价式同时负责诱导映射的良定义性和单射性。','Congruence modulo the kernel is equality of images. The two directions yield well-definedness and injectivity of the induced map.'],
      binders:map+' (a b : R)',goal:'SameMod (kernelIdeal f) a b ↔ f.toFun a=f.toFun b',
      steps:['constructor','rintro ⟨i, hi, eq⟩','change f.toFun i=0 at hi','rw [eq, f.map_add, hi, ringAddZero]','intro eq','use a + -b','constructor','change f.toFun (a + -b)=0','rw [mapDifference, eq, ringAddNeg]','exact (diffUndo a b).symm'],invalid:['constructor\nintro h\nexact h'],
    },
    {
      extend:mapToImage,name:'liftInjective',title:['商到像的映射是单射','The map from the quotient to the image is injective'],
      intro:['kernelLift 把 [a] 送到像子环中的 f(a)，刚才证明更换代表无影响。要证明单射，先把任意两个类化为代表，再把像相等转回同余。','kernelLift sends [a] to f(a) in the image subring. The previous equivalence makes this independent of representatives. To prove injectivity, choose representatives and convert equality of images back to congruence.'],
      hint:['Subtype.val 读出像子环中的值。核同余刻画式的哪个方向能证明两类相等？','Subtype.val reads an element of the image. Which direction of kernel congruence shows that the two classes agree?'],
      takeaway:['除去核正好消除了造成相同输出的重复。','Quotienting by the kernel identifies exactly the repeated inputs.'],
      binders:map,goal:'Function.Injective (kernelLift f)',steps:['intro p q','apply fromRepresentativePairs (kernelIdeal f) p q','intro a b eq','apply Quotient.sound','apply (kernelCongruence f a b).mpr','exact congrArg Subtype.val eq'],invalid:['intro p q eq\nexact eq'],
    },
    {
      name:'liftSurjective',title:['满到哪个环？','Which ring is covered?'],
      intro:['目标 y 属于像子环，这意味着可以提取一个 a 满足 f(a)=y。对应的商环原像是什么？','An element y of the image comes with a preimage a satisfying f(a)=y. Which element of the quotient maps to y?'],
      hint:['输入必须是商中的一个类。用 classOf 和从 y 的性质中取出的 a。','The input must be a quotient class. Use classOf with the a extracted from membership in the image.'],
      takeaway:['商总是同构到像。如果 f 已经满射，像就是整个目标环。','The quotient maps onto the image in every case. For a surjective f, the image is the entire target ring.'],
      binders:map,goal:'Function.Surjective (kernelLift f)',steps:['intro y','obtain ⟨a, ha⟩ := y.property','use classOf (kernelIdeal f) a','apply Subtype.ext','exact ha'],invalid:['intro y\nuse y'],
    },
    {
      extend:isoConstructor,name:'ringFirstIsomorphism',title:['环的第一同构定理','The first isomorphism theorem for rings'],
      intro:['现在有一个保持加乘的映射、一份单射证明和一份满射证明。组装真实的环同构，并验证它把 [a] 送到 f(a)。最后一个公式确定了同构的具体含义。','Assemble the induced ring map, its injectivity and its surjectivity into a ring isomorphism. Verify that the image of [a] is f(a). This formula specifies the isomorphism.'],
      hint:['asRingIso 将一个双射环同态装配为同构。选用前两关给这个映射证明的性质。','asRingIso packages a bijective ring map. Choose the preceding two results for this particular map.'],
      takeaway:['R/ker(f) 与 im(f) 环同构，同构把每个类送到其代表的像。','R/ker(f) is isomorphic as a ring to im(f), sending each class to the image of its representative.'],
      binders:map,goal:'∃ e : RingIso (FactorRing (kernelIdeal f)) (ImageRing f), ∀ a, (e.toFun (classOf (kernelIdeal f) a)).val=f.toFun a',
      steps:['use asRingIso (kernelRingMap f) (liftInjective f) (liftSurjective f)','intro a','rfl'],invalid:['use kernelRingMap f'],
    },
    {
      title:['把十二格的商认出来','Recognize the quotient of the twelve-hour clock'],
      intro:['对十二格到四格的投影，上个世界已经算出核是 (4)。要把商认成整个四格环，还缺满射性。给每个四格读数选一个十二格的原像。','The twelve-to-four projection has kernel (4). To identify the quotient with the entire four-element ring, prove surjectivity. Choose a twelve-hour preimage of each four-hour reading.'],
      hint:['同一个自然数代表小于 4，也一定小于 12。reduce12 对其取模 4 后仍是它自己。','A representative smaller than 4 is also smaller than 12, and reducing that representative modulo 4 retains its value.'],
      takeaway:['于是 (Z/12)/(4)≅Z/4。这也是嵌套商 (Z/12Z)/(4Z/12Z)≅Z/4Z 的一个实例。','Thus (Z/12)/(4)≅Z/4. This is also an example of an iterated quotient, (Z/12Z)/(4Z/12Z)≅Z/4Z.'],
      prelude:[...clockFacts.map(f=>f.source),clockRingInstances,clockProjection,'theorem fourLeTwelve : 4 ≤ 12 := by decide'].join('\n\n'),
      goal:'Function.Surjective project12.toFun',steps:['intro y','use (⟨y.val, Nat.lt_of_lt_of_le y.isLt fourLeTwelve⟩ : Fin 12)','apply Fin.ext','exact Nat.mod_eq_of_lt y.isLt'],invalid:['intro y\nuse (0 : Fin 12)\nrfl'],
    },
    ...idealCorrespondenceLessons,
  ],
});
