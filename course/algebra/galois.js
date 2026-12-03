import {extensionWorld,exercise,factsOf} from './extension-world.js';
import {fieldPrelude,extensionWorldOne} from './simple-extensions.js';
import {fieldModel} from './field-models.js';
import {irrationalityTools} from './quadratic-theory.js';
import {isoConstructor} from './factor-ring-theory.js';
import {fieldModels} from './minimal-polynomial-theory.js';
import {subfieldDefinitions} from './splitting-theory.js';
import {biquadraticRoots,changeSigns,signGenerators,signComposition,signCorrespondence} from './galois-theory.js';

export const galoisWorld=extensionWorld({key:'galois',title:['自同构、固定域与伽罗瓦对应','Automorphisms, fixed fields and Galois correspondence'],
  description:['独立改变两个平方根的符号，用子群反向找全三个二次中间域。','Change two square-root signs independently and use the subgroup correspondence to find all three quadratic intermediate fields.'],
  position:[240,23],requires:['splitting','maps'],prelude:[fieldPrelude,fieldModel,subfieldDefinitions,isoConstructor,irrationalityTools,'theorem twoNotDivideOneNat : ¬(2:Nat)∣1 := by decide'].join('\n\n'),uses:factsOf(extensionWorldOne,'sqrtTwoNotRational'),afterUses:fieldModels+'\n\n'+biquadraticRoots,lessons:[
    exercise(['第二个平方根真的增加次数吗？','若 (a+b√2)²=3，比较 √2 的系数得 ab=0。若 a=0，则 (2b)²=6；若 b=0，则 a²=3。3 在 3 与 6 中都只出现一次，最简分数不能有这样的平方。把这两种情况分别排除。'],
      ['Does the second radical increase the degree?','If (a+b√2)²=3 then ab=0. With a=0 we get (2b)²=6; with b=0 we get a²=3. The prime 3 occurs once in both 3 and 6, impossible for a square in lowest terms. Exclude both cases.'],
      {extend:`theorem noThreeInBasis (u : RootTwo) (eq : u*u=threeInTwo+(0:RootTwo)*u) : u.base=0 ∧ (2*u.root)*(2*u.root)=((3*2:Int):Rat) ∨ u.root=0 ∧ u.base*u.base=((3*1:Int):Rat) := by
  change Quad.times u u=Quad.plus threeInTwo (Quad.times (Quad.scalar 0) u) at eq
  have a := congrArg Quad.base eq
  have b := congrArg Quad.root eq
  simp only [Quad.times, Quad.plus, threeInTwo, Quad.scalar] at a b
  have product : u.base*u.root=0 := by grind
  rcases Field.of_mul_eq_zero product with v|v
  · exact Or.inl ⟨v,by grind⟩
  · exact Or.inr ⟨v,by grind⟩
theorem threeMissesOne : ¬(3:Int)∣1 := by decide
theorem threeMissesTwo : ¬(3:Int)∣2 := by decide`,
        name:'threeOutside',goal:'Quad.NoRoot threeInTwo (0:RootTwo)',hint:['分情况后，对不同的有理数用分子分母的整除引理。','Apply the numerator-denominator lemma to a different rational in each branch.'],takeaway:['两层都为二次，故 Q(√2,√3) 的次数为四，其基为 1,√2,√3,√6。','Both steps are quadratic. The extension has degree four with basis 1,√2,√3,√6.'],
        steps:['intro x eq','rcases noThreeInBasis x eq with ⟨zero, six⟩ | ⟨zero, three⟩','exact noThreeSquare 2 threeMissesTwo (2*x.root) six','exact noThreeSquare 1 threeMissesOne x.base three'],invalid:['intro x eq\nexact noThreeSquare 1 threeMissesOne x.base eq']}),
    exercise(['自同构对两个根能做什么？','固定有理数的域自同构必须保持等式 u²=q。因此 u 的像与 u 平方相同。用 (v−u)(v+u)=0 的两个分支确定两种可能的像。','先用保持乘法把像的平方写为平方的像，再利用自同构固定 q。','每个平方根只能送到自己或相反数。独立选择两个符号给出四个真实的域自同构。'],
      ['What can an automorphism do to the two roots?','A field automorphism fixing the rationals preserves u²=q. Its image has the same square as u. Use the zero product (v−u)(v+u) to find the two possible images.','Use preservation of multiplication and fixed rational constants.','Each radical can only be sent to itself or its negative. Independent sign choices give four genuine automorphisms.'],
      {extend:changeSigns+'\n\n'+signGenerators,binders:'(f : RingIso Biquad Biquad) (base : ∀ r,f.toFun (rationalConstant r)=rationalConstant r)',goal:'(f.toFun twoRoot=twoRoot ∨ f.toFun twoRoot= -twoRoot) ∧ (f.toFun threeRoot=threeRoot ∨ f.toFun threeRoot= -threeRoot)',
        steps:['constructor','exact rootSigns f.toRingMap base generatorSquares.1','exact rootSigns f.toRingMap base generatorSquares.2'],invalid:['constructor\nexact base 2']}),
    exercise(['为什么只有四个自同构？','两个生成元的像决定整个映射，因为四项基展开只用加乘与有理数。分别取出两次符号选择，拼出与给定自同构一致的变换。'],
      ['Why are there only four automorphisms?','The images of the two generators determine the map because the four-term basis expansion only uses rational constants, sums and products. Choose the two signs to recover the given automorphism.'],
      {name:'allAutomorphisms',binders:'(f : RingIso Biquad Biquad) (base : ∀ r,f.toFun (rationalConstant r)=rationalConstant r)',goal:'∃ s t : Bool, ∀ x,f.toFun x=signChange s t x',
        hint:['chooseSign 将正负两案写成布尔量。determinedByRoots 比较两个映射在常数和两个根上的值。','chooseSign encodes either sign by a Boolean. Compare constants and both generators with determinedByRoots.'],takeaway:['复合逐项叠加符号，伽罗瓦群是 V₄。有限扩张同时正规且可分时称为伽罗瓦扩张。','Composition combines signs coordinatewise, giving the Galois group V₄. A finite normal separable extension is Galois.'],
        steps:['obtain ⟨s, hs⟩ := chooseSign (rootSigns f.toRingMap base generatorSquares.1)','obtain ⟨t, ht⟩ := chooseSign (rootSigns f.toRingMap base generatorSquares.2)','use s','use t','exact determinedByRoots f.toRingMap (signIso s t).toRingMap (fun r => (base r).trans (signFixesBase s t r).symm) (hs.trans (changedRoots s t).1.symm) (ht.trans (changedRoots s t).2.symm)'],invalid:['use false\nuse false\nintro x\nrfl']}),
    exercise(['同时变号留下哪个平方根？','对 a+b√2+c√3+d√6 同时改变两个根的符号。√6 取得两次负号。比较坐标，找出必须为零的两项，并验证其余项确实不动。'],
      ['Which radical survives both sign changes?','Change both signs in a+b√2+c√3+d√6. The product √6 acquires two minus signs. Compare coordinates to identify the two that must vanish, and verify the converse.'],
      {name:'fixedBoth',binders:'(x : Biquad)',goal:'signChange true true x=x ↔ x.base.root=0 ∧ x.root.base=0',
        hint:['若有理数等于自身的相反数，它就是零。反方向按四个有理坐标检验。','A rational fixed by negation is zero. Compare the four rational coordinates in the reverse direction.'],takeaway:['同时翻转的固定域是 Q(√6)。只翻转 √2 或 √3 分别留下 Q(√3) 或 Q(√2)。','Flipping both radicals fixes Q(√6). Flipping only √2 or only √3 fixes Q(√3) or Q(√2), respectively.'],
        steps:['constructor','intro eq','constructor','exact zeroOfNegFixed (congrArg (fun y : Biquad => y.base.root) eq)','exact zeroOfNegFixed (congrArg (fun y : Biquad => y.root.base) eq)','rintro ⟨b, c⟩','apply coordExt','rfl','change -x.base.root=x.base.root','rw [b, AddCommGroup.neg_zero]','change -x.root.base=x.root.base','rw [c, AddCommGroup.neg_zero]','rfl'],invalid:['constructor\nintro h\nconstructor\nexact h']}),
    exercise(['为什么对应会反向？','子群 H 包含于 J 时，被 J 的所有元素固定的元素具有更多条件。根据定义证明 Fix(J) 包含于 Fix(H)。','给定 h∈H，先将它视为 J 的元素。','伽罗瓦基本定理给出中间域与子群的反向对应。固定域对基域的次数为子群指数；正规子群对应伽罗瓦中间扩张，其群为商群。'],
      ['Why is the correspondence reversed?','When H is contained in J, being fixed by all of J imposes more conditions. Show that Fix(J) is contained in Fix(H).','Turn the condition h∈H into h∈J before applying fixedness.','The fundamental theorem reverses subgroup and field inclusions. The fixed-field degree is the subgroup index. Normal subgroups correspond to Galois intermediate extensions with quotient Galois group.'],
      {extend:signComposition+'\n\n'+signCorrespondence,binders:'(H J : SignsSubgroup) (inc : ∀ g,H.mem g → J.mem g) (x : Biquad) (fixed : FixedUnder signActs J.mem x)',goal:'FixedUnder signActs H.mem x',
        steps:['intro g member','apply fixed g','exact inc g member'],invalid:['exact fixed']}),
    exercise(['找全所有二次中间域','用基本定理的次数二特例：每个二次中间域由一个二阶子群固定。取出这个子群的唯一非单位元；三个符号情形的固定域都已计算。反过来，每一情形的二阶子群也确实给出一个二次中间域。'],
      ['Find all the quadratic intermediate fields','Apply the degree-two case of the fundamental theorem. Every quadratic intermediate field is fixed by a subgroup of order two. Extract its unique nonidentity element and use the three fixed-field calculations. Conversely each such subgroup yields a quadratic field.'],
      {binders:'(S : SubfieldIn Biquad) (correspondence : DegreeTwoCorrespondence)',goal:'QuadraticIntermediate S ↔ isOneOfThree S',
        hint:['前向从对应得到子群。反向在三种坐标条件中分别选符号 (1,0)、(0,1)、(1,1)。','Use correspondence to get a subgroup going forward. In reverse choose the sign pair for each of the three coordinate conditions.'],takeaway:['二次中间域恰为 Q(√2)、Q(√3) 和 Q(√6)。第三个子域来自两个变号的乘积。','The quadratic intermediate fields are exactly Q(√2), Q(√3) and Q(√6). The third arises from the product of the two sign changes.'],
        prelude:'theorem sign10 : (true,false) ≠ (false,false) := by decide\ntheorem sign01 : (false,true) ≠ (false,false) := by decide\ntheorem sign11 : (true,true) ≠ (false,false) := by decide',
        steps:['constructor','intro quad','obtain ⟨H, ⟨w, nz, elements⟩, fixed⟩ := (correspondence S).mp quad','exact classifyFixedSign S w nz (fun x => (fixed x).trans (fixedSingle H w elements x))','rintro (a | b | c)','exact fixedOfChosen S (true,false) sign10 (fun x => (a x).trans (fixedFirst x).symm) correspondence','exact fixedOfChosen S (false,true) sign01 (fun x => (b x).trans (fixedSecond x).symm) correspondence','exact fixedOfChosen S (true,true) sign11 (fun x => (c x).trans (fixedBoth x).symm) correspondence'],invalid:['constructor\nintro h\nexact h']}),
  ],
});
