import {extensionWorld} from './extension-world.js';
import {factorWorld} from './factor-rings.js';
import {clockFacts} from './ring-maps.js';
import {clockRingInstances} from './ring-mapping-theory.js';
import {idealDefinitions, twelveTests} from './prime-ideal-theory.js';

export const projectionLesson = factorWorld.levels.find(l=>l.provedTheorem?.name==='projectionKernel');
const ideal='{R : Type} [RingLaws R] [RingWithOne R] [CommProduct R] (I : Ideal R)';

export const primeWorld = extensionWorld({
  key:'prime-ideals',title:['素理想与极大理想','Prime and maximal ideals'],
  description:['用商环里的零因子和单位检测理想，再找全模 12 的素理想。','Detect prime and maximal ideals by zero divisors and inverses in quotients. Find all the primes modulo 12.'],
  position:[90,15],requires:['factor-ring'],prelude:projectionLesson.prelude,uses:[projectionLesson.provedTheorem],afterUses:idealDefinitions,lessons:[
    {
      title:['包含 1 会怎样？','What happens if an ideal contains one?'],
      intro:['从本世界起，在交换含幺环中工作。真理想是没有包含整个环的理想。如果 1 已在 I 中，选一个合适的外部因子，就能证明任意 a 都在 I 中。','Here rings are commutative and unital. A proper ideal is smaller than the whole ring. If 1 belongs to I, choose a multiplier that forces any element a into I.'],
      hint:['从 a·1 入手，再用乘法单位律改写。','Start with a·1 and use the identity law.'],
      takeaway:['检查理想是否真，只须检查 1 是否在其中。素理想和极大理想都必须是真理想。','An ideal is proper exactly when it omits 1. Both prime and maximal ideals must be proper.'],
      binders:ideal+' (one : I.mem 1) (a : R)',goal:'I.mem a',steps:['have inside := I.left a one','rw [RingWithOne.mul_one] at inside','exact inside'],invalid:['exact one'],
    },
    {
      name:'oneClassNonzero',title:['商环会只剩一个元素吗？','Can the quotient collapse to one element?'],
      intro:['若把 1 和 0 分到同一类，商环会是零环。把商中 1≠0 的条件翻译回原环。','If 1 and 0 belong to the same class, the quotient is the zero ring. Translate the condition 1≠0 back to the original ring.'],
      hint:['将投影的核判据应用在 1 上，再对等价式两侧同时取否定。','Apply the projection-kernel criterion at 1, then negate both sides of the equivalence.'],
      takeaway:['I 为真理想恰好保证 R/I 中的 1 和 0 不同。','Properness of I gives exactly the nontriviality of R/I.'],
      binders:ideal,goal:'(1 : FactorRing I) ≠ 0 ↔ ProperIdeal I',steps:['apply not_congr','exact projectionKernel I 1'],invalid:['exact projectionKernel I 1'],
    },
    {
      name:'primeGivesDomain',title:['素理想为什么给出整环？','Why does a prime ideal give a domain?'],
      intro:['素理想 P 是真理想，且 ab∈P 就有 a∈P 或 b∈P。商中两个类的乘积为零时，把这条性质应用到它们的代表。','A prime ideal P is proper and contains a product only if it contains one of the factors. Apply that property to representatives when a product of two classes vanishes.'],
      hint:['先用 projectionKernel 把商中的零等式带回原环，再把得到的因子送回商。','Use projectionKernel to take a zero equation back to the ring, then take the resulting factor to the quotient.'],
      takeaway:['商中的零乘积已经由素理想的分因子性质控制。','Primality prevents nonzero zero divisors in the quotient.'],
      binders:ideal+' (prime : PrimeIdeal I)',goal:'HasDomainLaws (FactorRing I)',
      steps:['constructor','exact (oneClassNonzero I).mpr prime.1','intro q t','apply fromRepresentativePairs I q t','intro a b zero','rcases prime.2 a b ((projectionKernel I (a*b)).mp zero) with ha | hb','left','exact (projectionKernel I a).mpr ha','right','exact (projectionKernel I b).mpr hb'],invalid:['exact prime.2'],
    },
    {
      name:'domainGivesPrime',title:['把零乘积判据带回原环','Bring the zero-product criterion back'],
      intro:['现在已知商是整环。给定 ab∈I，应该把哪两个元素相乘，才能用到商中的零乘积判据？','Assume the quotient is a domain. Given ab∈I, select two quotient elements to which its zero-product law applies.'],
      hint:['两元素是 [a] 和 [b]。按哪一个为零分两种情形。','Use [a] and [b]. Split according to which factor vanishes.'],
      takeaway:['I 为素理想，当且仅当 R/I 是整环。整数的零理想由此给出一个素理想。','I is prime exactly when R/I is a domain. In particular the zero ideal in the integers is prime.'],
      binders:ideal+' (domain : HasDomainLaws (FactorRing I))',goal:'PrimeIdeal I',
      steps:['constructor','exact (oneClassNonzero I).mp domain.1','intro a b ab','rcases domain.2 (classOf I a) (classOf I b) ((projectionKernel I (a*b)).mpr ab) with ha | hb','left','exact (projectionKernel I a).mp ha','right','exact (projectionKernel I b).mp hb'],invalid:['exact domain.1'],
    },
    {
      name:'maximalCreatesOne',title:['向极大理想再加入一个元素','Adjoin one element to a maximal ideal'],
      intro:['极大理想是无法再扩大的真理想。把外面的 a 加入 I，生成的理想由 i+ra 组成，其中 i∈I。假设它还是一个真理想，a 会在哪里？','A maximal ideal is maximal among proper ideals. Adjoining an outside element a gives the ideal of all i+ra with i∈I. If this larger ideal were proper, where would a have to lie?'],
      hint:['maximal.2 把任何包含 I 的真理想压回 I，特别可用在新生成的理想上。','Use maximality on the enlarged ideal, then apply the resulting inclusion to a.'],
      takeaway:['只要 a 在极大理想外，就可以找到 i,r 使 1=i+ra。这正是模 I 求逆所需的等式。','Every a outside a maximal ideal admits an identity 1=i+ra, exactly the equation needed for an inverse modulo I.'],
      binders:ideal+' (maximal : MaximalIdeal I) (a : R) (outside : ¬I.mem a)',goal:'(enlargeIdeal I a).mem 1',
      steps:['apply Classical.byContradiction','intro proper','have collapse := maximal.2 (enlargeIdeal I a) (enlargeContains I a) proper','exact outside (collapse a (enlargeHasGenerator I a))'],invalid:['exact enlargeHasGenerator I a'],
    },
    {
      name:'maximalQuotField',title:['为非零类选逆元','Choose an inverse for a nonzero class'],
      intro:['若 [a] 非零，则 a 在 I 外。把 1=i+ra 放进商里，学生需要交出的逆元是哪一个类？','If [a] is nonzero, a lies outside I. Read the equation 1=i+ra in the quotient. Which class should be the inverse?'],
      hint:['取 [r]。要用同余，1 比 ra 多出的误差是 i。','Choose [r]. For congruence, the error from ra to 1 is i.'],
      takeaway:['极大理想的商是域。这里选择的逆元直接来自生成理想中的一份等式。','The quotient by a maximal ideal is a field. Its inverses come directly from equations in the enlarged ideal.'],
      binders:ideal+' (maximal : MaximalIdeal I)',goal:'HasFieldLaws (FactorRing I)',
      steps:['constructor','exact (oneClassNonzero I).mpr maximal.1','intro q','apply fromRepresentatives I q','intro a nonzero','have out := fun ha => nonzero ((projectionKernel I a).mpr ha)','obtain ⟨i, r, hi, eq⟩ := maximalCreatesOne I maximal a out','use classOf I r','apply Quotient.sound','apply modSymm I','use i','constructor','exact hi','exact eq.trans (RingLaws.add_comm i (r*a))'],invalid:['constructor\nexact (oneClassNonzero I).mpr maximal.1'],
    },
    {
      name:'quotFieldMaximal',title:['域的逆元迫使理想极大','Use inverses to force maximality'],
      intro:['设 J 是包含 I 的真理想。如果它含有 I 外的 a，那么 [a] 在域 R/I 中可逆。把逆元等式拉回原环，会迫使哪个元素落入 J？','Let J be a proper ideal containing I. If it contains some a outside I, then [a] is invertible in the field R/I. Which forbidden element of J does this force?'],
      hint:['为逆元选一个代表 b。1 与 ba 的差落在 I 内，而 ba 已经在 J 中。','Choose a representative b of the inverse. The difference between 1 and ba is in I, and ba is already in J.'],
      takeaway:['I 极大当且仅当 R/I 是域。域是整环，因此极大理想是素理想。整数的 (0) 素却不极大，因为 (2) 是更大的真理想。','I is maximal exactly when R/I is a field. Fields are domains, so maximal ideals are prime. The prime (0) in the integers is contained in the larger proper ideal (2).'],
      binders:ideal+' (field : HasFieldLaws (FactorRing I))',goal:'MaximalIdeal I',
      steps:['constructor','exact (oneClassNonzero I).mp field.1','intro J incl proper a ha','apply Classical.byContradiction','intro outside','have ne := fun eq => outside ((projectionKernel I a).mp eq)','obtain ⟨r, inv⟩ := field.2 (classOf I a) ne','apply fromRepresentatives I (P:=fun s => s*(classOf I a)=1 → False) r _ inv','intro b good','obtain ⟨i, hi, eq⟩ := modSymm I (Quotient.exact good)','apply proper','rw [eq]','exact J.add (J.left b ha) (incl i hi)'],invalid:['exact field.1'],
    },
    {
      extend:[...clockFacts.map(f=>f.source),clockRingInstances,twelveTests].join('\n\n'),name:'primesOfTwelve',title:['找全 Z/12 的素理想','Find all prime ideals of Z/12'],
      intro:['3·4=0 且 4=2·2。任一素理想 P 因而要含 3 或 2。用十二格上的 Bézout 表说明，真理想只要含其中一个，成员就已确定。','Since 3·4=0 and 4=2·2, a prime ideal must contain 3 or 2. Use the Bézout tables on the twelve-clock to show that containing either generator determines every member of a proper ideal.'],
      hint:['先拆 3·4。若得到 4，再拆 2·2。符号 (d) 表示 d 的所有环倍数。','First split 3·4. If 4 belongs, split 2·2. The notation (d) denotes all ring multiples of d.'],
      takeaway:['候选恰为 (2) 与 (3)。每个候选都满足素性，下面还要核对两者确实极大。','The only candidates are (2) and (3). Their finite divisibility tests give primality; it remains to check maximality.'],
      binders:'(P : Ideal (Fin 12)) (prime : PrimeIdeal P)',goal:'(∀ x, P.mem x ↔ (principalIdeal (2:Fin 12)).mem x) ∨ (∀ x, P.mem x ↔ (principalIdeal (3:Fin 12)).mem x)',
      steps:['rcases prime.2 3 4 P.zero with three | four','right','exact bezoutOrMultiple 3 clockThreeTest P prime.1 three','rcases prime.2 2 2 four with two | two','left','exact bezoutOrMultiple 2 clockTwoTest P prime.1 two','left','exact bezoutOrMultiple 2 clockTwoTest P prime.1 two'],invalid:['left\nintro x\nexact prime.1'],
    },
    {
      name:'maximalFromBezoutTable',title:['怎样用一张表验证极大性？','How does a Bézout table certify maximality?'],
      intro:['给定真理想 (d)。表中每个 x 或者是 d 的倍数，或者有 rx+sd=1。假定一个真理想 J 包含 (d)。要证明 J⊆(d)，先把生成元 d 送入 J。','Assume (d) is proper and every x is either a multiple of d or satisfies rx+sd=1. For any larger proper ideal J, first put d in J, then prove J⊆(d).'],
      hint:['对 J 使用 bezoutOrMultiple。最后取成员等价式的正向。','Use bezoutOrMultiple with J and take the forward direction of membership.'],
      takeaway:['当两个生成元能凑出 1 时，它们不能同时属于真理想。','Two generators that combine to make 1 cannot both lie in a proper ideal.'],
      binders:'(d : Fin 12) (proper : ProperIdeal (principalIdeal d)) (tests : BezoutTest12 d)',goal:'MaximalIdeal (principalIdeal d)',
      steps:['constructor','exact proper','intro J incl jp x hx','have hd := incl d (generatorBelongs d)','exact (bezoutOrMultiple d tests J jp hd x).mp hx'],invalid:['exact proper'],
    },
    {
      title:['验证两个候选都成立','Verify both candidates'],
      intro:['找全候选后还要逐个验证。模 12 的乘法表给出了 2、3 各自的整除乘积测试和 Bézout 测试。为两个理想分别提交素性和极大性的证明。','After finding the candidates, verify both. The finite multiplication table supplies prime divisibility and Bézout tests for 2 and 3. Establish both primality and maximality for each ideal.'],
      hint:['素性需要真理想与乘积判据。极大性可以直接用上一关证成的准则。','Primality needs properness and the product criterion. Use the preceding criterion for maximality.'],
      takeaway:['Spec(Z/12) 有两个点，(2) 和 (3)，而且它们都极大。这个环在素谱世界会重新出现。','Spec(Z/12) has two points, (2) and (3), and both are maximal. This ring will return in the spectrum world.'],
      goal:'(PrimeIdeal (principalIdeal (2:Fin 12)) ∧ MaximalIdeal (principalIdeal (2:Fin 12))) ∧ (PrimeIdeal (principalIdeal (3:Fin 12)) ∧ MaximalIdeal (principalIdeal (3:Fin 12)))',
      steps:['constructor','constructor','exact ⟨twoProper, twoSplits⟩','exact maximalFromBezoutTable 2 twoProper clockTwoTest','constructor','exact ⟨threeProper, threeSplits⟩','exact maximalFromBezoutTable 3 threeProper clockThreeTest'],invalid:['constructor\nexact twoSplits'],
    },
  ],
});
