import {exercise} from './extension-world.js';
import {idealCorrespondence} from './ideal-correspondence-theory.js';
import {quotientOnto} from './factor-ring-theory.js';
const nested='{R : Type} [RingLaws R] (I J : Ideal R) (le : IdealInclusion I J)';
export const idealCorrespondenceLessons=[
  exercise(['哪些理想可以降到商环？','若 I⊆J，a 与 b 模 I 同余就有 a∈J 当且仅当 b∈J。因此能用 [a]∈J/I 定义 J/I。反向从商理想 A 取原像。证明两个操作互逆：对原环取代表，对商环使用代表归纳。'],
    ['Which ideals descend?','If I⊆J, congruence modulo I preserves membership in J. This defines J/I by representatives. In reverse take the preimage of a quotient ideal A. Verify both round trips, using representatives for quotient elements.'],
    {extend:idealCorrespondence,binders:nested+' (A : Ideal (FactorRing I))',goal:'(∀ x,(upwardIdeal I (downwardIdeal I J le)).mem x ↔ J.mem x) ∧ ∀ q,(downwardIdeal I (upwardIdeal I A) (pullIncludes I A)).mem q ↔ A.mem q',
      hint:['第一项按定义相同，第二项先写作 q=[a]。原像含 I，因为每个理想都含零。','The first assertion holds by definition. In the second write q=[a]. The preimage contains I because every ideal contains zero.'],takeaway:['R/I 的理想与 R 中包含 I 的理想一一对应，且保留包含关系。','Ideals of R/I correspond, preserving inclusion, to ideals of R containing I.'],steps:['constructor','intro x','rfl','intro q','apply fromRepresentatives I q','intro a','rfl'],invalid:['constructor\nintro x\nrfl']}),
  exercise(['计算两次取商之间映射的核','I⊆J 时令 [a]ᵢ↦[a]ⱼ。给定一个类 q，要判断它是否在核中，先取 q 的代表。把在 R/J 里等于零的条件带回 J。'],
    ['Compute the kernel of the comparison map','For I⊆J send [a] modulo I to [a] modulo J. To test kernel membership, take a representative of q and translate vanishing in R/J back to membership in J.'],
    {name:'betweenKernel',binders:nested,goal:'kernelIdeal (betweenQuotients I J le)=downwardIdeal I J le',hint:['用 sameIdealByMembers 比较两个理想，回用自然投影的核判据。','Compare both ideals by membership and reuse the natural projection kernel.'],takeaway:['比较映射的核恰是 J/I。','The kernel is exactly J/I.'],steps:['apply sameIdealByMembers','intro q','apply fromRepresentatives I q','intro a','exact projectionKernel J a'],invalid:['rfl']}),
  exercise(['给商中的类选择原像','在 R/J 里给定一个类，选择其代表在 R/I 中的类。代表可以不唯一，满射只要求能找到一个。','先对目标类作代表归纳，再用 use 交出 [a]ᵢ。','从 R/I 到 R/J 的比较映射总是满射。'],
    ['Choose a preimage of a residue','Given a class in R/J use the same representative in R/I. A preimage need not be unique.','Induct on the target representative and supply [a] modulo I.','The comparison map R/I→R/J is surjective.'],
    {name:'betweenOnto',binders:nested,goal:'Function.Surjective (betweenQuotients I J le).toFun',steps:['intro q','apply fromRepresentatives J q','intro a','use classOf I a','rfl'],invalid:['intro q\nuse q\nrfl']}),
  exercise(['环的第三同构定理','在 R/J 中给定 [a]，在 R/I 中可以选择哪个原像？证明比较映射满射，再用第一同构定理，将已求出的核换成 J/I。'],
    ['The third isomorphism theorem for rings','Given [a] in R/J, choose a preimage in R/I. Use surjectivity and the first isomorphism theorem, then replace the computed kernel by J/I.'],
    {extend:quotientOnto,binders:nested,goal:'Nonempty (RingIso (FactorRing (downwardIdeal I J le)) (FactorRing J))',hint:['先建立满射。quotientOntoIso 给出核的商同构于整个目标，最后改写核。','First prove surjectivity. quotientOntoIso identifies the quotient by the kernel with the whole target; rewrite the kernel.'],takeaway:['(R/I)/(J/I)≅R/J。两个同构类的对应仍由同一个代表 a 决定。','(R/I)/(J/I)≅R/J. The same representative a determines its image in both quotients.'],
      steps:['obtain ⟨e, formula⟩ := quotientOntoIso (betweenQuotients I J le) (betweenOnto I J le)','rw [← betweenKernel I J le]','exact ⟨e⟩'],invalid:['exact ⟨betweenQuotients I J le⟩']}),
];
