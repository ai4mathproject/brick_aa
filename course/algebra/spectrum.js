import {extensionWorld,exercise} from './extension-world.js';
import {primeWorld} from './prime-ideals.js';
import {equipCoreRing} from './coefficient-rings.js';
import {primeSpectrum,spectrumStructure} from './spectrum-theory.js';

export const spectrumWorld=extensionWorld({key:'spectrum',title:['根理想、素谱与维数','Radicals, prime spectra and dimension'],description:['从幂零元和素理想链读出模十二这个环的点、闭集和维数。','Read the points, closed sets and dimension of the twelve-clock ring from nilpotents and prime chains.'],
  position:[395,21],requires:['prime-ideals','localization'],prelude:[primeWorld.levels.at(-1).prelude,equipCoreRing,primeSpectrum].join('\n\n'),lessons:[
    exercise(['从幂回到元素','√I 由某个正次幂落入 I 的元素组成。设素理想 P 包含 I。从 x∈√I 提取指数，再使用素性说明 x∈P。'],
      ['From a power back to an element','The radical of I consists of x with some positive power in I. If a prime P contains I, extract an exponent witnessing x in the radical and use primality.'],
      {binders:'{R : Type} [RingLaws R] [RingWithOne R] (I P : Ideal R) (prime : PrimeIdeal P) (inc : LiesIn I P) (x : R) (root : Radical I x)',goal:'P.mem x',hint:['先将 xⁿ 从 I 移入 P。primePowerMember 对指数归纳，逐次拆开末因子。','Move xⁿ from I into P. primePowerMember inducts on the exponent and splits the last factor.'],takeaway:['√I 包含于所有含 I 的素理想之交。一般的反向由素理想存在定理得到：在 R/I 中对 x 的幂局部化，找极大理想并拉回。','The radical lies in every prime containing I. For the general converse localize R/I at powers of x, choose a maximal ideal and pull it back.'],steps:['obtain ⟨n, positive, power⟩ := root','apply primePowerMember P prime x n','exact inc _ power'],invalid:['exact inc x root']}),
    exercise(['列出谱中的全部点','Spec(R) 的点是 R 的素理想，V(I) 是所有含 I 的素理想。先前已经分类 ℤ/12 的素理想。把逐元素的成员等价提升成理想本身的等式。'],
      ['List every point','The points of Spec(R) are its prime ideals. V(I) consists of primes containing I. Use the earlier twelve-clock classification to turn membership equivalences into actual equalities of ideals.'],
      {binders:'(P : Ideal (Fin 12)) (prime : PrimeIdeal P)',goal:'P=principalIdeal (2:Fin 12) ∨ P=principalIdeal (3:Fin 12)',hint:['按两个候选分类，再用 idealExt 比较理想。','Split the candidates, then compare ideals using idealExt.'],takeaway:['谱恰有 (2) 和 (3) 两点。两个理想有不同的剩余域，分别为 𝔽₂ 和 𝔽₃。','There are exactly two points, (2) and (3), with residue fields 𝔽₂ and 𝔽₃.'],steps:['rcases primesOfTwelve P prime with two | three','left','exact idealExt two','right','exact idealExt three'],invalid:['left\nrfl']}),
    exercise(['找全幂零元','幂零元的某个正次幂为零，因而属于每个素理想。模 12 中能同时成为 2 与 3 的倍数的读数只有 0 和 6。反向请给它们分别选一个能归零的指数。'],
      ['Find every nilpotent','Every nilpotent belongs to every prime. The only multiples of both 2 and 3 modulo twelve are 0 and 6. In the converse choose a vanishing exponent for each.'],
      {name:'nilClock12',binders:'(x : Fin 12)',goal:'Nilpotent x ↔ x=0 ∨ x=6',hint:['正向将两份素理想成员证据交给 commonMultiples12。反向要给正指数。','Supply both prime memberships to commonMultiples12. In reverse the selected exponent must be positive.'],takeaway:['幂零根理想是 {0,6}=(6)。6 是非零元，却在每个剩余域都变成零。','The nilradical is {0,6}=(6). Six is nonzero yet vanishes in both residue fields.'],
        steps:['constructor','intro h','exact commonMultiples12 x (nilInPrimes _ twoAndThreePrimes.1 x h) (nilInPrimes _ twoAndThreePrimes.2 x h)','rintro (rfl | rfl)','use 1','decide','use 2','decide'],invalid:['constructor\nintro h\nleft\nrfl']}),
    exercise(['为什么这两个点都是闭点？','点 P 的闭包是 V(P)。若 P 极大，则任何包含 P 的素理想 Q 仍为真，只能等于 P。证明这个等价式的两个方向。'],
      ['Why are both points closed?','The closure of P is V(P). If P is maximal, a prime Q containing it is still proper and must equal P. Prove the equivalence.'],
      {extend:spectrumStructure,binders:'(P Q : Ideal (Fin 12)) (p : PrimeIdeal P) (q : PrimeIdeal Q)',goal:'VanishingPoint P Q ↔ Q=P',hint:['用极大性得到反向包含，然后用 idealExt。','Use maximality for the opposite inclusion, then idealExt.'],takeaway:['两个点都是闭点，因为两个素理想都极大。','Both points are closed because both prime ideals are maximal.'],
        steps:['constructor','intro inc','have max := allPrimesMaximal12 P p','exact idealExt (fun x => ⟨max.2 Q inc q.1 x, inc x⟩)','rintro rfl','intro x h','exact h'],invalid:['constructor\nintro h\nrfl']}),
    exercise(['计算 Krull 维数','素理想严格链 P₀⊊⋯⊊Pₙ 的长度是 n；维数是这些长度的上确界。本谱非空。假设有正长度的链，用第一个严格包含找到矛盾。'],
      ['Compute the Krull dimension','A strict prime chain P₀⊊⋯⊊Pₙ has length n. Dimension is the supremum of these lengths. This spectrum is nonempty. Rule out a positive-length chain using its very first inclusion.'],
      {binders:'(n : Nat) (positive : 0<n) (C : PrimeChain (Fin 12) n)',goal:'False',hint:['取 k=0。极大性说明下一项已经包含于第一项，与严格包含的见证冲突。','Choose k=0. Maximality puts the next ideal inside the first, contradicting the strictness witness.'],takeaway:['ℤ/12 的 Krull 维数为 0；非零幂零元不会增加素理想链长。','The Krull dimension of ℤ/12 is zero. Its nonzero nilpotent adds no prime-chain length.'],
        steps:['let k : Fin n := ⟨0, positive⟩','obtain ⟨inc, x, above, below⟩ := C.grows k','have max := allPrimesMaximal12 _ (C.prime k.castSucc)','exact below (max.2 _ inc (C.prime k.succ).1 x above)'],invalid:['exact positive']}),
  ],
});
