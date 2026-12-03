import {extensionWorld,exercise} from './extension-world.js';
import {fieldPrelude} from './simple-extensions.js';
import {modRingWorld} from './residue-rings.js';
import {idealDefinitions} from './prime-ideal-theory.js';
import {residueTheory} from './residues.js';
import {isoConstructor} from './factor-ring-theory.js';
import {localizationPairs,twoLocalizations,crossForLocalization,localizationMaps,localIntegers,maximalLocal,localResidueField} from './localization-theory.js';
const arithmetic=modRingWorld.levels.find(l=>l.provedTheorem?.name==='clockFieldIffPrime').prelude;
const zeroExample=`def powersOfTwo6 : MultiplicativeSet (Fin 6) where
  mem x := x=1 ∨ x=2 ∨ x=4
  one := Or.inl rfl
  mul := by decide
def overOne6 (x : Fin 6) : LocalPair powersOfTwo6 := ⟨x,1,Or.inl rfl⟩`;
export const localizationWorld=extensionWorld({key:'localization',title:['局部化、局部环与剩余域','Localization, local rings and residue fields'],
  description:['选择成为单位的分母，追踪零因子，然后求 Z 在素数处的唯一极大理想与剩余域。','Choose denominators to invert, track zero divisors, and compute the maximal ideal and residue field of the integers at a prime.'],position:[90,18],requires:['fractions','prime-ideals'],prelude:[fieldPrelude,isoConstructor,idealDefinitions,localizationPairs].join('\n\n'),lessons:[
    exercise(['倒过来的元素能让谁变成零？','S 是含 1 且对乘法封闭的集合。在 S⁻¹R 里 a/s=b/t 表示存在 u∈S 使 uat=ubs。在模 6 中令 2 可逆。选择一个允许的 u，说明非零的 3 在局部化中变为 0。','允许的乘子是 1、2、4。试找会消掉 3 的一个。','引入额外乘子正是为了在有零因子的环上正确描述分数相等。'],
      ['Can inversion make a nonzero element vanish?','A multiplicative set S contains one and is closed under products. In S⁻¹R equality a/s=b/t means some u∈S satisfies uat=ubs. Invert 2 modulo six and choose u to show that 3 becomes zero.','The allowed multipliers are 1, 2 and 4. Find one annihilating 3.','The extra multiplier gives the right equality when the ring has zero divisors.'],
      {prelude:zeroExample,goal:'LocalEqual powersOfTwo6 (overOne6 3) (overOne6 0)',steps:['use 2','constructor','exact Or.inr (Or.inl rfl)','rfl'],invalid:['use 1\nconstructor\nexact Or.inl rfl\nrfl']}),
    exercise(['两次分数相等怎样连接？','设 u 见证 a=b，v 见证 b=c。不能消掉中间分母，因为它在原环中可能是零因子。保留它，选新的乘子来证明 a=c。','乘子用 uv 乘中间分母。crossForLocalization 将两条交叉相乘等式分别乘上所缺的因子。','这个做法直接证明传递性，在没有消去律时仍然有效。'],
      ['Compose two fraction equalities','Suppose u witnesses a=b and v witnesses b=c. The middle denominator might be a zero divisor in the original ring. Keep it and choose a new multiplier for a=c.','Multiply uv by the middle denominator. Scale each cross equation by its missing factors.','This proves transitivity without cancellation.'],
      {name:'localTransitivity',extend:crossForLocalization,
        binders:'{R : Type} [CommRing R] (S : MultiplicativeSet R) {a b c : LocalPair S} (ab : LocalEqual S a b) (bc : LocalEqual S b c)',goal:'LocalEqual S a c',
        steps:['obtain ⟨u, hu, h⟩ := ab','obtain ⟨v, hv, k⟩ := bc','use (u*v)*b.den','constructor','exact S.mul (S.mul hu hv) b.admissible','exact crossForLocalization a b c u v h k'],invalid:['use b.den\nconstructor\nexact b.admissible\nrfl']}),
    exercise(['局部化的泛性质','设 f 把 S 的每个元素都送到单位。已构造的延拓把 a/s 送到 f(a)f(s)⁻¹，并保持加乘。若另一延拓 g 在 R 上与 f 一致，利用 (a/s)·s=a，证明两种取值相同。'],
      ['The universal property of localization','Suppose f sends every member of S to a unit. The descended formula sends a/s to f(a)f(s)⁻¹ and preserves sums and products. If a competing map agrees on R, use (a/s)·s=a to prove uniqueness.'],
      {extend:localizationMaps+'\n\ntheorem candidateClears {R T : Type} [CommRing R] [CommRing T] {S : MultiplicativeSet R} {f : RingMap R T} (I : InvertDenominators S f) (p : LocalPair S) : localValue I p*f.toFun p.den=f.toFun p.num := by\n  rw [localValue, Semiring.mul_assoc, CommSemiring.mul_comm (I.inv _ _), I.undo, Semiring.mul_one]',binders:'{R T : Type} [CommRing R] [CommRing T] {S : MultiplicativeSet R} {f : RingMap R T} (I : InvertDenominators S f) (g : Localization S → T) (agrees : ∀ a,g (localClass S (localBase S a))=f.toFun a) (product : ∀ x y,g (localMultiply x y)=g x*g y) (p : LocalPair S)',goal:'g (localClass S p)=localValue I p',
        hint:['只消去已经有逆元的 f(s)。对清分母的等式两边施加 g。','Cancel only the known unit f(s) and apply g to the cleared equation.'],takeaway:['当 R 是整环且 S 为全部非零元时，这就是分式域的泛性质。','For a domain and all nonzero denominators, this specializes to the fraction-field universal property.'],
        steps:['apply canCancelUnit (I.undo p.den p.admissible)','have eq := congrArg g (clearLocalDen p)','rw [product, agrees, agrees] at eq','exact eq.trans (candidateClears I p).symm'],invalid:['exact agrees p.num']}),
    exercise(['素数处究竟允许哪些分母？','ℤ[1/p] 只需倒入 p，可使用 p 的幂作分母。ℤ₍ₚ₎ 倒入所有没有被 p 整除的整数。设 x=a/b∈ℤ₍ₚ₎，且 x 不是单位。若 p 也不整除 a，交换 a,b 会怎样？证明 x 是 p 的倍数。'],
      ['Which denominators are allowed at a prime?','In ℤ[1/p] powers of p are allowed denominators. In ℤ₍ₚ₎ all integers not divisible by p may be inverted. For a nonunit x=a/b in the latter, what if p also does not divide a? Prove x is a multiple of p.'],
      {extend:arithmetic+'\n\n'+localIntegers,name:'localNonunit',binders:'{p : Nat} (prime : PrimeSize p) (x : LocalIntegers prime)',goal:'¬TwoSidedUnit x → (principalIdeal (localInteger prime (p:Int))).mem x',
        hint:['先取一个合法分母表示。若分子也合法，b/a 正是逆元。','Extract an admissible representation. If the numerator is admissible too, b/a is an inverse.'],takeaway:['恰当的单位判据是分子也不被 p 整除。非单位构成 (p)。','A fraction is a unit exactly when its numerator is also prime to p. The nonunits form (p).'],
        steps:['intro notUnit','obtain ⟨a, b, hb, eq⟩ := x.property','apply primeMultipleWhen prime x a b hb eq','apply Classical.byContradiction','intro ha','exact notUnit (fractionUnitWhen prime x a b hb eq ha)'],invalid:['intro h\nexact h']}),
    exercise(['唯一的极大理想','任何真理想都不能含有单位，而每个非单位都在 (p) 中。给任意真理想 J，证明 J⊆(p)。再解释为何极大理想只可能是 (p)。'],
      ['The unique maximal ideal','Proper ideals avoid units, and all nonunits belong to (p). Show that every proper J lies in (p). Why does this leave just one maximal ideal?'],
      {extend:maximalLocal,binders:'{p : Nat} (prime : PrimeSize p) (J : Ideal (LocalIntegers prime)) (proper : ProperIdeal J)',goal:'LiesIn J (principalIdeal (localInteger prime (p:Int)))',hint:['取任意 x∈J，先排除 x 是单位。','Choose any x in J and rule out it being a unit.'],takeaway:['(p) 自己是真理想，并包含所有真理想。因此它极大且唯一。这正是局部环的定义。','The proper ideal (p) contains every proper ideal, so is maximal and unique. This is a local ring.'],
        steps:['intro x member','apply localNonunit prime x','exact avoidsUnits J proper member'],invalid:['intro x h\nexact h']}),
    exercise(['算出剩余域','局部环除以唯一极大理想所得的域叫剩余域。模 p 时，合法分母 b 有逆元 u；a/b 和整数 au 属于同一类。给出从模 p 钟面到剩余域的环同构，并说明整数代表的像。'],
      ['Calculate the residue field','The residue field is the quotient by the unique maximal ideal. An allowed denominator b has an inverse u modulo p, so a/b and the integer au give the same residue. Build the ring isomorphism from the p-clock to the quotient.'],
      {extend:residueTheory+'\n\n'+localResidueField,binders:'(n : Nat) (prime : PrimeSize (n+1))',goal:'∃ e : RingIso (Fin (n+1)) (FactorRing (principalIdeal (localInteger prime ((n+1:Nat):Int)))), ∀ x,e.toFun x=localResidue prime x.val',
        hint:['residueFieldMap 取整数代表再投影。单射来自整数差被 p 整除，满射来自上面的 Bézout 约分。','Use the map taking an integer representative to its class. Divisibility of differences gives injectivity; Bézout reduction gives surjectivity.'],takeaway:['ℤ₍ₚ₎/(p)≅𝔽ₚ。商映射将 a/b 送到 [a][b]⁻¹。','The residue field of ℤ₍ₚ₎ is 𝔽ₚ, sending a/b to [a][b]⁻¹.'],
        steps:['use asRingIso (residueFieldMap n prime) (residueFieldInjective n prime) (residueFieldSurjective n prime)','intro x','rfl'],invalid:['use residueFieldMap n prime']}),
    exercise(['ℤ[1/2] 和 ℤ₍₂₎ 可以用同样的分母吗？','检验 1/3。若分母允许任意奇数，可以给出一份合法表示；若只允许 2 的幂，1/3=a/2ᵏ 会推出 3 整除 2ᵏ。分别证明。'],
      ['Do ℤ[1/2] and ℤ₍₂₎ allow the same denominators?','Test 1/3. Give an admissible fraction when odd denominators are allowed. If only powers of two are permitted, 1/3=a/2ᵏ would force 3 to divide 2ᵏ. Prove both statements.'],
      {extend:twoLocalizations,prelude:'theorem thirdOdd : denominatorAt 2 3 := (by decide : ¬(2:Int)∣3)',goal:'AtPrime 2 thirdRat ∧ ¬invertTwoOnly thirdRat',hint:['正向选分子 1、分母 3。反向从假想的 2 的幂分母提取 k 和整数分子。','Use numerator one and denominator three. In the other direction extract the exponent and numerator of the putative representation.'],takeaway:['在素理想 (2) 处局部化会倒入 3，而只倒入 2 的环没有 1/3。','Localization at (2) inverts three, whereas inverting only two does not produce 1/3.'],steps:['constructor','use 1','use 3','exact ⟨thirdOdd, oneThirdTimesThree⟩','rintro ⟨k, a, eq⟩','exact thirdCannotUseTwos k a eq'],invalid:['constructor\nuse 1\nuse 2\nconstructor\nexact thirdOdd']}),
  ],
});
