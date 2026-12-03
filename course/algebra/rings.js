import {extensionWorld, factsOf} from './extension-world.js';
import {ringLaws, unitLaws} from './ring-laws.js';

const ring = '{R : Type} [RingLaws R]';
const unital = ring + ' [RingWithOne R]';
const domain = unital + ' [DomainLaws R]';

export const ringsWorld = extensionWorld({
  key:'rings', title:['从加法群到环','From an additive group to a ring'],
  description:['在熟悉的加法群上加入乘法。用两条分配律解释零与负号，再检验偶整数环有没有乘法单位元。',
    'Add multiplication to an additive group. Use both distributive laws to understand zero and signs, then test the even integers for an identity.'],
  position:[90,10], requires:['group'], prelude:ringLaws, lessons:[
    {
      title:['同一个钟面，两种运算','Two operations on one clock'],
      intro:['模 6 的钟面已经有加法。现在把两个读数相乘，再取余数。选两个非零的读数，使它们的积回到 0。这样的现象在整数里发生过吗？','The six-hour clock already has addition. Now multiply two readings and take the remainder. Choose two nonzero readings whose product lands on zero. Could that happen in the integers?'],
      hint:['试着把 6 拆成两个都小于 6 的因子。填好两个见证后才核算。','Factor 6 into two smaller positive integers. Enter both witnesses before checking the arithmetic.'],
      takeaway:['同一个集合可以同时带有加法和乘法。不同的非零输入相乘可能归零。','One set can carry both addition and multiplication. Nonzero factors can have zero product.'],
      goal:'∃ a b : Fin 6, a ≠ 0 ∧ b ≠ 0 ∧ a*b=0', steps:['use 2','use 3','decide'],alternatives:[{title:['交换两个因子','Swap the two factors'],note:['模 6 的乘法交换，3 和 2 也给出零乘积。','Multiplication modulo six commutes, so 3 and 2 also give a zero product.'],steps:['use 3','use 2','decide']}],invalid:['use 1\nuse 5\ndecide'],
    },
    {
      title:['左右分配各用哪条公理？','Distribute from each side'],
      intro:['环的加法构成阿贝尔群，乘法满足结合律，两侧的乘法分别对加法分配。目标要求把 a 乘在和的左边和右边分别展开。','In a ring, addition is an abelian group, multiplication is associative, and multiplication distributes over addition on both sides. Expand a product with a on each side of a sum.'],
      hint:['用 constructor 分开两项。观察每一项中括号在乘号的哪一侧。','Split the conjunction with constructor. Inspect which side of the product contains the sum.'],
      takeaway:['两侧的因子顺序都保留。环的公理允许乘法不交换。','Both expansions preserve the order of the factors. Ring axioms allow noncommutative multiplication.'],
      binders:ring+' (a b c : R)',goal:'a*(b+c)=a*b+a*c ∧ (b+c)*a=b*a+c*a',steps:['constructor','exact RingLaws.mul_add a b c','exact RingLaws.add_mul b c a'],invalid:['constructor\nexact RingLaws.add_mul b c a'],
    },
    {
      name:'ringMulZero', title:['为什么乘零会归零？','Why does a times zero vanish?'],
      intro:['设 x=a·0。分配律把 a·(0+0) 写成 x+x，同时 0+0=0。只用加法群已经学过的消去律，证明 x=0。','Write x=a·0. Distribute a·(0+0) to obtain x+x, and use 0+0=0 to obtain x. Use additive cancellation to prove x=0.'],
      hint:['写出 a 对 0+0 的分配律。要消去一个 x，使目标成为 x+x=x+0。','Distribute a across 0+0. Before cancelling x, arrange the equality as x+x=x+0.'],
      takeaway:['a·0=0 是可以推出的定理。在没有乘法单位元的环里，证明也成立。','The absorbing law a·0=0 follows from the ring axioms, even in a ring without a multiplicative identity.'],
      binders:ring+' (a : R)',goal:'a*0=0',steps:['have twice := RingLaws.mul_add a (0:R) 0','rw [RingLaws.zero_add] at twice','apply cancelSum (a := a*0)','rw [ringAddZero]','exact twice.symm'],invalid:['exact RingLaws.zero_add a'],
    },
    {
      name:'ringZeroMul', title:['换到另一侧','Move zero to the other side'],
      intro:['一般环没有乘法交换律。现在让 (0+0) 位于 a 的左侧，找出另一条分配律并消去。','A general ring need not have commutative multiplication. This time place (0+0) on the left of a. Choose the other distributive law and cancel.'],
      hint:['展开 (0+0)·a。右边仍是两个相同的加数。','Expand (0+0)·a. The right side again consists of equal summands.'],
      takeaway:['0·a=0 和 a·0=0 分别来自两侧分配律。','The two distributive laws give 0·a=0 and a·0=0 separately.'],
      binders:ring+' (a : R)',goal:'0*a=0',steps:['have twice := RingLaws.add_mul (0:R) 0 a','rw [RingLaws.zero_add] at twice','apply cancelSum (a := 0*a)','rw [ringAddZero]','exact twice.symm'],invalid:['exact ringMulZero a'],
    },
    {
      name:'ringMulNeg', title:['乘上相反数','Multiply by an additive inverse'],
      intro:['猜想 a·(−b) 是 a·b 的相反数。把 a·b 加在等号两边，用刚得到的零乘积公式核对。','Conjecture that a·(−b) is the additive inverse of a·b. Add a·b on both sides, then use the absorbing law.'],
      hint:['在同一侧加上 a·b，反向使用分配律把左侧合为 a·(b+(−b))。','Apply cancellation with common summand a·b and reverse distributivity on the left.'],
      takeaway:['这个负号公式来自加法逆元与分配律，不需要乘法交换。','The sign rule follows from additive inverses and distributivity without commuting factors.'],
      binders:ring+' (a b : R)',goal:'a * (-b) = -(a*b)',steps:['apply cancelSum (a := a*b)','rw [← RingLaws.mul_add, ringAddNeg, ringMulZero, ringAddNeg]'],invalid:['exact RingLaws.neg_add b'],
    },
    {
      title:['偶整数能继承哪些运算？','Which operations stay inside the even integers?'],
      intro:['EvenInteger a 表示 2 整除 a。要把整数环的加法、取负和乘法限制到偶整数上，先证明这三种运算的结果仍是偶整数。零已经在其中。','EvenInteger a means that 2 divides a. To restrict addition, negation and multiplication to even integers, prove that each result is even. Zero already belongs to the set.'],
      hint:['用 constructor 拆分三项。整除对加法、取负及乘上任意整数分别有现成的引理。','Split the three obligations. Divisibility is preserved by addition, by negation and by multiplying by any integer.'],
      takeaway:['运算封闭后，结合律、交换加法和分配律直接继承自整数。因此偶整数在通常加乘下构成环。','Once the operations close, associativity, commutative addition and distributivity are inherited from the integers. This gives the ring of even integers.'],
      binders:'(a b : Int) (ha : EvenInteger a) (hb : EvenInteger b)',goal:'EvenInteger (a+b) ∧ EvenInteger (-a) ∧ EvenInteger (a*b)',
      steps:['constructor','exact Int.dvd_add ha hb','constructor','exact Int.dvd_neg.mpr ha','exact Int.dvd_mul_of_dvd_left ha'],invalid:['constructor\nexact ha'],
    },
    {
      title:['偶整数环有乘法单位元吗？','Does the ring of even integers have a one?'],
      intro:['含幺环有一个对每个元素都起乘法单位作用的元素。假定偶整数 e 是这样的元素，让它乘 2。选定要消去的因子，再检验候选 e 是否为偶数。','A unital ring has a multiplicative identity for every element. Suppose an even e were such an identity. Multiply it by 2, cancel a factor, and check the parity of the candidate.'],
      hint:['e·2=2=1·2。用整数乘法消去右因子 2。','You have e·2=2=1·2. Cancel the nonzero integer factor 2 on the right.'],
      takeaway:['连左单位元都不存在。这个例子说明何时需要额外假定环含幺。','There is no left identity, hence no two-sided identity. Results about units need the extra hypothesis of a multiplicative identity.'],
      binders:'',goal:'¬ ∃ e : Int, EvenInteger e ∧ ∀ a, EvenInteger a → e*a=a',
      prelude:'theorem oneNotEven : ¬ EvenInteger 1 := (by decide : ¬ (2:Int) ∣ 1)\ntheorem twoNonzero : (2:Int) ≠ 0 := by decide',
      steps:['apply Not.intro','rintro ⟨e, even, identity⟩','have atTwo := identity 2 (Int.dvd_refl 2)','have eq := Int.eq_of_mul_eq_mul_right twoNonzero (atTwo.trans (Int.one_mul 2).symm)','rw [eq] at even','exact oneNotEven even'],invalid:['use 0'],
    },
  ],
});

export const elementaryRingFacts = factsOf(ringsWorld,'ringMulZero','ringZeroMul','ringMulNeg');

export const domainWorld = extensionWorld({
  key:'domain',title:['单位、零因子、整环与域','Units, zero divisors, domains and fields'],
  description:['用零乘积检验消去律，用有限性把非零元的乘法变成双射，找出逆元。','Use zero products to test cancellation and finiteness to find inverses.'],
  position:[90,11], requires:['rings'], prelude:ringLaws, uses:elementaryRingFacts, afterUses:unitLaws, lessons:[
    {
      title:['同一个环中的单位和零因子','A unit and a zero divisor in the same ring'],
      intro:['在含幺环中，单位有双侧乘法逆元。非零元素若能与另一个非零元素相乘得到零，就给出零因子。在模 6 中分别替 5 找一个逆元，替 2 找一个非零的消灭因子。','A unit has a two-sided multiplicative inverse. A nonzero factor in a zero product of two nonzero elements is a zero divisor. Modulo 6, find an inverse of 5 and a nonzero annihilator of 2.'],
      hint:['两个空格的任务不同。分别让乘积成为 1 和 0。','The two witnesses serve different purposes. Aim for products 1 and 0, respectively.'],
      takeaway:['5 乘以 5 得 1，而 2 乘以 3 得 0。零因子会使它所在一侧的消去失败。','Five times five is one modulo 6, while two times three is zero. Zero divisors obstruct cancellation.'],
      goal:'∃ u v : Fin 6, 5*u=1 ∧ v≠0 ∧ 2*v=0',steps:['use 5','use 3','decide'],invalid:['use 3\nuse 5\ndecide'],
    },
    {
      name:'cancelUnitOnLeft',title:['怎样消去一个单位？','How can a unit be cancelled?'],
      intro:['给定 u·x=u·y，且 u 有双侧逆元。取出逆元 v，选定要从哪一侧乘 v，使 v 与 u 相邻。','Given u·x=u·y and a two-sided inverse v of u, decide on which side to multiply by v to bring the inverse pair together.'],
      hint:['对等式两边施加 z ↦ v*z。把括号向左挪动。','Apply z ↦ v*z to the equation and move the parentheses to the left.'],
      takeaway:['左消去使用左逆元。这个论证也适用于非交换环。','Left cancellation uses a left inverse. The argument works in noncommutative rings.'],
      binders:unital+' {u x y : R} (unit : TwoSidedUnit u) (h : u*x=u*y)',goal:'x=y',
      steps:['obtain ⟨v, uv, vu⟩ := unit','have eq := congrArg (fun z => v*z) h','simpa only [← RingLaws.mul_assoc, vu, RingWithOne.one_mul] using eq'],invalid:['exact h'],
    },
    {
      name:'domainLeftInjective',title:['从没有零因子到单射','From no zero divisors to injectivity'],
      intro:['整环是 1≠0 的交换含幺环，且乘积为零就有一个因子为零。固定非零的 a。若 ax=ay，把等式变成 a·(x−y)=0，证明乘以 a 是单射。','An integral domain is a nonzero commutative unital ring in which a zero product has a zero factor. For fixed nonzero a, turn ax=ay into a·(x−y)=0 to prove injectivity.'],
      hint:['用 x+(−y) 表示差。两个因子中哪一个已经知道非零？','Write the difference as x+(−y). Which of the two factors is already known to be nonzero?'],
      takeaway:['整环中任意非零因子都可消去，即使尚未知道它是否可逆。','In a domain, every nonzero factor can be cancelled before knowing whether it is invertible.'],
      binders:domain+' (a : R) (ha : a≠0)',goal:'Function.Injective (fun x : R => a*x)',
      steps:['intro x y same','change a*x=a*y at same','have zero := RingLaws.mul_add a x (-y)','rw [ringMulNeg, same, ringAddNeg] at zero','rcases DomainLaws.product_zero zero with az | diff','exact False.elim (ha az)','exact differenceZero diff'],invalid:['intro x y same\nexact same'],
    },
    {
      name:'ontoOnList',title:['有限性用在哪里？','Where does finiteness enter?'],
      intro:['表 table 将 A 的所有元素各列一次。单射 f 的像表没有重复，长度也等于原表。给定目标 y，若像表漏掉 y，就可以给满长的表再添一个不同的元素。把计数结论转为 y 的原像。','The table lists every element of A exactly once. The image list under an injection f has no repetitions and the same length. If it missed y, one more distinct entry would fit in a full list. Turn the counting argument into a preimage of y.'],
      hint:['cannotAddMissing 是有限表的计数引理。应用 List.mem_map.mp 取出所需原像。','Use cannotAddMissing, the counting lemma for a full list, then unpack membership with List.mem_map.mp.'],
      takeaway:['有限集合到自身的单射必满射。整数上的 n ↦ 2n 提醒我们有限性不可省略。','An injection from a finite set to itself is surjective. Doubling on the integers shows the role of finiteness.'],
      binders:'{A : Type} (table : ElementList A) (f : A → A) (inj : Function.Injective f)',goal:'Function.Surjective f',
      steps:['intro y','have fresh := injectiveImageDistinct f inj table.distinct','have inside := cannotAddMissing table (table.items.map f) fresh (List.length_map f) y','obtain ⟨x, member, hit⟩ := List.mem_map.mp inside','use x','exact hit'],invalid:['intro y\nuse y\nrfl'],
    },
    {
      name:'finiteDomainUnit',title:['有限整环里的逆元藏在哪里？','Find the inverse in a finite domain'],
      intro:['域是每个非零元素都有乘法逆元的交换含幺环，且 1≠0。我们已有单射与满射这两步。对非零 a，要使 ab=1，应该取满射在哪个元素处的原像？','A field is a commutative unital ring with 1≠0 in which every nonzero element has an inverse. We now have injectivity and surjectivity. Which target of the surjection gives an inverse of a?'],
      hint:['从满射在 1 处的值中取出 b。交出 b 后分开左右逆元条件，另一个方向使用交换律。','Unpack the preimage of 1. Submit it as your witness, split the inverse laws and commute the factors for the second direction.'],
      takeaway:['有限、无零因子和交换性各有具体作用。我们已经证明每个有限整环都是域。','Finiteness, the absence of zero divisors and commutativity each had a role. Every finite integral domain is a field.'],
      binders:domain+' (table : ElementList R) (a : R) (ha : a≠0)',goal:'TwoSidedUnit a',
      steps:['have onto := ontoOnList table (fun x => a*x) (domainLeftInjective a ha)','obtain ⟨b, hit⟩ := onto 1','use b','constructor','exact hit','rw [DomainLaws.mul_comm b a]','exact hit'],invalid:['use a\nconstructor\nrfl'],
    },
    {
      title:['无限整环中的反例','An infinite domain with a nonunit'],
      intro:['整数构成无限整环。检验 2 有没有整数乘法逆元。如果 2b=1，整数 1 的奇偶性会发生什么？','The integers form an infinite domain. Can 2 have an integer inverse? If 2b=1, what would follow about the parity of 1?'],
      hint:['从逆元条件推出 2 整除 1，用整除的见证 b 给出矛盾。','The inverse equation would make 2 divide 1. Give b as the divisibility witness to obtain the contradiction.'],
      takeaway:['无零因子保证消去。整数 2 的例子表明只有消去还不足以推出逆元的存在。','No zero divisors ensures cancellation. The integer 2 shows that cancellation alone does not supply inverses.'],
      prelude:'theorem oneIsOdd : ¬ (2:Int) ∣ 1 := by decide',
      goal:'¬ TwoSidedUnit (2:Int)',steps:['apply Not.intro','rintro ⟨b, leftInv, rightInv⟩','apply oneIsOdd','use b','exact leftInv.symm'],invalid:['use 1'],
    },
  ],
});
