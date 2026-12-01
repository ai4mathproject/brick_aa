import { algebraWorld } from './lesson.js';
import { dihedralWordPrelude, turnArithmetic } from './dihedral-theory.js';
import { dihedralLevels } from './dihedral.js';
import { groupResults } from './foundations.js';

const support = `def dLast {G : Type} [Group G] (S : G) (e : Bool) : G := if e then S else 1

def dImage {G : Type} [Group G] {n : Nat} (R S : G) (a : Dih n) : G :=
  dPower R a.1.val * dLast S a.2

theorem pAdd {G : Type} [Group G] (R : G) (a b : Nat) :
    dPower R (a+b) = dPower R a * dPower R b := by
  induction b with
  | zero => exact (mul_one _).symm
  | succ b ih =>
    change dPower R (a+b) * R = dPower R a*(dPower R b *R)
    rw [ih, mul_assoc]

theorem pMultiple {G : Type} [Group G] (R : G) (n : Nat) (period : dPower R n=1) :
    ∀ m, dPower R (n*m)=1 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, pAdd, ih, period, mul_one]

theorem pFlipMul {G : Type} [Group G] (S : G) (sq : S*S=1) (e f : Bool) :
    dLast S e * dLast S f = dLast S (xor e f) := by
  cases e <;> cases f
  · exact one_mul _
  · exact one_mul _
  · exact mul_one _
  · exact sq

theorem pShuffle {G : Type} [Group G] (a b c d t : G) (step : b*c=t*b) :
    (a*b)*(c*d)=(a*t)*(b*d) := by
  rw [mul_assoc, ← mul_assoc b, step, mul_assoc, mul_assoc]

theorem pMapUnit {G K : Type} [Group G] [Group K] (F : G → K) (h : ∀ a b, F (a*b)=F a*F b) : F 1=1 := by
  apply cancelLeft K (F 1)
  rw [← h, mul_one, mul_one]

theorem pMapPower {G K : Type} [Group G] [Group K] (F : G → K) (h : ∀ a b, F (a*b)=F a*F b) (g : G) :
    ∀ k, F (dPower g k) = dPower (F g) k := by
  intro k
  induction k with
  | zero => exact pMapUnit F h
  | succ k ih =>
    change F (dPower g k * g) = dPower (F g) k * F g
    rw [h, ih]

theorem pMapTail {G : Type} [Group G] {n : Nat} [NeZero n] (S : G)
    (F : Dih n → G) (h : ∀ a b, F (a*b)=F a*F b) (onS : F (dRef n)=S) (e : Bool) :
    F (dTail n e) = dLast S e := by
  cases e
  · exact pMapUnit F h
  · exact onS`;

const target = '{G : Type} [Group G]';
const data = target + ' {n : Nat} [NeZero n] (R S : G)';
const period = ' (period : dPower R n=1)';
const mirror = ' (sq : S*S=1) (mirror : (S*R)*S=R⁻¹)';
const relations = data + period + mirror;
const wordFacts = dihedralLevels.filter(l => l.provedTheorem?.name === 'turnPower').map(l => l.provedTheorem);

export const presentationLevels = algebraWorld({
  id: 'algebra-presentation',
  title: ['由生成元的像延拓同态', 'Extend a generator assignment'],
  description: ['给 r、s 选定两个像 R、S。用二面体群的定义关系检验并构造唯一延拓，再试一个让像群缩小的选择。',
    'Assign images R and S to r and s. Use the defining relations to construct the unique extension and test an assignment that collapses the image.'],
  prelude: dihedralWordPrelude+'\n\n'+turnArithmetic, afterUses: support, uses: [...groupResults, ...wordFacts],
  lessons: [
    {
      name:'pReduce',title:['取模会改变 R 的幂吗？','Check independence of the exponent representative'],
      intro:['要把 r 送到 R，指数用哪个模 n 代表应该无关。利用 Rⁿ=1，把 k 除以 n 后多出的整圈消去。','To send r to R, its image must be independent of the exponent representative. Use Rⁿ=1 and remove the complete cycles in k.'],
      hint:['将 k 写成 k%n + n*(k/n)。pMultiple 把完整周期的幂化为 1。','Write k as its remainder plus n times the quotient. The rule pMultiple handles full periods.'],
      takeaway:['候选的旋转像在相同剩余类上取值一致。','The proposed rotation image agrees on congruent exponents.'],
      binders:target+' (R : G) (n k : Nat)'+period,
      goal:'dPower R (k%n)=dPower R k',
      steps:['have h := pAdd R (k%n) (n*(k/n))','rw [Nat.mod_add_div] at h','rw [pMultiple R n period, mul_one] at h','exact h.symm'],
      options:{exact:['h','period']},invalid:['rfl'],
    },
    {
      name:'pResidueAdd',title:['两个旋转像如何相乘？','Multiply the images of two rotations'],
      intro:['在两个位移相加时会发生模 n 进位。检查用标准代表计算的旋转像仍保持这个乘法。','Adding two displacements may wrap modulo n. Check that images computed with canonical representatives still preserve the product.'],
      hint:['Fin.val_add 把标准代表展开为取余数，再用上一关。','Expand the residue with Fin.val_add and apply the previous level.'],
      takeaway:['i ↦ Rⁱ 给出旋转子群的保乘映射。','The assignment i ↦ Rⁱ preserves products of rotations.'],
      binders:target+' {n : Nat} (R : G)'+period+' (i j : Fin n)',
      goal:'dPower R (i+j).val = dPower R i.val * dPower R j.val',
      steps:['rw [Fin.val_add]', 'rw [pReduce R n _ period]','exact pAdd R _ _'],
      options:{exact:['period']},invalid:['exact period'],
    },
    {
      name:'pMove',title:['让 S 穿过一步 R','Move S past one R'],
      intro:['给定 S²=1 和 SRS=R⁻¹。将共轭关系改写成把 S 向右移过 R 的规则。','Suppose S²=1 and SRS=R⁻¹. Turn conjugation into a rule for moving S past R.'],
      hint:['反向改写右边的 R⁻¹，再令相邻的两个 S 抵消。','Expand R⁻¹ on the right using the relation backwards, then cancel the adjacent copies of S.'],
      takeaway:['现在任意目标群的元素都可以使用同样的移词法。','The same word move is now available for elements of an arbitrary target group.'],
      binders:target+' (R S : G)'+mirror,goal:'S*R=R⁻¹*S',
      steps:['rw [← mirror]', 'rw [mul_assoc (S*R)]','rw [sq, mul_one]'],
      options:{rw:['mirror']},invalid:['exact mirror'],
    },
    {
      name:'pPush',title:['让 S 穿过一串 R','Move S through a whole power'],
      intro:['用一步的移词规则归纳。每向右经过一个 R，左端的逆因子会多出一个。','Induct using the one-step move. Each R crossed on the right contributes another inverse factor on the left.'],
      hint:['归纳步先改写 S*Rᵏ，移动括号露出 S*R，再应用 move。','Rewrite S*Rᵏ by the induction hypothesis, reassociate to expose S*R, then use move.'],
      takeaway:['翻转整个幂时，所有旋转因子都变为反方向。','Moving the flip through a power reverses the rotation direction for each factor.'],
      binders:target+' (R S : G) (move : S*R=R⁻¹*S)',goal:'∀ k, S*dPower R k = dPower R⁻¹ k*S',
      steps:['apply Nat.rec','exact (mul_one _).trans (one_mul _).symm','intro k ih','change S*(dPower R k*R)=(dPower R⁻¹ k*R⁻¹)*S',
        'rw [← mul_assoc, ih]', 'rw [mul_assoc, move, ← mul_assoc]'],
      options:{exact:['move','ih']},invalid:['intro k\nrfl'],
    },
    {
      name:'pInvPowers',title:['撤销 k 次旋转','Undo k rotations'],
      intro:['证明 R 和 R⁻¹ 的两个同次幂相乘为 1。归纳步需要先让一对互逆因子相邻。','Show that matching powers of R and R⁻¹ multiply to the identity. In the induction step bring a pair of inverse factors together.'],
      hint:['R⁻¹ 与它自己的幂交换。利用 dCommPower 改变右侧乘积的次序。','R⁻¹ commutes with its own powers. Use dCommPower to change the order of the product on the right.'],
      takeaway:['取逆方向的幂给出了旋转像的逆元。','Powers in the opposite direction undo the image rotation.'],
      binders:target+' (R : G)',goal:'∀ k, dPower R k * dPower R⁻¹ k = 1',
      steps:['apply Nat.rec','exact mul_one _','intro k ih','change (dPower R k * R) * (dPower R⁻¹ k * R⁻¹) = 1',
        'rw [← dCommPower R⁻¹ R⁻¹ rfl k]','rw [mul_assoc, ← mul_assoc R]', 'rw [mul_inv, one_mul]', 'exact ih'],
      options:{rw:['inv_mul']},invalid:['intro k\nrfl'],
    },
    {
      name:'pNeg',title:['连接负号和逆元','Relate a negative residue to inverses'],
      intro:['目标群里的逆幂和剩余类 −i 有不同的写法。用左消去律和 i+(−i)=0 把两者识别。','An inverse power and a negative residue have different notation. Identify them using left cancellation and i+(−i)=0.'],
      hint:['选 Rⁱ 作共同左因子。等式的两边都应当化成单位元。','Choose Rⁱ as the common left factor. Both products should simplify to the identity.'],
      takeaway:['符号翻转可以直接在模 n 的坐标上计算。','A change of sign can be computed directly in the residue coordinate.'],
      binders:target+' {n : Nat} [NeZero n] (R : G)'+period+' (i : Fin n)',goal:'dPower R⁻¹ i.val = dPower R (-i).val',
      steps:['apply cancelLeft G (dPower R i.val)','rw [pInvPowers]', 'rw [← pResidueAdd R period, dNegCancel]', 'rfl'],
      options:{exact:['period']},invalid:['rfl'],
    },
    {
      name:'pCross',title:['分开不翻转与翻转两种情况','Distinguish the two orientations'],
      intro:['dLast S e 在标志为真时为 S，否则为单位元。证明把它右移时，旋转位移 i 恰好变成 dSign e i。','The tail dLast S e is S when the flag is true and the identity otherwise. Show that moving it to the right changes i to dSign e i.'],
      hint:['不翻转时只需单位元律；翻转时组合 pMove、pPush、pNeg。','Use identity laws in the unflipped case; combine pMove, pPush and pNeg in the flipped case.'],
      takeaway:['这正是二面体乘法中符号变化的来源。','This is the sign change in dihedral multiplication.'],
      binders:relations+' (e : Bool) (i : Fin n)',goal:'dLast S e * dPower R i.val = dPower R (dSign e i).val * dLast S e',
      steps:['cases e','exact (one_mul _).trans (mul_one _).symm','change S*dPower R i.val = dPower R (-i).val * S',
        'rw [pPush R S (pMove R S sq mirror)]','rw [pNeg R period]'],
      options:{exact:['mirror','sq']},invalid:['rfl'],
    },
    {
      name:'pMultiplicative',title:['证明正规形的取值保持乘法','Evaluation on normal forms preserves multiplication'],
      intro:['给正规形 (i,e) 赋值 Rⁱ 乘以对应的尾项 1 或 S，记为 dImage R S。检查该公式对两个任意正规形都保持乘法。','Assign the normal form (i,e) the value Rⁱ times the tail 1 or S. Prove the formula dImage R S preserves products of arbitrary normal forms.'],
      hint:['拆开位移之和与两个翻转的乘积。剩下的换序正是 pCross，可用 pShuffle 组合。','Expand addition of displacements and multiplication of flip tails. Use pShuffle with the pCross interchange.'],
      takeaway:['按坐标取值给出了一个真正的同态。','Evaluation in the coordinates defines a homomorphism.'],
      binders:relations,goal:'∀ a b : Dih n, dImage R S (a*b) = dImage R S a * dImage R S b',
      steps:['intro a b','change dPower R (a.1+dSign a.2 b.1).val * dLast S (xor a.2 b.2) = _',
        'rw [pResidueAdd R period, ← pFlipMul S sq]','symm','apply pShuffle','exact pCross R S period sq mirror a.2 b.1'],
      options:{exact:['sq','mirror']},invalid:['intro a b\nrfl'],
    },
    {
      name:'pUnique',title:['两个生成元决定整个同态','The generator images determine the homomorphism'],
      intro:['任意保乘映射 F 若在 r、s 上取指定值，便在 rⁱsᵉ 上完全确定。证明它等于按正规形计算的函数。','A product-preserving F with the specified generator values has a forced value on rⁱsᵉ. Prove it equals evaluation on normal forms.'],
      hint:['对 (i,e) 使用 dCoordinate，再把 dRot i 换成生成元的幂。保乘映射保持幂与尾项。','Use dCoordinate on (i,e), then express dRot i as a generator power. A multiplicative map preserves powers and the flip tail.'],
      takeaway:['存在性来自关系，唯一性来自生成元。','The relations supply existence; generation supplies uniqueness.'],
      binders:data+' (F : Dih n → G) (mult : ∀ a b, F (a*b)=F a*F b) (hr : F (dGen n)=R) (hs : F (dRef n)=S)',
      goal:'F=dImage R S',steps:['funext a','obtain ⟨i,e⟩ := a','change F (i,e) = dPower R i.val * dLast S e',
        'rw [dCoordinate i e, mult]','have form := turnPower (n := n) i.val','rw [Fin.ofNat_val_eq_self] at form',
        'rw [← form]', 'rw [pMapPower F mult, hr]', 'rw [pMapTail S F mult hs]'],
      options:{exact:['hr','hs']},invalid:['rfl'],
    },
    {
      title:['组装生成元–关系表示的泛性质','Assemble the universal extension'],
      intro:['若 R、S 满足二面体的三个关系，交出一个同态并证明它是生成元取这些值的唯一同态。','Given R and S satisfying the dihedral relations, exhibit the unique homomorphism assigning these values to the generators.'],
      hint:['选择 dImage R S。分别验证乘法和两个生成元上的值，最后调用 pUnique。','Choose dImage R S. Check multiplication, the two prescribed values and uniqueness with pUnique.'],
      takeaway:['满足关系的每个赋值都唯一延拓。像是由 R、S 生成的子群。','Every assignment satisfying the relations extends uniquely, with image generated by R and S.'],
      binders:relations+' (hn : 3 ≤ n)',
      goal:'∃ F : Dih n → G, (∀ a b, F (a*b)=F a*F b) ∧ F (dGen n)=R ∧ F (dRef n)=S ∧ ∀ T : Dih n → G, (∀ a b, T (a*b)=T a*T b) → T (dGen n)=R → T (dRef n)=S → T=F',
      steps:['use dImage R S', 'constructor', 'exact pMultiplicative R S period sq mirror', 'constructor',
        'change dPower R (1 : Fin n).val * 1 = R', 'rw [dAddOneVal hn]', 'exact (mul_one _).trans (one_mul R)',
        'constructor', 'exact one_mul S', 'intro T mult hr hs', 'exact pUnique R S T mult hr hs'],
      options:{exact:['period','sq','mirror']},invalid:['use (fun _ => 1)\nrfl'],
    },
    {
      prelude:'theorem turnDiffersFromFlip : dGen 4 ≠ dRef 4 := by decide',
      title:['满足关系的像可以小到什么程度？','How small can an image satisfying the relations be?'],
      intro:['把正方形的 r 和 s 都送到单位元。构造这个同态，再用两个不同的动作证明它不是单射。','Send both square generators to the identity. Construct the homomorphism and use two different motions to refute injectivity.'],
      hint:['常值函数即可。若它单射，从 r、s 的像相等推出 r=s，计算这两个坐标即可反驳。','Use the constant identity map. Injectivity would equate r and s because their images coincide; compute the two coordinates.'],
      takeaway:['同一组定义关系允许额外塌缩。给出满足关系的两个元素并不能单独证明目标群同构于二面体群。','An assignment satisfying the defining relations can collapse distinct elements. The assignment proves existence of a map; an isomorphism also requires bijectivity.'],
      binders:'',goal:'∃ F : Dih 4 → Dih 4, (∀ a b, F (a*b)=F a*F b) ∧ F (dGen 4)=1 ∧ F (dRef 4)=1 ∧ ¬ Function.Injective F',
      steps:['use (fun _ => 1)', 'constructor', 'intro a b', 'exact (mul_one 1).symm', 'constructor', 'rfl',
        'constructor', 'rfl', 'intro inj', 'have bad : dGen 4 = dRef 4 := inj rfl', 'exact turnDiffersFromFlip bad'],
      options:{exact:['inj','bad']},invalid:['use id\nintro a b\nrfl\nrfl'],
    },
  ],
});
