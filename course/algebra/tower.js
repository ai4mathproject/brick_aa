import {algebraWorld} from './lesson.js';
import {generalQuotientLevels,quotientFoundation} from './general-quotients.js';
import {intersectionTheory,restrictBinders,restrictGoal,restrictSteps,secondFactorDef,towerData,inverseTower} from './tower-theory.js';

const title=['第二、第三同构定理与对应','The second and third isomorphism theorems and correspondence'];
const description=['用具体映射识别子群的商、商群的商以及商群中的子群。','Identify subgroups, iterated quotients and the subgroup correspondence using explicit maps.'];
const base={id:'algebra-tower',title,description};
const already=generalQuotientLevels.filter(l=>l.provedTheorem && l.id!=='algebra-quotient-general-2').map(l=>l.provedTheorem);
const group='{G : Type} [Group G]';
const hn=group+' (H : CourseSubgroup G) (N : NormalSub G)';
const nm=group+' (N M : NormalSub G) (le : Coarser N M)';
const normal=group+' (N : NormalSub G)';
const ql=(number,title,intro,hint,takeaway,binders,goal,steps,wrong,options={},name)=>({number,title,intro,hint,takeaway,binders,goal,steps,options,invalid:[wrong],name});
const first=algebraWorld({...base,prelude:quotientFoundation,uses:already,afterUses:intersectionTheory,lessons:[
  ql(1,['限制投影后，两个 H 元素何时相等？','Restrict the coset test to H'],
    ['在 H 内取商时，关系的见证必须也属于 H。用 a⁻¹*b 把外部的见证带回 H。','A witness inside H must itself belong to H. Recover the outside witness as a⁻¹*b.'],
    ['若 a*k=b，将 b 在 H 内的条件左乘 a 的逆，再消去 a。','If a*k=b, multiply b by the inverse of a inside H and cancel a.'],
    ['限制投影的核就是 H 与 N 的交。','The kernel of the restricted projection is the intersection.'],
    restrictBinders,restrictGoal,restrictSteps,'constructor\nintro h\nexact h',{exact:['a.property']},'restrictRelation'),
  ql(2,['HN 的陪集由谁代表？','Represent the cosets of HN'],
    ['给定 h∈H、n∈N。证明 hn 的 N 陪集有 H 中的代表。','For h in H and n in N, represent the coset of hn by a member of H.'],
    ['选择 h。等式所需的同陪集见证就是 n。','Choose h, then use n as the witness for equality of classes.'],
    ['每个 hn 的类都有 H 中的代表；每个 h 也可写成 h*1。','Each hn has such a representative, and each h equals h*1.'],
    hn+' (h : Members H) (n : G) (inside : N.mem n)','representedByH H N (project N (h.val * n))',
    ['use h','apply (project_eq N _ _).mpr','use n', 'constructor', 'exact inside', 'rfl'],'exact h.property'),
]});
const restricted=first[0].provedTheorem;
const second=algebraWorld({...base,prelude:quotientFoundation+'\n\n'+intersectionTheory,uses:[restricted],afterUses:secondFactorDef,lessons:[
  ql(3,['同一个像来自同一个交子群陪集','Recover the class in H'],
    ['对 H/(H∩N) 中两个输入做商归纳，然后比较 HN/N 中代表的底层陪集。','Induct on the two quotient inputs, then compare their underlying cosets in HN/N.'],
    ['用 Subtype.val 去掉像元素附带的成员证明，再反向使用 restrictRelation。','Use Subtype.val to forget membership, then work backwards through restrictRelation.'],
    ['限制后的商映射是单射。','The induced map on H is injective.'],
    hn,'Function.Injective (secondMap H N)',['intro u v','apply onRepresentativePairs u v','intro a b e',
      'apply (project_eq (meetNormal H N) a b).mpr','apply (restrictRelation H N a b).mpr',
      'apply (project_eq N a.val b.val).mp','exact congrArg Subtype.val e'],'intro a b h\nexact h',{},'secondInjective'),
  ql(4,['选择 H 中的代表证明满到 HN/N','Hit every coset of HN'],
    ['HN/N 中的类自带一个 H 中的代表。用它构造所需原像。','A class in HN/N has a representative in H. Use it to construct a preimage.'],
    ['拆开 z.property，再投影到 H/(H∩N)。','Unpack z.property, then project to H/(H∩N).'],
    ['满射的陪域是 HN/N。','The codomain of this surjection is HN/N.'],
    hn,'Function.Surjective (secondMap H N)',['intro z','obtain ⟨h, eq⟩ := z.property','use project (meetNormal H N) h','exact Subtype.ext eq'],
    'intro z\nexact ⟨1, rfl⟩',{},'secondOnto'),
  ql(5,['组装第二同构定理','Assemble the second isomorphism'],
    ['映射送 h(H∩N) 到 hN。复用单满性，再在代表元上证明它保乘。','Send h(H∩N) to hN. Reuse bijectivity and check multiplication on representatives.'],
    ['最后对两个类一起做商归纳，再用子类型外延性。','For the last field induct on both classes and use subtype extensionality.'],
    ['得到 H/(H∩N) ≅ HN/N。','This gives H/(H∩N) ≅ HN/N.'],
    hn,'Function.Injective (secondMap H N) ∧ Function.Surjective (secondMap H N) ∧ ∀ u v, secondMap H N (u*v) = prodMod H N (secondMap H N u) (secondMap H N v)',
    ['constructor', 'exact secondInjective H N', 'constructor', 'exact secondOnto H N','intro u v','apply onRepresentativePairs u v','intro a b','apply Subtype.ext','rfl'],'exact secondOnto H N'),
]});
const third=algebraWorld({...base,prelude:quotientFoundation,uses:already,afterUses:towerData+'\n\n'+inverseTower,lessons:[
  ql(6,['哪一层投影可以往下走？','Pass from the finer quotient to the coarser'],
    ['N 包含在 M 中。若两个元素给出同一 N 类，选择见证证明它们也给出同一 M 类。','Suppose N is contained in M. Transfer the witness from equality modulo N to equality modulo M.'],
    ['同一个因子 k 可用 le 证明属于 M。','Use le to keep the same witness k inside M.'],
    ['这就是 [g]ₙ ↦ [g]ₘ 良定义的原因。','This makes the map [g]ₙ ↦ [g]ₘ well-defined.'],
    nm+' (a b : G) (e : project N a = project N b)','project M a = project M b',
    ['obtain ⟨k, hk, eq⟩ := (project_eq N a b).mp e','apply (project_eq M a b).mpr','use k', 'constructor', 'exact le k hk', 'exact eq'],'exact e'),
  ql(7,['计算中间映射的核','Identify the middle kernel'],
    ['证明 [a]ₙ 属于中间映射的核，当且仅当 a∈M。每个商类都有代表，因此这个子群正是 M/N。','Show that [a]ₙ lies in the kernel precisely when a belongs to M. These classes form M/N.'],
    ['在代表元上展开 middle 和 towerMap，再读出投影的核。','Evaluate middle and towerMap on a representative, then use the kernel of the projection.'],
    ['第二次取商要除去这些 M 的类。','These are the classes removed by the second quotient.'],
    nm+' (a : G)','(middle N M le).mem (project N a) ↔ M.mem a',
    ['change project M a = 1 ↔ M.mem a','exact projectKernel M a'],'exact projectKernel N a'),
  ql(8,['第三同构的两个往返','Undo the third-isomorphism map'],
    ['两个映射分别送 [[a]] 到 [a]，以及把 [a] 送回 [[a]]。分别检查两种往返。','The maps send [[a]] to [a] and [a] back to [[a]]. Verify both round trips.'],
    ['嵌套商的一侧要连续两次商归纳。','On the nested side, use quotient induction twice.'],
    ['显式的逆说明两边的陪集一一对应。','The inverse pairs the two sets of classes bijectively.'],
    nm,'(∀ x, thirdBack N M le (thirdMap N M le x) = x) ∧ (∀ y, thirdMap N M le (thirdBack N M le y) = y)',
    ['constructor','intro x','apply onRepresentatives x','intro q','apply onRepresentatives q','intro a','rfl','intro y','apply onRepresentatives y','intro a','rfl'],'constructor\nintro x\nrfl',{},'towerRoundTrips'),
  ql(9,['第三同构定理保持乘法','The third isomorphism respects products'],
    ['把两个往返等式转成单满性，再证明 [[a]][[b]] 的像。','Use the inverse to prove bijectivity, then compute the image of a product of double classes.'],
    ['最外层的两个代表元是 G/N 的元素，tower_mul 正好适用。','The outer representatives lie in G/N, exactly the inputs of tower_mul.'],
    ['得到 (G/N)/(M/N) ≅ G/M。','The result is (G/N)/(M/N) ≅ G/M.'],
    nm,'Function.Injective (thirdMap N M le) ∧ Function.Surjective (thirdMap N M le) ∧ PreservesMul (thirdMap N M le)',
    ['obtain ⟨leftInv, rightInv⟩ := towerRoundTrips N M le','constructor','intro a b h','rw [← leftInv a]', 'rw [← leftInv b]', 'rw [h]',
      'constructor','intro y','use thirdBack N M le y', 'exact rightInv y','intro u v','apply onRepresentativePairs u v','exact tower_mul N M le'],'exact tower_mul N M le'),
  ql(10,['像与原像的对应','Match a subset of the quotient with its preimage'],
    ['把商群的子集 T 拉回 G，然后再投影。证明所得集合恰好是 T。','Pull a subset T back to G, then project it. Recover T by using surjectivity.'],
    ['逆方向为 q 选择一个代表元。','In the reverse direction choose a representative of q.'],
    ['对应的一侧只需要投影满射。','This direction uses only surjectivity.'],
    normal+' (T : Factor N → Prop) (q : Factor N)','postSet N (preSet N T) q ↔ T q',
    ['constructor','intro e','obtain ⟨x, hx, eq⟩ := e','exact eq ▸ hx','intro hq','obtain ⟨x, eq⟩ := projectOnto N q',
      'use x', 'constructor','change T (project N x)','rw [eq]','exact hq','exact eq'],'constructor\nintro h\nexact h'),
  ql(11,['为什么子群必须包含 N？','Why must the subgroup contain N?'],
    ['设 H 包含 N。证明先投影 H 再拉回也正好得到 H，找出包含条件用在哪一步。','Let H contain N. Project H and pull back again. Identify exactly where containment is used.'],
    ['等类给出把 H 的代表 y 变成 x 的因子 k。H 同时包含 y 和 k。','Equality of classes supplies a factor k taking y to x. Both y and k belong to H.'],
    ['由代表元和封闭性得到另一侧的对应。','Coset representatives and closure give the reverse correspondence.'],
    normal+' (H : CourseSubgroup G) (containsN : ∀ k, N.mem k → H.mem k) (x : G)',
    'preSet N (postSet N H.mem) x ↔ H.mem x',
    ['constructor','intro e','obtain ⟨y, hy, eq⟩ := e','obtain ⟨k, hk, e⟩ := (project_eq N y x).mp eq',
      'rw [← e]','exact H.product hy (containsN k hk)','intro hx','use x', 'constructor', 'exact hx', 'rfl'],'constructor\nintro h\nexact h'),
]});
const correspondence=algebraWorld({...base,prelude:quotientFoundation,uses:already,afterUses:towerData+'\n\n'+inverseTower,lessons:[
  ql(12,['拉回一个商群的子群','Pull back a subgroup'],
    ['T 是 G/N 的子群。补全单位元、乘积及逆元三项条件，说明满足 T(πx) 的元素构成 G 的子群。','Pull the membership test of a subgroup T back along the projection. Verify the identity, product and inverse conditions.'],
    ['投影的单位、积和逆在代表元上直接计算。','The projection computes the identity, product and inverse directly on representatives.'],
    ['所得子群包含 N，因为核中的元素都映到单位元。','The pullback contains N since its elements project to the identity.'],
    normal+' (T : CourseSubgroup (Factor N))',
    'preSet N T.mem 1 ∧ (∀ a b, preSet N T.mem a → preSet N T.mem b → preSet N T.mem (a*b)) ∧ (∀ a, preSet N T.mem a → preSet N T.mem a⁻¹) ∧ ∀ k, N.mem k → preSet N T.mem k',
    ['constructor', 'exact T.unit', 'constructor','intro a b ha hb','exact T.product ha hb','constructor','intro a ha','exact T.inverse ha','intro k hk',
      'change T.mem (project N k)','rw [(projectKernel N k).mpr hk]','exact T.unit'],'exact T.unit'),
  ql(13,['把子群送到商群','Push a subgroup into the quotient'],
    ['为两个商类选 H 中的代表，用代表的乘积和逆证明像是子群。结合前两种往返等式，这就得到子群对应。','Use products and inverses of representatives from H to prove the image is a subgroup. Together with the two round trips this gives the subgroup correspondence.'],
    ['像中的见证是一个 H 成员和投影等式。','An image witness consists of an H member and a projection equation.'],
    ['在包含 N 的子群上，像与原像给出互逆的对应，并保持包含关系。','On subgroups containing N, image and preimage are inverse and preserve inclusion.'],
    normal+' (H : CourseSubgroup G)',
    'postSet N H.mem 1 ∧ (∀ u v, postSet N H.mem u → postSet N H.mem v → postSet N H.mem (u*v)) ∧ ∀ u, postSet N H.mem u → postSet N H.mem u⁻¹',
    ['constructor', 'use 1', 'constructor', 'exact H.unit', 'rfl', 'constructor','intro u v hu hv','obtain ⟨a, ha, rfl⟩ := hu','obtain ⟨b, hb, rfl⟩ := hv',
      'use a*b', 'constructor', 'exact H.product ha hb', 'rfl','intro u hu','obtain ⟨a, ha, rfl⟩ := hu','use a⁻¹', 'constructor', 'exact H.inverse ha', 'rfl'],'exact H.unit'),
]});
const clockBounds = `theorem bySix {n : Nat} (even : n%2=0) (third : n%3=0) : n%6=0 := by omega
theorem belowTwelveSix (x : Fin 12) (six : x.val%6=0) : x=0 ∨ x=6 := by
  have bound := x.isLt
  have two : x.val=0 ∨ x.val=6 := by omega
  exact two.imp (fun h => Fin.ext h) (fun h => Fin.ext h)`;
const clocks=algebraWorld({...base,prelude:clockBounds,lessons:[
  ql(14,['模十二的第二同构定理','The second isomorphism theorem modulo twelve'],
    ['在十二格钟面上 H 是偶数，N 是 3 的倍数。为 H 到模 3 钟面的三个读数选择偶数代表，然后检验其核恰为 H∩N。','On the twelve-hour clock H consists of evens and N of multiples of three. Choose even representatives of all three outputs modulo three and test their kernel.'],
    ['选择一个读成 1 的偶数和一个读成 2 的偶数。','Pick an even residue reading 1 and one reading 2.'],
    ['H∩N 是 {0,6}。商掉这两个元素后，H 的像是整个三格钟面。','The intersection is {0,6}. The image after quotienting H is the entire three-hour clock.'],
    '', '∃ a b : Fin 12, a.val % 2 = 0 ∧ a.val % 3 = 1 ∧ b.val % 2 = 0 ∧ b.val % 3 = 2 ∧ ∀ x : Fin 12, x.val % 2 = 0 → (x.val % 3 = 0 ↔ x = 0 ∨ x = 6)',
    ['use 4', 'use 2', 'constructor', 'rfl', 'constructor', 'rfl', 'constructor', 'rfl', 'constructor', 'rfl','intro x even','constructor','intro third','exact belowTwelveSix x (bySix even third)','rintro (rfl | rfl)','rfl','rfl'],'use 1\nuse 2\nconstructor\nrfl',{}),
  ql(15,['先模十二，再模四','Reduce modulo twelve, then modulo four'],
    ['从整数取模 12 得代表，再映到模 4。先证明直接取模 4 得到同一个数，再找出十二格中的核。','Reduce an integer modulo twelve, then modulo four. Compare with direct reduction and identify the kernel inside the twelve residues.'],
    ['先用 Int.emod_emod_of_dvd 把嵌套取余化为整除问题，给出 4 整除 12 的见证；核可以在十二个候选中逐项核对。','Use Int.emod_emod_of_dvd to reduce the equality to divisibility and supply a witness that 4 divides 12. Check membership in the kernel on the twelve residues.'],
    ['4ℤ/12ℤ 由类 0、4、8 组成；再商掉它得到 ℤ/4ℤ。','The classes 0, 4 and 8 form 4ℤ/12ℤ. Quotienting by them gives ℤ/4ℤ.'],
    '', '(∀ z : Int, (z % 12) % 4 = z % 4) ∧ ∀ x : Fin 12, x.val % 4 = 0 ↔ x = 0 ∨ x = 4 ∨ x = 8',
    ['constructor','intro z','apply Int.emod_emod_of_dvd', 'use 3', 'rfl','decide'],'constructor\nintro z\nrfl'),
]});
export const towerLevels=[...first,...second,clocks[0],...third.slice(0,4),clocks[1],...third.slice(4),...correspondence];
