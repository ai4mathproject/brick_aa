import {extensionWorld, factsOf} from './extension-world.js';
import {ringLaws} from './ring-laws.js';
import {elementaryRingFacts} from './rings.js';
import {residueLevels} from './residues.js';
import {clockRingInstances, ringMapping, clockProjection} from './ring-mapping-theory.js';

export const clockFacts = residueLevels.map(l=>l.provedTheorem).filter(f=>['clockAssoc','clockComm','clockInverse'].includes(f?.name));
const map = '{R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S)';

export const ringMapsWorld = extensionWorld({
  key:'ringmaps',title:['子环、环同态、核与像','Subrings, ring maps, kernels and images'],
  description:['比较内部运算封闭与吸收外部因子，沿环同态追踪零和逆元。','Compare closure under internal operations with absorption of outside factors. Track zero and negatives under a ring map.'],
  position:[240,13],requires:['rings','modring'],prelude:ringLaws,uses:[...elementaryRingFacts,...clockFacts],
  afterUses:[ringMapping,clockRingInstances,clockProjection].join('\n\n'),lessons:[
    {
      title:['对角线是理想吗？','Is the diagonal an ideal?'],
      intro:['在整数对中逐坐标加、减、乘。所有 (a,a) 构成子环，因为对角上的两个元素运算后仍在对角上。理想还须吸收环里任意元素的乘法。找一个外部因子，把一个对角元乘出对角线。','Add, subtract and multiply integer pairs coordinatewise. Pairs (a,a) form a subring because the internal operations preserve the diagonal. An ideal must also absorb multiplication by arbitrary ring elements. Find a multiplier that takes a diagonal element outside.'],
      hint:['可以选对角线上的乘法单位元，再想另一个因子的两个坐标应当怎样。','Try the multiplicative identity as the diagonal element. How should the coordinates of the other factor compare?'],
      takeaway:['子环的封闭性只比较内部的输入。双边理想还要分别吸收来自整个环的左右因子。','A subring is closed under its own inputs. A two-sided ideal also absorbs left and right multiplication from the entire ring.'],
      goal:'∃ r p : Int × Int, p.1=p.2 ∧ r.1*p.1 ≠ r.2*p.2',steps:['use (0,1)','use (1,1)','constructor','rfl','decide'],invalid:['use (1,1)\nuse (1,1)\nconstructor\nrfl\ndecide'],
    },
    {
      name:'ringMapZero',title:['同态把零送到哪里？','Where must a ring map send zero?'],
      intro:['环同态保持加法与乘法。即使没有要求它保持乘法单位元，加法条件已经决定了零的像。把保持加法的公式用在 0+0 上。','A ring map preserves sums and products. Whether or not it preserves a multiplicative identity, its additive law determines the image of zero. Apply that law to 0+0.'],
      hint:['模仿 a·0=0 的消去证明，将 f(0) 写成两个 f(0) 的和。','Use the cancellation pattern from a·0=0 after expressing f(0) as the sum of two copies of f(0).'],
      takeaway:['所有环同态都保持加法单位元。若要求保乘法单位元，还需说明 f(1)=1。','Every ring map preserves additive zero. For a unital map the extra condition is f(1)=1.'],
      binders:map,goal:'f.toFun 0=0',steps:['have twice := f.map_add 0 0','rw [RingLaws.zero_add] at twice','apply cancelSum (a := f.toFun 0)','rw [ringAddZero]','exact twice.symm'],invalid:['exact f.map_add 0 0'],
    },
    {
      name:'ringMapNeg',title:['同态保持相反数','A ring map preserves additive inverses'],
      intro:['展开 f(a+(−a))。这个和等于零，所以 f(−a) 必须是 f(a) 的相反数。','Expand f(a+(−a)). The sum vanishes, so f(−a) must be the additive inverse of f(a).'],
      hint:['在目标的两边加上 f(a)，再反向使用保持加法的公式。','Add f(a) on both sides and use preservation of addition backwards.'],
      takeaway:['给核取负时，可以把负号移到映射外。','To negate an element of a kernel, the minus sign can be moved outside the map.'],
      binders:map+' (a : R)',goal:'f.toFun (-a) = -(f.toFun a)',steps:['apply cancelSum (a := f.toFun a)','rw [← f.map_add, ringAddNeg, ringMapZero, ringAddNeg]'],invalid:['exact ringMapZero f'],
    },
    {
      name:'kernelAbsorb',title:['核能吸收哪一侧？','On which side does the kernel absorb?'],
      intro:['设 a 在 f 的核中，r 是任意环元素。要把两个可能次序的乘积送入核，需要使用哪两条零乘积公式？','Let a belong to the kernel of f and let r be arbitrary. Which two zero-product identities show that both possible orders of multiplication stay in the kernel?'],
      hint:['先把 ringKernel 展为“像等于零”。分别检查 r·a 和 a·r。','Unfold membership as an image equal to zero and check r·a and a·r separately.'],
      takeaway:['保持乘法和零的吸收律让核成为双边理想。加法、取负与零的封闭性来自同态的加法部分。','Preservation of products and the absorbing laws give both ideal absorption properties. The additive part supplies closure under addition, negation and zero.'],
      binders:map+' (r a : R) (h : ringKernel f a)',goal:'ringKernel f (r*a) ∧ ringKernel f (a*r)',
      steps:['change f.toFun a=0 at h','constructor','change f.toFun (r*a)=0','rw [f.map_mul, h, ringMulZero]','change f.toFun (a*r)=0','rw [f.map_mul, h, ringZeroMul]'],invalid:['constructor\nexact h'],
    },
    {
      name:'ringImageProduct',title:['像中的乘积从哪里来？','Which input produces a product in the image?'],
      intro:['已知 y 和 z 都在像中。挑出两个原像，自己填写一个元素作为 yz 的原像。','Given y and z in the image, extract preimages and supply an element whose image is yz.'],
      hint:['输入端应当采取哪一种运算？在保持乘法的等式中换入 y,z。','Which operation should be used on the inputs? Substitute y and z in the multiplication law.'],
      takeaway:['同态的像在乘法下封闭。把乘法换成加法或取负给出子环的其余条件。','Images are closed under multiplication. Addition and negation give the other subring conditions.'],
      binders:map+' {y z : S} (hy : ringImage f y) (hz : ringImage f z)',goal:'ringImage f (y*z)',
      steps:['obtain ⟨a, ha⟩ := hy','obtain ⟨b, hb⟩ := hz','use a*b','rw [f.map_mul, ha, hb]'],invalid:['obtain ⟨a, ha⟩ := hy\nuse a\nexact ha'],
    },
    {
      name:'kernelTwelveToFour',title:['找全十二格到四格投影的核','Find the entire kernel of the twelve-to-four projection'],
      intro:['project12 把模 12 的读数送到模 4 的读数。核的代表是 0、4、8。用整除证明这张名单已经找全。','The map project12 reduces a reading modulo 12 to one modulo 4. The kernel readings are 0, 4 and 8. Use divisibility to prove that the list is exhaustive.'],
      hint:['有限数相等可以比较自然数读数，余数为零当且仅当能整除。','Compare the natural representatives of finite residues. Remainder zero characterizes divisibility.'],
      takeaway:['核是由 [4] 生成的理想。商去核，就把十二格上投到同一读数的位置合并了。','The kernel is the ideal generated by [4]. Quotienting by it identifies precisely the readings with a common image.'],
      binders:'(x : Fin 12)',goal:'ringKernel project12 x ↔ 4 ∣ x.val',
      steps:['change reduce12 x=0 ↔ 4 ∣ x.val','rw [Fin.ext_iff]','constructor','exact Nat.dvd_of_mod_eq_zero','exact Nat.mod_eq_zero_of_dvd'],invalid:['constructor\nintro h\nexact h'],
    },
  ],
});

export const mapFacts = factsOf(ringMapsWorld,'ringMapZero','ringMapNeg','kernelAbsorb','ringImageProduct');
