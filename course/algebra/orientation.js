import {algebraWorld} from './lesson.js';
import {dihedralPrelude} from './dihedral-theory.js';

export const orientationLevels=algebraWorld({id:'algebra-orientation',title:['读出翻转标志','Read the flip flag'],
  description:['用一个满同态识别旋转子群。','Recognize the rotations as a kernel.'],prelude:dihedralPrelude,lessons:[
    {title:['复合两个动作会不会翻转？','The orientation of a composite'],intro:['读取坐标的第二项。验证两个动作复合时，这一项按异或运算。','Read the second coordinate. Check that composing two motions combines these bits by XOR.'],
      hint:['用 rfl 查看乘法定义，再为任意标志 e 选取原像。','Use the multiplication rule, then choose a preimage for either flag.'],
      takeaway:['定向标志给出从 Dₙ 到 C₂ 的满同态。','Orientation gives a surjective homomorphism from Dₙ to C₂.'],
      binders:'(n : Nat) [NeZero n]',goal:'(∀ a b : Dih n, (a*b).2 = xor a.2 b.2) ∧ Function.Surjective (fun x : Dih n => x.2)',
      steps:['constructor','intro a b','rfl','intro e','exact ⟨(0, e), rfl⟩'],options:{exact:['⟨(0, false), rfl⟩']},invalid:['constructor\nintro a b\nrfl\nintro e\nexact ⟨(0,false), rfl⟩']},
    {title:['计算定向同态的核','Identify the orientation kernel'],intro:['给定 g，证明翻转标志为单位元 false 当且仅当 g 是一个旋转。','Show that the flip flag equals its identity false precisely for rotations.'],
      hint:['如果标志为 false，第一坐标给出旋转量。','For flag false, the first coordinate is the rotation amount.'],
      takeaway:['旋转子群是核，因而正规。固定轴的两元素反射子群要单独检验。','Rotations form a kernel, hence a normal subgroup. A reflection subgroup requires its own test.'],
      binders:'{n : Nat} [NeZero n] (g : Dih n)',goal:'g.2 = false ↔ ∃ i : Fin n, g = dRot i',
      steps:['constructor','intro h','refine ⟨g.1, ?_⟩','apply Prod.ext','rfl','exact h','intro e','obtain ⟨i, rfl⟩ := e','rfl'],invalid:['constructor\nintro h\nexact ⟨0,rfl⟩']},
  ]});
