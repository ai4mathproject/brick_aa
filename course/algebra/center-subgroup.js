import {algebraWorld} from './lesson.js';
import {groupPrelude,subgroupSetDefinition} from './theory.js';
import {groupResults} from './foundations.js';

const center = `def Center {G : Type} [Group G] (x : G) : Prop := ∀ y, x*y=y*x`;
const group='{G : Type} [Group G]';
export const centerSubgroupLevels=algebraWorld({id:'algebra-center-subgroup', title:['中心也是子群','The center as a subgroup'],
  description:['把二面体群的中心计算推广成一般的子群结论。','Relate the center calculation to subgroup closure in any group.'],
  prelude:groupPrelude, uses:groupResults, afterUses:subgroupSetDefinition+'\n\n'+center, lessons:[
    {title:['中心的乘积仍与所有元素交换','A product of central elements is central'],name:'centerMul',
      intro:['已知 a 和 b 各自与每个 y 交换。只移动括号，再依次使用这两份条件。','Suppose a and b each commute with every y. Reassociate, then commute one factor at a time.'],
      hint:['先露出 b*y，再露出 a*y。','Expose b*y first, then a*y.'],takeaway:['与所有元素交换的条件对乘法封闭。','Commutation with every element survives multiplication.'],
      binders:group+' (a b : G) (ha : Center a) (hb : Center b)', goal:'Center (a*b)',
      steps:['intro y','rw [mul_assoc]', 'rw [hb y]', 'rw [← mul_assoc]', 'rw [ha y]', 'rw [mul_assoc]'],options:{exact:['ha','hb']},invalid:['exact ha']},
    {title:['证明中心是子群','Prove that the center is a subgroup'],
      intro:['用单位元律和上一关处理前两项。逆元那一项可在两边加同一个左因子，再使用交换条件。','Use the unit laws and the preceding result for the first two fields. For inverse closure, put the same left factor on both sides.'],
      hint:['目标是 a⁻¹*y=y*a⁻¹。左乘 a，然后让 a 与 y 交换。','The target is a⁻¹*y=y*a⁻¹. Multiply on the left by a, then commute a with y.'],
      takeaway:['Z(G) 由群的运算本身定义，并且是一个子群。','The elements of Z(G) form a subgroup under the original operation.'],
      binders:group,goal:'IsSubgroupSet (Center (G := G))',steps:['constructor','intro y','rw [one_mul, mul_one]', 'constructor',
        'intro a b ha hb','exact centerMul a b ha hb','intro a ha y','apply cancelLeft G a',
        'rw [← mul_assoc]', 'rw [mul_inv]', 'rw [one_mul]', 'rw [← mul_assoc]', 'rw [ha y]', 'rw [mul_assoc]', 'rw [mul_inv]', 'rw [mul_one]'],invalid:['constructor\nexact one_mul']},
    {title:['何时整个群都是中心？','When is the whole group central?'],
      intro:['把两个全称条件打开，在需要的元素上使用假设。','Open the two universal conditions and apply the hypothesis to the required elements.'],
      hint:['Center a 的输入就是要与 a 交换的元素。','Center a takes as input the element you want to commute with a.'],
      takeaway:['Z(G)=G 恰好刻画阿贝尔群。','The equality Z(G)=G characterizes abelian groups.'],
      binders:group,goal:'(∀ x : G, Center x) ↔ ∀ x y : G, x*y=y*x',steps:['constructor','intro h a b','exact h a b','intro h a b','exact h a b'],
      invalid:['constructor\nintro h a b\nexact h b a']},
  ]});
