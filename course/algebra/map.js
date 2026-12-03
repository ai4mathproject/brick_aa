import {laterWorlds} from './later.js';

// Board coordinates are [horizontal position, prerequisite layer].
export const worlds = [
  ['tools','证明入门：先学积木','First proofs and tactics','从读目标开始，练习改写、分类、证据和归纳。','Read a goal, then practice rewriting, cases, witnesses and induction.',240,0],
  ['group','从二元运算到群','From binary operations to groups','逐项检验原群、半群、幺半群和群，再辨认阿贝尔群。','Test the laws for magmas, semigroups, monoids and groups, then identify an abelian group.',240,1],
  ['cyclic','整数、剩余类与循环群','Integers, residues and cyclic groups','比较整数直线与有限钟面上的生成和周期。','Compare generation and periods on the integer line and a finite clock.',120,2],
  ['permutations','置换与对称','Permutations and symmetries','把可逆变换写成函数，约定两个动作的复合顺序。','Represent reversible motions as functions and compose them in order.',360,2],
  ['dihedral','二面体群：生成元、关系与中心','Dihedral groups: generators, relations and center','从顶点的像读出正规形，计算奇数边与偶数边多边形对称群的中心。','Read normal forms from vertex images and determine the center for both parities.',240,3],
  ['maps','群同态与群同构','Homomorphisms and isomorphisms','确定生成元的像，检验关系，并用元素阶区别两个群。','Choose generator images, check relations and distinguish groups by element orders.',124,4],
  ['free','自由群与生成元关系','Free groups and presentations','用约化词构造自由群，再判断给生成元赋值时哪些关系必须满足。','Build a free group from reduced words, then determine which relations constrain a generator assignment.',85,5],
  ['freeabelian','自由阿贝尔群与分类','Free abelian groups and classification','选择整数格中的基，辨别自由秩与挠元，应用有限生成阿贝尔群基本定理。','Choose lattice bases and distinguish the free rank from torsion in the structure theorem.',85,6],
  ['cosets','子群与陪集','Subgroups and cosets','用封闭性认证子群，找到陪集成员的见证。','Certify subgroups and find witnesses for coset membership.',356,4],
  ['lagrange','指数与拉格朗日定理','Index and Lagrange’s theorem','从等大的陪集推得整除性，应用到元素阶与素数阶群。','Count equal-sized cosets and apply divisibility to element orders.',398,5],
  ['quotients','正规子群、核与商群','Normal subgroups, kernels and quotients','从失败的陪集乘法找出正规性的作用，构造一般商群。','Diagnose a failed coset product and construct quotients using normality.',242,5],
  ['isomorphism','第一同构定理与循环群分类','First isomorphism and cyclic classification','用核与像描述商，再分类由一个元素生成的群。','Identify a quotient with the image and classify one-generator groups.',242,6],
  ['tower','第二、第三同构定理与对应','Quotient theorems and correspondence','识别限制投影、嵌套商，以及像和原像给出的子群对应。','Identify restricted projections, iterated quotients and the subgroup correspondence.',124,7],
  ['semidirect','直积、半直积与分裂','Products, semidirect products and splitting','从反射改变转向推导扭转乘法，再由截面重建一个群。','Derive the twisted product from a reflection and use a section to reconstruct a group.',356,7],
  ['actions','群作用与轨道–稳定子','Actions and orbit–stabilizer','从移动一个点的见证构造稳定子陪集与轨道的双射。','Pair stabilizer cosets with orbit points using witnesses for movements.',398,6],
  ['counting','共轭类与有限作用计数','Conjugacy classes and finite actions','用不动点和双重计数计算旋转、反射下的染色轨道。','Double-count fixed incidences and count colorings up to symmetry.',356,8],
  ['sylow','Sylow 与小阶群','Sylow theory and small groups','用群作用、整除与同余推导子群的存在、共轭和计数结论。','Use group actions, divisibility and congruences to study prime-power subgroups.',240,9],
].map(([name,zh,en,zhIntro,enIntro,x,y])=>({id:'aa-'+name,name,zh,en,zhIntro,enIntro,x,y})).concat(
  laterWorlds.map(({levels, requires, ...world}) => world),
);

const edges = [
  ['tools','group'],['group','cyclic'],['group','permutations'],['cyclic','dihedral'],['permutations','dihedral'],
  ['dihedral','maps'],['maps','free'],['free','freeabelian'],['dihedral','cosets'],['cosets','lagrange'],['cosets','quotients'],['maps','quotients'],
  ['quotients','isomorphism'],['isomorphism','tower'],['quotients','semidirect'],
  ['cosets','actions','right'],['lagrange','counting','right'],['actions','counting','right'],['counting','sylow'],
  ['quotients','sylow','left'],
  ...laterWorlds.flatMap(world => world.requires.map(parent => [parent, world.name])),
];
export const algebraGraph={
  width:148, nodes:Object.fromEntries(worlds.map(w=>[w.id,[w.x,w.y]])),
  edges:edges.map(([a,b,side])=>side?['aa-'+a,'aa-'+b,side]:['aa-'+a,'aa-'+b]),
};
