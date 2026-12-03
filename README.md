# 抽象代数 · Abstract Algebra

面向初学者的中英双语 Lean 积木游戏。现有 50 个世界、571 关。从二元运算起步，通过群、环、域与模，学到伽罗瓦理论、交换环论、非交换环论和群表示。参考解中位数为 5 行，最长 19 行。所有证明在本机的 Lean 内核中检查，使用课程自带的材料与 Lean 核心库。

[从第一块积木开始](https://ai4mathproject.github.io/brick_aa/?lang=zh&level=algebra-tools-1) · [课程地图](https://ai4mathproject.github.io/brick_aa/?map=1&lang=zh) · [English](https://ai4mathproject.github.io/brick_aa/?lang=en) · [来源与许可](NOTICE.md)

## 学习路线

| 顺序 | 世界 | 关数 | 学习任务 |
| --- | --- | ---: | --- |
| 1 | [证明入门：先学积木](https://ai4mathproject.github.io/brick_aa/?level=algebra-tools-1&lang=zh) | 20 | 从读目标开始，练习改写、分类、证据和归纳。 |
| 2 | [从二元运算到群](https://ai4mathproject.github.io/brick_aa/?level=algebra-binary-1&lang=zh) | 20 | 逐项检验原群、半群、幺半群和群，再辨认阿贝尔群。 |
| 3 | [整数、剩余类与循环群](https://ai4mathproject.github.io/brick_aa/?level=algebra-residues-1&lang=zh) | 23 | 比较整数直线与有限钟面上的生成和周期。 |
| 4 | [置换与对称](https://ai4mathproject.github.io/brick_aa/?level=algebra-operations-1&lang=zh) | 8 | 把可逆变换写成函数，约定两个动作的复合顺序。 |
| 5 | [二面体群：生成元、关系与中心](https://ai4mathproject.github.io/brick_aa/?level=algebra-dihedral-1&lang=zh) | 19 | 从顶点的像读出正规形，计算奇数边与偶数边多边形对称群的中心。 |
| 6 | [群同态与群同构](https://ai4mathproject.github.io/brick_aa/?level=algebra-functions-3&lang=zh) | 19 | 确定生成元的像，检验关系，并用元素阶区别两个群。 |
| 7 | [自由群与生成元关系](https://ai4mathproject.github.io/brick_aa/?level=algebra-free-word-1&lang=zh) | 21 | 用约化词构造自由群，再判断给生成元赋值时哪些关系必须满足。 |
| 8 | [自由阿贝尔群与分类](https://ai4mathproject.github.io/brick_aa/?level=algebra-free-abelian-12&lang=zh) | 13 | 选择整数格中的基，辨别自由秩与挠元，应用有限生成阿贝尔群基本定理。 |
| 9 | [子群与陪集](https://ai4mathproject.github.io/brick_aa/?level=algebra-cyclic-7&lang=zh) | 13 | 用封闭性认证子群，找到陪集成员的见证。 |
| 10 | [指数与拉格朗日定理](https://ai4mathproject.github.io/brick_aa/?level=algebra-lagrange-1&lang=zh) | 15 | 从等大的陪集推得整除性，应用到元素阶与素数阶群。 |
| 11 | [正规子群、核与商群](https://ai4mathproject.github.io/brick_aa/?level=algebra-conjugation-2&lang=zh) | 24 | 从失败的陪集乘法找出正规性的作用，构造一般商群。 |
| 12 | [第一同构定理与循环群分类](https://ai4mathproject.github.io/brick_aa/?level=algebra-hom-6&lang=zh) | 23 | 用核与像描述商，再分类由一个元素生成的群。 |
| 13 | [第二、第三同构定理与对应](https://ai4mathproject.github.io/brick_aa/?level=algebra-tower-1&lang=zh) | 15 | 识别限制投影、嵌套商，以及像和原像给出的子群对应。 |
| 14 | [直积、半直积与分裂](https://ai4mathproject.github.io/brick_aa/?level=algebra-semidirect-1&lang=zh) | 20 | 从反射改变转向推导扭转乘法，再由截面重建一个群。 |
| 15 | [群作用与轨道–稳定子](https://ai4mathproject.github.io/brick_aa/?level=algebra-actions-1&lang=zh) | 24 | 从移动一个点的见证构造稳定子陪集与轨道的双射。 |
| 16 | [共轭类与有限作用计数](https://ai4mathproject.github.io/brick_aa/?level=algebra-counting-5&lang=zh) | 17 | 用不动点和双重计数计算旋转、反射下的染色轨道。 |
| 17 | [Sylow 与小阶群](https://ai4mathproject.github.io/brick_aa/?level=algebra-finite-lemmas-6&lang=zh) | 25 | 用群作用、整除与同余推导子群的存在、共轭和计数结论。 |
| 18 | [从加法群到环](https://ai4mathproject.github.io/brick_aa/?level=algebra-rings-1&lang=zh) | 7 | 在熟悉的加法群上加入乘法。用两条分配律解释零与负号，再检验偶整数环有没有乘法单位元。 |
| 19 | [单位、零因子、整环与域](https://ai4mathproject.github.io/brick_aa/?level=algebra-domain-1&lang=zh) | 6 | 用零乘积检验消去律，用有限性把非零元的乘法变成双射，找出逆元。 |
| 20 | [剩余类环、单位群与特征](https://ai4mathproject.github.io/brick_aa/?level=algebra-modring-1&lang=zh) | 13 | 从更换代表开始，用 Bézout 等式找逆元，再判断哪些钟面是域。 |
| 21 | [子环、环同态、核与像](https://ai4mathproject.github.io/brick_aa/?level=algebra-ringmaps-1&lang=zh) | 6 | 比较内部运算封闭与吸收外部因子，沿环同态追踪零和逆元。 |
| 22 | [理想、商环与第一同构定理](https://ai4mathproject.github.io/brick_aa/?level=algebra-factor-ring-1&lang=zh) | 13 | 亲手更换乘积的两个代表，构造从核的商到像的环同构。 |
| 23 | [素理想与极大理想](https://ai4mathproject.github.io/brick_aa/?level=algebra-prime-ideals-1&lang=zh) | 10 | 用商环里的零因子和单位检测理想，再找全模 12 的素理想。 |
| 24 | [直积环与中国剩余定理](https://ai4mathproject.github.io/brick_aa/?level=algebra-crt-1&lang=zh) | 9 | 用两个开关分别控制两个余数，再找出同时满足两条同余式的数。 |
| 25 | [多项式、代入与带余除法](https://ai4mathproject.github.io/brick_aa/?level=algebra-polynomials-1&lang=zh) | 10 | 从有限系数表算乘积，选择长除法的首项，用综合除法和归纳证明根数上界。 |
| 26 | [不可约多项式与判别法](https://ai4mathproject.github.io/brick_aa/?level=algebra-irreducible-1&lang=zh) | 10 | 用次数识别一次因子，检验无根判据的边界，再选素数使用 Eisenstein 判别法。 |
| 27 | [分式域与唯一延拓](https://ai4mathproject.github.io/brick_aa/?level=algebra-fractions-1&lang=zh) | 9 | 把非零分母组成等价类，构造分式域，证明整环嵌入域后怎样唯一延拓。 |
| 28 | [向量空间、基与维数](https://ai4mathproject.github.io/brick_aa/?level=algebra-vector-spaces-1&lang=zh) | 7 | 用坐标区分张成与独立，按列读矩阵，通过余式求多项式商空间的一组基。 |
| 29 | [模、商模与正合列](https://ai4mathproject.github.io/brick_aa/?level=algebra-modules-1&lang=zh) | 9 | 把标量从域换成环，检验生成与自由，再亲证整数短正合列为何不分裂。 |
| 30 | [添根、单扩张与极小多项式](https://ai4mathproject.github.io/brick_aa/?level=algebra-simple-extensions-1&lang=zh) | 13 | 把域嵌入更大的域，用代入的核刻画极小多项式，构造有理数添平方根的模型。 |
| 31 | [扩张次数、塔式公式与尺规](https://ai4mathproject.github.io/brick_aa/?level=algebra-field-degree-1&lang=zh) | 8 | 把两层基排列成矩形，用所得次数排除尺规倍立方。 |
| 32 | [分裂域、正规性与可分性](https://ai4mathproject.github.io/brick_aa/?level=algebra-splitting-1&lang=zh) | 8 | 用导数分辨重根，从一个实立方根找出它缺少的共轭根。 |
| 33 | [有限域与 Frobenius](https://ai4mathproject.github.io/brick_aa/?level=algebra-finite-fields-1&lang=zh) | 9 | 从四元域中的逆元走到十六元域的不动点，再用幂与维数判定子域。 |
| 34 | [自同构、固定域与伽罗瓦对应](https://ai4mathproject.github.io/brick_aa/?level=algebra-galois-1&lang=zh) | 6 | 独立改变两个平方根的符号，用子群反向找全三个二次中间域。 |
| 35 | [单位根与分圆域](https://ai4mathproject.github.io/brick_aa/?level=algebra-cyclotomic-1&lang=zh) | 8 | 在正五边形上读本原单位根的指数，识别唯一二次子域。 |
| 36 | [可解群、根式与五次方程](https://ai4mathproject.github.io/brick_aa/?level=algebra-radicals-1&lang=zh) | 7 | 在四个根上重遇正方形，再用一个具体五次式的群解释根式的极限。 |
| 37 | [欧几里得整环、主理想与唯一分解](https://ai4mathproject.github.io/brick_aa/?level=algebra-factorization-1&lang=zh) | 7 | 在理想里选最小元，在高斯整数格上选最近点，并在另一个整数环找到两种分解。 |
| 38 | [主理想整环上的有限生成模](https://ai4mathproject.github.io/brick_aa/?level=algebra-pid-modules-1&lang=zh) | 5 | 从关系矩阵做可逆变换，读出自由部分、不变因子与商模坐标。 |
| 39 | [局部化、局部环与剩余域](https://ai4mathproject.github.io/brick_aa/?level=algebra-localization-1&lang=zh) | 7 | 选择成为单位的分母，追踪零因子，然后求 Z 在素数处的唯一极大理想与剩余域。 |
| 40 | [诺特环与 Hilbert 基定理](https://ai4mathproject.github.io/brick_aa/?level=algebra-noetherian-1&lang=zh) | 6 | 用升链的并和有限生成元证明两个判据，再比较有限与无限多个变量。 |
| 41 | [多元多项式与 Gröbner 基](https://ai4mathproject.github.io/brick_aa/?level=algebra-groebner-1&lang=zh) | 6 | 消去首项，算出一个必须补入的 S 多项式，再用标准余式判断理想成员。 |
| 42 | [根理想、素谱与维数](https://ai4mathproject.github.io/brick_aa/?level=algebra-spectrum-1&lang=zh) | 5 | 从幂零元和素理想链读出模十二这个环的点、闭集和维数。 |
| 43 | [整扩张与整闭](https://ai4mathproject.github.io/brick_aa/?level=algebra-integral-closure-1&lang=zh) | 7 | 用首一方程控制分母，寻找 Z[√5] 的分式域中遗漏的整元。 |
| 44 | [张量积与换标量](https://ai4mathproject.github.io/brick_aa/?level=algebra-tensor-1&lang=zh) | 6 | 由双线性和泛性质构造循环群的张量积，再把换到 R/I 的标量解释为商去 IM。 |
| 45 | [局部生成元与 Nakayama 引理](https://ai4mathproject.github.io/brick_aa/?level=algebra-local-generators-1&lang=zh) | 5 | 把生成问题移到剩余域上，用平面原点的两个一次方向算出最少生成元数。 |
| 46 | [矩阵环、单侧理想与中心](https://ai4mathproject.github.io/brick_aa/?level=algebra-matrix-rings-1&lang=zh) | 6 | 用矩阵单位看见乘法次序，并计算所有与二阶矩阵交换的矩阵。 |
| 47 | [四元数与除环](https://ai4mathproject.github.io/brick_aa/?level=algebra-quaternions-1&lang=zh) | 5 | 用复矩阵实现四元数，用正定范数构造逆元，再计算中心。 |
| 48 | [单环、单模与 Schur 引理](https://ai4mathproject.github.io/brick_aa/?level=algebra-simple-modules-1&lang=zh) | 6 | 通过核像识别单模同构，再用矩阵单位证明全矩阵环是单环。 |
| 49 | [Jacobson 根与半单环](https://ai4mathproject.github.io/brick_aa/?level=algebra-semisimple-1&lang=zh) | 6 | 从极大左理想的交计算上三角矩阵环的根，把半单商写成两个域的直积。 |
| 50 | [群代数、表示与 Maschke 定理](https://ai4mathproject.github.io/brick_aa/?level=algebra-representations-1&lang=zh) | 7 | 从群元素基到线性作用，平均投影找不变补空间，并检验特征二中的反例。 |

第一世界介绍参考解所用的 tactic，包括按方向改写、应用假设、拆分目标、构造和提取见证、有限分类与归纳。第二世界开始学习群公理。正在学习的关卡可以保存草稿并切换到代码编辑器。

课程用正方形推导二面体群的定义关系，并对任意正 n 边形（n ≥ 3）证明正规形以及中心的奇偶分类。半直积世界从反演作用导出乘法，并有内部半直积、截面、非分裂扩张和无限二面体群练习。有限群进阶采用明确的有限枚举和轨道计数条件，在各关题面和 Lean 假设中列出所使用的证书。

共同基础之后可以沿不同分支学习。域论从添入一个根走向伽罗瓦对应。交换环论从理想与分式出发，最后求局部环极大理想的最少生成元数。非交换环论从矩阵单位开始，以 Maschke 的不变补空间和特征二反例收束。[各世界的内容与毕业题](RINGS_AND_FIELDS.zh.md)

数学关卡区分亲手证明的引理和明确给定的大定理。使用 Eisenstein、伽罗瓦对应、Hilbert 基定理或 Nakayama 引理时，题面说明条件，学生需选择对象并把条件用到具体例子上。Wasm 批量提交侧栏参考解、已编入的替代解、错例和禁用策略测试。玩家提交的证明也由 Lean 检查。

## 怎样在关卡里做证明

在「沿数轴撤销移动」一关，先在空白的 `use` 积木里填入你选的返程位移，然后分别验证两个方向的加法等式。每次放入见证只完成一次选择，Lean 会显示仍需证明的条件。[进入这道题](https://ai4mathproject.github.io/brick_aa/?lang=zh&level=algebra-group-examples-1&mode=blocks)

每关根据本题的数学步骤开放 tactic。积木、逐行和整块代码共用同一套规则。检查器在 Lean 展开语法前检查证明中的操作，包括嵌套的 `by`。数学表达式可以自己写；同一题可以有不同的正确见证或证明。化简需要用 `only` 点明依据；少数有限算例中的 `decide` 用来检查已选择的具体情形。课程的学生解法不使用 `omega` 或 `refine`。

## 从原群到自由群

课程选材参考 John B. Fraleigh, *A First Course in Abstract Algebra*（第七版）§§2、4、7、11、38–40。开篇用正反例区分原群（magma）、半群（semigroup）、幺半群（monoid）和群。讲到正整数加法时，学生用 `constructor` 分别证明封闭性与结合律，看到合取的构造子 `And.intro` 需要两份证据。

自由群章节用带符号字母和相邻消去定义群运算，证明生成元赋值唯一延拓为同态。自由阿贝尔群章节从整数格的两组基走到整数坐标同构，再用三阶挠元区分自由阿贝尔群和一般有限生成阿贝尔群。一般结构定理作为已知主定理，用于读出自由部分和有限部分。

## 本地运行和维护

需要 Node.js 24 或更新版本和 Git。首次构建获取并校验引擎指定的 Wasm 编译器和核心库，并预编译课程环境；再次构建复用按内容摘要存储的课程包。

```sh
npm ci --ignore-scripts
npm start
```

[本地入口](http://127.0.0.1:4177/) · [课程顺序](course/algebra/index.js) · [World 设计](COURSE_PLAN.zh.md)

```sh
npm test
npm run test:wasm
npm run build
```

已有构建时，可以只检查当前世界。例如执行 `node test/wasm.mjs --world aa-polynomials`。发布流程对全部世界运行同一套 Wasm 检查。

构建结果在 `dist/`。课程接入固定提交的 Lean4Bricks，使用上游的证明目标跟踪、积木分支视图、课程定理库以及预编译导入。GitHub Actions 检查同一个待发布目录中的全部参考解和错误样例，再发布到 Pages。
