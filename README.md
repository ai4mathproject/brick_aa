# 抽象代数 · Abstract Algebra

面向初学者的中英双语 Lean 积木游戏。全课按一条学习路线编排，共 17 个世界、319 关。从读目标和使用 tactic 起步，逐步构造群、比较群并研究有限群的结构。参考解中位数为 6 行，最长 19 行。玩家也可以在逐行或整块编辑器中提交自己的证明。数学定义和证明只使用课程自带的材料与 Lean 核心库。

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

第一世界介绍参考解所用的 tactic，包括按方向改写、应用假设、拆分目标、构造和提取见证、有限分类与归纳。第二世界开始学习群公理。正在学习的关卡可以保存草稿并切换到代码编辑器。

课程用正方形推导二面体群的定义关系，并对任意正 n 边形（n ≥ 3）证明正规形以及中心的奇偶分类。半直积世界从反演作用导出乘法，并有内部半直积、截面、非分裂扩张和无限二面体群练习。有限群进阶采用明确的有限枚举和轨道计数条件，在各关题面和 Lean 假设中列出所使用的证书。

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

构建结果在 `dist/`。课程接入固定提交的 Lean4Bricks，使用上游的证明目标跟踪、积木分支视图、课程定理库以及预编译导入。GitHub Actions 检查同一个待发布目录中的全部参考解和错误样例，再发布到 Pages。
