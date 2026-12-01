# 抽象代数 I & II · Abstract Algebra

根据厦门大学马来西亚分校 MAT211、MAT205 的原版游戏重编，共 10 章、74 关，提供中英文题面与提示。学生可以从积木切换到逐行代码或整块 Lean 代码。群公理、商群和群作用均在课程中定义，证明使用浏览器内的 Lean 核心库检查。

[在线游戏](https://ai4mathproject.github.io/brick_aa/) · [课程地图](https://ai4mathproject.github.io/brick_aa/?lang=zh&map=1) · [English](https://ai4mathproject.github.io/brick_aa/?lang=en) · [来源与许可](NOTICE.md)

## 课程路线

| 顺序 | 章节 | 关数 | 这一章要解决的问题 |
| --- | --- | ---: | --- |
| 1 | [函数与原像](https://ai4mathproject.github.io/brick_aa/?level=algebra-functions-1&lang=zh) | 8 | 怎样从满射找见证，再用单射证明这个见证唯一？ |
| 2 | 运算与单位元 | 5 | 怎样用一个反例推翻结合律，又怎样证明单位元唯一？ |
| 3 | 群方程与消去律 | 6 | 怎样只靠群公理解方程，推出乘积求逆的倒序公式？ |
| 4 | [幂、生成元与元素阶](https://ai4mathproject.github.io/brick_aa/?level=algebra-cyclic-1&lang=zh) | 8 | 正方形转四分之一圈能生成全部旋转，为什么半转只能生成真子群？ |
| 5 | 子群与陪集 | 7 | 怎样用子群判别法检验封闭性，再选出划分 ℤ/6 的陪集代表？ |
| 6 | 函数、纤维与商集 | 7 | 当 8 与 2 决定同一个模 3 的类时，有哪些函数可以定义在类上？ |
| 7 | 同态、核与商 | 8 | 核为什么正规？怎样构造经过核商的唯一同态？ |
| 8 | [第一同构定理](https://ai4mathproject.github.io/brick_aa/?level=algebra-isomorphism-1&lang=zh) | 8 | 怎样证明从核商到像的映射既是双射，又保持乘法？ |
| 9 | 群作用 | 7 | 两个群元素把一个点送到同一位置，与稳定子的陪集有什么关系？ |
| 10 | [有限群的计数](https://ai4mathproject.github.io/brick_aa/?level=algebra-counting-1&lang=zh) | 10 | 怎样在三角形的对称群中数共轭类和 Sylow 子群，再推断十五阶群的子群个数？ |

在「本关参考」中可以查已证明的定理，点击来源可返回首次证明它的关卡。最后三关给出 Sylow 定理的整除和同余条件，要求玩家推导可能的子群个数。

## 本地运行

安装 Node.js 24 或更新版本和 Git，执行以下命令，在浏览器打开 [本地游戏](http://127.0.0.1:4177/)。

```sh
npm ci --ignore-scripts
npm start
```

## 编辑和验证

课程入口在 [course/algebra/index.js](course/algebra/index.js)，各章包含中英文题面、提示、积木工具箱、通过及拒绝的证明样例。课程使用固定版本的 Lean4Bricks 引擎，构建时按 [引擎补丁](engine/brick_aa.patch) 接入本课的双语提示、课程地图和定理索引。教学内容与引擎的许可见 [NOTICE.md](NOTICE.md)。

```sh
npm test
npm run test:wasm
npm run build
```

构建产物在 `dist/`。首次构建会获取并校验 Lean 的 Wasm 编译器和核心库。GitHub Actions 用同一份产物测试所有关卡，然后发布到 GitHub Pages。
