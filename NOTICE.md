# Sources and licenses

Abstract Algebra is a bilingual proof game derived from the teaching sequence of Xiamen University Malaysia’s MAT211 and MAT205. The problems, hints and self-contained Lean theory in this edition were written for the brick editor. The two original game repositories are [AbstractAlgebraI](https://github.com/math-xmum/AbstractAlgebraI) and [AbstractAlgebra](https://github.com/math-xmum/AbstractAlgebra/tree/AAII).

The selection of ring and field topics also follows John B. Fraleigh, *A First Course in Abstract Algebra*, seventh edition. The later module and ring-theory material is an original extension of the course.

The site uses [Lean4Bricks](https://github.com/ai4mathproject/lean4bricks/tree/0deab0dfb3a3caeeb2c0fb9332597382cff200b7) under GPL-3.0. This repository includes the algebra integration changes to that revision. See [LICENSE](LICENSE) for the course and engine license.

The Lean WebAssembly compiler and Lean Init run on the learner’s device. The build retains the engine’s runtime notices and licenses under `runtime/` and the editor licenses under `ui/vendor/`. Runtime downloads are pinned to content hashes.
