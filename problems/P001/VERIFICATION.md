# P001 v0.3 · Reproduction and review

[Statement](README.md) · [Proof](optimum.md) · [中文论文](P001-v0.3.zh-CN.pdf) · [Review](../../CONTRIBUTING.md)

Run these commands from `problems/P001` in this version. All scripts use local files. The initial Lean setup retrieves dependencies.

## 1. Evaluate the two public examples

Python 3.10 or later with assertions enabled. Standard library only.

```sh
python3 -B check.py witness.json
python3 -B check.py counterexample.json
python3 -B audit.py counterexample.json
python3 -B checks/run.py
```

The first example gives 442,113. The second gives 451,392. For the second, exactly 28,212 red draws score all 16 blue labels, and the remaining 1,079,356 red draws score zero. The evaluator computes the example independently of the bound. The proof of the bound is in step 2.

## 2. Verify the theorems

Install elan, Git and Python, then run the following in a checkout of the repository.

```sh
cd formal
lake update
lake exe cache get
lake env python3 -B replay.py --fresh
```

Lean and mathlib are pinned to v4.36.0. With the corresponding compiled dependencies already on LEAN_PATH, run `python3 -B replay.py --fresh` directly. The script builds the 21 source modules in a new temporary directory with warnings treated as errors. The final command runs Lean's own `leanchecker --fresh` on Ordinary and its imports. Allow several minutes for the replay. Omit the flag for compilation only.

| Statement | What to inspect |
| --- | --- |
| [Scoring](formal/Scoring.lean) | 33 points, 16 indices, arbitrary repetitions, each favorable pair counted once. The formal numbering starts at zero. |
| [Ordinary](formal/Ordinary.lean) | `all_blue`, `cash_iff`, `sample_size` and `ordinary_maximum` cover the guaranteed-prize model. The integer prize of one ticket is capped at 33 to preserve positivity and the strict threshold of 32. |
| [Optimum](formal/Optimum.lean) | `maximum`, `public_example`, `optimizers` give the global bound, an explicit witness and both directions of the equality characterization. |
| [Attain](formal/Attain.lean), [Shape](formal/Shape.lean) | The seven-set, the three tripled blocks and their pairwise intersection constraints. |
| [Budget](formal/Budget.lean), [Bounds](formal/Bounds.lean), [ParityBounds](formal/ParityBounds.lean) | Loss accounting, reduction to local inequalities and kernel evaluation of the finite profiles. |

The principal theorems use only `propext`, `Classical.choice` and `Quot.sound`. No Python or C++ output is assumed by Lean. See the [replay transcript](formal/replay.txt). The review question for readers is whether the definitions capture the intended problem.

## 3. Check the separate classification count

From `problems/P001`, with a C++20 compiler available as g++ or via CXX, run the full test suite.

```sh
python3 -B checks/run.py --full
```

It checks both examples twice, all 74,613 unordered hit profiles, 33,868 labeled graphs with 1,680,586 graph and deletion choices, and 203 partitions of the replacement positions. A second enumeration of 97 named intersection patterns is verified against all red draws and all blue labels. After permutations of the three six-sets, the patterns fall into [31 classes](checks/orbits.json). The field `representatives` lists the groups containing each shared point. Missing private points are filled to sizes 7, 6, 6, 6. The empty pattern is the pairwise disjoint example. This count is outside the Lean theorems.

## 中文复算说明

在本题目录运行第 1 节即可验证两份构造。第 2 节从源码编译并重放主定理。第 3 节需要 C++20 编译器，另行核查 31 类结构与边界情形。不要关闭断言。若你发现题面、奖金模型、形式化定义或计数之间有差异，请附版本和复现方式。

## Typesetting

Run XeLaTeX twice on [P001-v0.3.tex](P001-v0.3.tex) or [P001-v0.3.zh-CN.tex](P001-v0.3.zh-CN.tex). Fonts used are Liberation Serif, Sans and Mono, and Noto Serif and Sans CJK SC for the Chinese note.
