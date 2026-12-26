# Conjecture Notebook

[中文说明](README.zh-CN.md) · [How to contribute](CONTRIBUTING.md) · [History](HISTORY.md)

An independent collection of mathematical questions, proofs and reproducible experiments maintained by [@liucy0417](https://github.com/liucy0417).

## Results and open problems

| ID | Question | Current status |
| --- | --- | --- |
| [P001](problems/P001/README.md) | Can sixteen indexed blocks score more than 442,113 favorable outcomes? | **Yes.** [Counterexample and proof](problems/P001/counterexample.md) · [PDF](problems/P001/P001-v0.2.pdf) |
| [P001 · next question](problems/P001/counterexample.md#what-remains-open) | What is the maximum score? | **Open.** 451,392 ≤ M ≤ 491,008 |

### How seven blocks beat five triples and a singleton

Take seven points and form all seven blocks of size six. Any four of the points belong to exactly three blocks. That is precisely the threshold at which a draw earns all sixteen labels. Fill the other nine slots with three disjoint triples of identical blocks, outside the seven points.

This scores **451,392** favorable pairs. It exceeds the [original conjecture](https://github.com/liucy0417/Conjecture-Notebook/releases/tag/p001-v0.1) by **9,279**. The example settles the yes-or-no question. Its global optimality is unknown.

[See the construction](problems/P001/counterexample.json) · [Read the proof in Chinese](problems/P001/counterexample.zh-CN.md) · [Check your own family](problems/P001/check.py)

```sh
python3 -B problems/P001/check.py
python3 -B problems/P001/audit.py
```

Python 3.10 or later, standard library only. The second command traverses all 1,107,568 red draws. Both commands accept a candidate JSON file as an optional argument.

## Research practice

Each question has a statement, assumptions, sources and reproduction instructions. We record later results and corrections separately, preserving the original version. Where available, formal proofs will have a pinned toolchain and a build command. We welcome counterexamples, prior references and corrections.

The project uses AI assistance. Each problem describes how it was used. Status labels describe the evidence here. They do not imply peer review or priority.
