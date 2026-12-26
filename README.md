# Conjecture Notebook

[中文说明](README.zh-CN.md) · [How to contribute](CONTRIBUTING.md) · [History](HISTORY.md)

An independent collection of mathematical questions, proofs and reproducible experiments maintained by [@liucy0417](https://github.com/liucy0417).

## Open questions

| ID | Question | Field | Status |
| --- | --- | --- | --- |
| [P001](problems/P001/README.md) | Can sixteen indexed blocks cover more than **442,113** favorable outcomes? | Extremal combinatorics | Open in this project · [PDF](problems/P001/P001.pdf) |

### P001 · Where should the sixteenth block go?

A block repeated three times changes the score for a draw that hits it in four places. One favorable index becomes sixteen. Five such triples use fifteen of the sixteen slots. Is it better to use the last slot on its own, or can a different pattern of overlaps do better?

The example scores **442,113**. The general counting bound is **491,008**. An exact evaluation of a single family leaves the optimization problem open.

[Read the question](problems/P001/README.md) · [Inspect the example](problems/P001/witness.json) · [Check a counterexample](problems/P001/check.py)

```sh
python3 -B problems/P001/check.py
python3 -B problems/P001/audit.py
```

Python 3.10 or later, standard library only. The second command enumerates all draws.

## Research practice

Each problem has its own statement, assumptions, sources and reproduction instructions. We record later results and corrections separately. Where available, formal proofs will have a pinned toolchain and a build command. We welcome counterexamples, prior references and corrections.

The project uses AI assistance. Each problem describes how it was used. Status labels describe the evidence here. They do not imply peer review or priority.
