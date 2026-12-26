# Conjecture Notebook

[中文说明](README.zh-CN.md) · [Review and contribute](CONTRIBUTING.md) · [History](HISTORY.md)

An independent collection of mathematical questions, proofs and reproducible experiments maintained by [@liucy0417](https://github.com/liucy0417).

## P001 · The maximum for 16 indexed six-sets

**The exact maximum is 451,392 out of 17,721,088 outcomes.** The counterexample that overturned the first conjecture also attains the sharp bound. The proof covers every indexed family, including repeated blocks, and characterizes all maximizers.

[Read the proof](problems/P001/optimum.md) · [English PDF](problems/P001/P001-v0.3.pdf) · [中文 PDF](problems/P001/P001-v0.3.zh-CN.pdf) · [Lean 4](problems/P001/formal/Optimum.lean) · [Reproduce](problems/P001/VERIFICATION.md)

The [score](problems/P001/README.md) jumps from two favorable labels to all sixteen when a third block meets a draw in exactly four points. Form the seven six-subsets of a seven-set. Each four-subset survives precisely three deletions. Add three other six-sets, taking each three times. These families are optimal exactly when each pair of the four underlying sets shares at most one point. Relabeling the points and indices leaves **31 distinct structures**, counted separately from the Lean proof.

| Version | Question | Result |
| --- | --- | --- |
| [v0.1](https://github.com/liucy0417/Conjecture-Notebook/releases/tag/p001-v0.1) | Is 442,113 the maximum? | Proposed with a [witness](problems/P001/witness.json) and an initial upper bound of 491,008. |
| [v0.2](https://github.com/liucy0417/Conjecture-Notebook/releases/tag/p001-v0.2) | Can we beat it? | [Yes, by 9,279](problems/P001/counterexample.md). |
| [v0.3](problems/P001/optimum.md) | Can any family do better than 451,392? | No. [Upper bound, attainment and all equality cases](problems/P001/formal/Optimum.lean) verified in Lean 4.36.0. |

## Independent review welcome

Compare the [three scoring conditions](problems/P001/README.md#question) with [Scoring.lean](problems/P001/formal/Scoring.lean) and the [fixed prize model](problems/P001/formal/Ordinary.lean). Try a clean build or check the [orbit count](problems/P001/checks/orbits.py). Please share corrections, prior references and replication reports in [Issues](https://github.com/liucy0417/Conjecture-Notebook/issues).

The project uses AI assistance and records its scope for each problem. Formal verification, human peer review and historical priority are separate matters. External human review is pending.
