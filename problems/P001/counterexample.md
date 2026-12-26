# P001 · A counterexample from seven points

[中文证明](counterexample.zh-CN.md) · [PDF](P001-v0.2.pdf) · [TeX](P001-v0.2.tex) · [Data](counterexample.json) · [Problem](README.md)

**v0.2 · The original conjecture is false.** The construction below scores **451,392** out of 17,721,088 possible pairs. It improves on the first example by **9,279**.

## The construction

Choose a set U of seven points and three sets V₁, V₂, V₃ of six points each. Make all four sets pairwise disjoint in the 33-point universe. Use the following sixteen indexed blocks.

- Seven blocks, one for each possible deletion of a single point from U.
- Three copies of each of V₁, V₂ and V₃.

Index the blocks by the sixteen distinct labels. Repeated blocks have different labels. This guarantees some prize for every outcome under the [stated model](README.md). An explicit example uses 1 through 7 for U and the next eighteen points in consecutive groups of six for the other sets.

## Proof

Call D a draw of six points. A favorable pair requires some block to meet D in at least four points. Thus one of the four underlying sets must contain at least four drawn points. At most one can do so because the sets are disjoint.

If D meets U in exactly four points, the three possible deletions outside those four give three blocks with exactly four hits. Hence **all sixteen labels** are favorable. If D meets U in five or six points, a deletion outside the drawn points in U gives a block with at least five hits. Again all labels are favorable.

For a set Vᵢ, four hits activate all three copies, and five or six hits also suffice. We have proved the converse as well. Each draw contributes either zero or sixteen labels, according to whether it hits one of the four underlying sets in at least four points.

| Underlying set | Exactly 4 | Exactly 5 | Exactly 6 | Total draws |
| --- | ---: | ---: | ---: | ---: |
| U (size 7) | 35 × 325 | 21 × 26 | 7 | 11,928 |
| Each Vᵢ (size 6) | 15 × 351 | 6 × 27 | 1 | 5,428 |

Each row counts draws by choosing the indicated number of points inside the set and the rest outside. The four draw classes are disjoint. The score is therefore

**16 × (11,928 + 3 × 5,428) = 16 × 28,212 = 451,392 > 442,113.** ∎

The argument is independent of computer enumeration. It counts favorable outcomes and does not assert positive expected profit.

## Reproduction

The original evaluators can be run unchanged with the new data. From the repository root, run the following using Python 3.10 or later.

```sh
python3 -B problems/P001/check.py problems/P001/counterexample.json
python3 -B problems/P001/audit.py problems/P001/counterexample.json
python3 -B problems/P001/test_counts.py
```

There are 1,079,356 draws with zero favorable labels and 28,212 with sixteen. The original example is still in [witness.json](witness.json). To build the paper, run `xelatex P001-v0.2.tex` twice in this directory with Liberation Serif and Liberation Sans installed.

## What remains open

The unrestricted maximum M satisfies **451,392 ≤ M ≤ 491,008**. A score of 451,393 or more would improve the lower bound. A proof that excludes some families needs to explain why the remaining families suffice before it can establish a global optimum.

[Original release](https://github.com/liucy0417/Conjecture-Notebook/releases/tag/p001-v0.1) · Project proposer and counterexample contributor [@liucy0417](https://github.com/liucy0417). OpenAI ChatGPT/Codex identified the seven-point construction, derived the count, ran the checks and drafted the exposition. We welcome independent review and prior references. No formal verification or claim of priority is made.
