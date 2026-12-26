# P001 · Sixteen blocks and a distinguished index

[中文](README.zh-CN.md) · [Counterexample PDF](P001-v0.2.pdf) · [Original v0.1 note](P001.pdf) · [TeX](P001.tex) · [Example](witness.json) · [Project](../../README.md)

**v0.3 · The maximum is exactly 451,392.** The [v0.2 counterexample](counterexample.md) is optimal. A maximizing family consists of the seven six-subsets of a seven-set and three other six-sets taken three times each. The four underlying sets must meet pairwise in at most one point, and that condition suffices.

[Proof](optimum.md) · [English PDF](P001-v0.3.pdf) · [中文 PDF](P001-v0.3.zh-CN.pdf) · [Lean theorems](formal/Optimum.lean) · [Reproduction guide](VERIFICATION.md)

The [v0.1 release](https://github.com/liucy0417/Conjecture-Notebook/releases/tag/p001-v0.1) preserves the original question. [@liucy0417](https://github.com/liucy0417) contributed the question, counterexample and solution with AI assistance.

## Question

Let $B_1,\ldots,B_{16}$ be an indexed family of six-element subsets of $[33]=\{1,\ldots,33\}$. Repeated blocks are allowed. An outcome is a pair $(D,j)$ with $D$ a six-element subset of $[33]$ and $j\in[16]$. The draw $D$ may itself be one of the blocks.

Count the pair **once** if any of these conditions holds.

1. Some block meets $D$ in at least five elements.
2. At least three indices $i$ satisfy $|B_i\cap D|=4$. Equal blocks at different indices count separately.
3. The distinguished block $B_j$ meets $D$ in exactly four elements.

**Original conjecture (false).** The maximum number of favorable pairs is **442,113**. The challenge was to prove this upper bound or exhibit a family scoring at least **442,114**.

The key tension is between repetition and overlap. With no higher hit, a draw hitting exactly one block in four places earns one point. Hitting two earns two. Hitting three earns sixteen. Repetition is a reliable way to cross this threshold. Could overlaps between different blocks cross it more often?

## Original construction

Use three copies of each of the five disjoint blocks $\{6k+1,\ldots,6k+6\}$ for $0\le k<5$. Use the remaining slot for $\{1,7,13,31,32,33\}$. Two distinct block types meet in at most one point. A draw meeting both in at least four would have size at least $4+4-1=7$, which is impossible.

For one block, the counts of draws hitting at least five and exactly four are respectively

$$
A=1+6\cdot27=163,\qquad B=\binom64\binom{27}2=5{,}265.
$$

Each tripled block contributes $16(A+B)=86{,}848$ pairs. The last block contributes $16A+B=7{,}873$. These contributions are disjoint, giving **442,113**.

## The earlier counting bound

Fix $D$. Let $z$ count indices with at least five hits, and $y$ count those with exactly four. The number of favorable labels is

$$
f(D)=\begin{cases}16 & z\ge1 \text{ or } y\ge3,\\ y & \text{otherwise.}\end{cases}
$$

In each case $f(D)\le16z+16y/3$. Summing over all draws, each of the sixteen indices is counted $A$ times in $z$ and $B$ times in $y$. Combining this with the [v0.2 example](counterexample.md) gave the following interval before the proof in v0.3.

$$
451{,}392\ \le\ \max \sum_D f(D)\ \le\ 16^2(A+B/3)=491{,}008.
$$

The [sharp loss bound](optimum.md) now reduces the upper endpoint to 451,392.

## Why these conditions?

The motivating model is a simplified ordinary-prize version of Shuangseqiu (双色球). A ticket has six red numbers and one of sixteen blue labels. Sixteen tickets cost 32 units. Assume the first four prize levels each exceed 32. Exclude extra prizes, promotions and exceptional changes. A favorable outcome has **total payout strictly above 32**, subject to a guarantee of some prize on every outcome. The finite definition above controls the question even if lottery rules change.

One red block hits at least three numbers on $\sum_{h=3}^6\binom6h\binom{27}{6-h}=63{,}928$ draws. Since $16\cdot63{,}928<\binom{33}6$, some draw has at most two hits on every ticket. To ensure a prize on that draw for every blue label, all sixteen labels must appear. Conversely, using each label once suffices. We may therefore index by blue label.

Five or more red hits, or four with the correct label, suffice. Otherwise the matching-label ticket pays 5 or 10, and each other four-hit ticket pays 10. Two such tickets give at most 30 in total. Three give at least 35. This proves the reduction. It concerns outcome counts only and implies no positive expected return.

## Reproduction

In this directory, use Python 3.10 or later. No third-party packages are required.

```sh
python3 -B check.py
python3 -B audit.py
python3 -B check.py witness.json
python3 -B audit.py witness.json
python3 -B -m unittest -v test_counts
```

| Favorable labels per draw | Number of draws for the original witness.json |
| ---: | ---: |
| 0 | 1,075,000 |
| 1 | 5,265 |
| 16 | 27,303 |

[check.py](check.py) enumerates every draw with four or more hits on at least one block, scoring by both the definition and the payout threshold. [audit.py](audit.py) independently evaluates all 1,107,568 draws using sets and the payout rule. Both count the same 17,721,088 possible pairs. Neither searches all families.

The default is [counterexample.json](counterexample.json). To test a candidate, replace the filename with your JSON file in either command. Supply 16 rows of six distinct integers from 1 to 33. Repeated rows are valid. To build the note, run `xelatex P001.tex` twice with Liberation Serif and Liberation Sans installed.

## Background and attribution

- D. Cushing and D. I. Stewart, [Applying constraint programming to minimal lottery designs](https://arxiv.org/abs/2307.12430). Minimum covering designs.
- C. Liu, J. Liu and C. P. Teo, [From Coverage to Pairwise-Overlap](https://sme.cuhk.edu.cn/sites/default/files/2025-12/Book_of_Abstracts_12_25_v1.pdf#page=41), POMS-HK 2026, session B2, conference abstract. Related work on overlap under a budget constraint.
- [Prize rules that motivated the model](https://www.sxfc.gov.cn/upload/resources/file/2026/01/16/526598.pdf) (Chinese).

We have not identified a prior proof of this exact theorem in the sources examined. Earlier references and independent review are welcome. OpenAI ChatGPT/Codex assisted with formulation, literature search, counterexample discovery, proof development, Lean formalization, testing, review and writing. Three separate AI reviews were performed. No external human peer review or priority is claimed.
