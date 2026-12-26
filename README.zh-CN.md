# 数学猜想笔记

[English](README.md) · [参与复核](CONTRIBUTING.md) · [版本记录](HISTORY.md)

由 [@liucy0417](https://github.com/liucy0417) 维护的独立数学研究项目，记录问题、反例、证明和可复算的实验。

## P001 · 16 注双色球的组合极值问题

**v0.3 已证明最大值恰为 451,392。** 在题面固定的普通奖模型内，要求每次至少中一注奖，统计总奖金严格超过 32 元的结果。全部 17,721,088 种结果等可能时，最大概率约为 **2.5472%**。保证有奖仍可能亏损，此结论不涉及期望收益。

[中文论文 PDF](problems/P001/P001-v0.3.zh-CN.pdf) · [英文论文 PDF](problems/P001/P001-v0.3.pdf) · [题目与假设](problems/P001/README.zh-CN.md) · [Lean 主定理](problems/P001/formal/Optimum.lean) · [复算指南](problems/P001/VERIFICATION.md)

### 为什么是七个数？

当没有一注中五红及以上时，从两注中四红增加到三注，有利蓝球会从两个跳到全部十六个。把七个数每次漏掉一个，得到七个六元组。任意命中其中四个数，都恰好有三种删法能保留它们。

剩余九注由三个六元组各重复三次组成。**所有最优方案都具有这种结构，且四个基础组两两至多共用一个数。** 例如，四组完全分开和四组共享同一点都能达到最大值。允许红球和蓝球分别重新编号后，共有 31 类结构。这项计数有数学推导和程序复核，尚未做 Lean 形式化。

| 版本 | 进展 |
| --- | --- |
| [v0.1 原猜想](https://github.com/liucy0417/Conjecture-Notebook/releases/tag/p001-v0.1) | 猜想 442,113 是最大值，给出相应构造和初步上界 491,008。 |
| [v0.2 反例](https://github.com/liucy0417/Conjecture-Notebook/releases/tag/p001-v0.2) | [七元组构造](problems/P001/counterexample.zh-CN.md) 达到 451,392，多出 9,279。 |
| [v0.3 完整证明](problems/P001/optimum.md) | 证明反例已经最优。最大值与全部取等条件通过 Lean 4.36.0 验证。 |

### 欢迎独立复核

尤其欢迎核对[题面与计分定义](problems/P001/formal/Scoring.lean)、[蓝球分配和奖金门槛](problems/P001/formal/Ordinary.lean)，以及第 7 页的分类计数。可以在 [Issues](https://github.com/liucy0417/Conjecture-Notebook/issues) 留下勘误、复现结果或更早的文献。项目披露 AI 协助范围，尚未经过外部人工同行评审，也不主张优先权。
