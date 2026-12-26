# P001 · The maximum and its equality cases

[Problem](README.md) · [English PDF](P001-v0.3.pdf) · [中文 PDF](P001-v0.3.zh-CN.pdf) · [Lean sources](formal/) · [Reproduce](VERIFICATION.md)

**v0.3 · 27 December 2026.** The example is public in [p001-v0.2](https://github.com/liucy0417/Conjecture-Notebook/releases/tag/p001-v0.2). The [maximum and all equality cases](formal/Optimum.lean) and the [fixed prize model](formal/Ordinary.lean) have been checked in Lean 4.36.0 with mathlib. The last section counts isomorphism classes separately by hand and by computer.

## Claim

Choose sixteen indexed six-element subsets of a 33-point set, with repetitions. For a draw $D$ of size six, write $z$ for the number of indices giving five or six hits and $y$ for the number giving exactly four. The score of the draw is 16 if $z>0$ or $y\ge3$, and $y$ otherwise. Sum over all draws.

**The maximum is 451,392.** Up to indexing, the maximizing families consist of every six-subset of a seven-set $U$, and three copies of each of three six-sets $V_i$. Every two of the four underlying sets meet in at most one point.

For sufficiency, the four classes of draws hitting an underlying set at least four times are disjoint. For four hits on $U$, any one of three points may be deleted while retaining all four hits. For at least five hits on $U$, delete a point outside the draw. A hit of size at least four on any $V_i$ suffices by triplication. Thus every draw in these classes earns 16 points and all others earn zero. With

$$
N_b=\sum_{j=4}^6 \binom bj\binom{33-b}{6-j}
$$

we obtain $16(N_7+3N_6)=16(11928+3\cdot5428)=451392$. Disjoint underlying sets fit inside 33 points.

## Why the upper bound can be proved locally

The score rewards concentrating hits in groups of three, yet a fourth hit on the same draw brings no additional labels. To quantify this trade-off, remove every type that already has three copies and assign the remaining score to individual indices. A single block has fifteen ways to leave a four-point core. For each core, count the other blocks that can help it reach the threshold. If few can help, the score is low. If many can help, they must share a fixed score. The estimates below give a minimum loss in both cases. Only the seven-block construction attains the minimum needed for equality.

## Reduction to multiplicity at most two

Suppose $h$ different blocks have multiplicity at least three. Remove all their copies, charging at most $16N_6=86848$ for each type. Indeed, on a draw missing every removed type in the sense of having at most three hits on each, the score is unchanged. Else the charge suffices. The residual score uses the same function of $z,y$ with the constant 16 unchanged. Put $s=16-3h$. There are $b\le s$ remaining indices, each type occurring at most twice. If $s=1$ the residual score is at most $16\cdot163+5265=7873$. Write $F_s$ for the residual score even when $b<s$.

Triple the score and distribute it among indices. On a draw with $z>0$, give $48/z$ to each high index (at least five hits), zero elsewhere. When $z=0$, give each four-hit index 3 for $y=1,2$, or $48/y$ for $y\ge3$. Charge the loss from an allowance of 48 per high index and 16 per four-hit index. All losses are nonnegative. A block is high on 163 draws and has exactly four hits on 5265, so

$$
3F_s=92064b-\sum_B L_B,\qquad 92064=48\cdot163+16\cdot5265.
$$

Here $L_B$ is the loss of one indexed copy over all draws. The formal proof multiplies by seven and uses integer lower estimates for these losses. On a high index the scaled estimates for $z=1,2,3\ldots6,\ge7$ are $0,168,224,288$. For four hits the unscaled estimates are $16$ when $z>0$ and $13,0,4$ when $z=0$ and $y\le2,y=3,y\ge4$, respectively. Put $C(t)=\binom t2$, $[x]_+=\max(x,0)$.

## Local data at one block

Fix a copy of $B$, of total multiplicity $m=1,2$. For each $i\in B$, let $d_i$ count indices obtained from $B$ by replacing just $i$. Write $a$ for the number of positive $d_i$, $w$ for the number at least two, and $n=6-a$. For each positive position all 27 replacements as draws have at least $m+1$ high indices. The draw $B$ itself does too if $a>0$. For $m=2$ all 163 high draws already have loss at least 24. This gives the respective high-draw loss bounds

$$
Z_1=648a+24\mathbf 1_{a>0},\qquad Z_2=3912+216a+8\mathbf 1_{a>0}.
$$

For each pair $P=\{i,j\}$ in $B$ use the core $A=B\setminus P$. Let $e_P$ count indices replacing exactly the two points of $P$. Then $c=m+d_i+d_j+e_P$ blocks contain $A$. The 351 draws with intersection exactly $A$ correspond to pairs of the 27 outside points. Let $u$ be the number of distinct outside points used by blocks containing $A$. Any pair touching one of these points gives a high index and hence loss 16 for $B$.

- When $c\ge3$, necessarily $u\ge1$. The loss on the 351 draws is at least $16\cdot351-(48/c)C(27-u)$. Thus for $u\ge1$ the lower bounds for $c\ge3$ and $c\ge4$ are 416 and 1716. They become 816 and 2016 if $u\ge2$.
- Whenever $e_P>0$ the loss is at least $51\cdot16=816$, including $c=2$, since $u\ge2$.
- If $c=2,e_P=0$, remove the outside point used by the second containing block if there is one. This leaves $v=26$ outside points for $m=1$ or $v=27$ for $m=2$. Mark the remaining outside points occurring in a block meeting $A$ in exactly three points. Let $x$ remain unmarked. Two marked points give a high hit or at least four four-hits, with loss at least 4. Two unmarked points give loss 13 unless a block meeting $A$ in exactly two points contributes a further hit. Each of the at most $s-2$ other blocks can cover at most six such pairs. Thus a bound is

$$
16(351-C(v))+13[C(x)-6(s-2)]_++4C(v-x).
$$

For $v=26$ its minimum is at least 728 for all $s\le16$. For $v=27$ use $b_s=816,684,364,364,364$ for $s=4,7,10,13,16$ respectively, already capped at 816 so the bound covers $e_P>0$ too. For $m=2$ these estimates suffice, giving

$$
L_B\ge Z_2+C(n)b_s+an\cdot416+C(a)\cdot1716 .
$$

## Single copies and the missing pairs

Take $m=1$ from now on. Form a simple graph on the $n$ zero positions of $d$. Join a pair $P$ when $e_P>0$. Let $r$ be its edge count and $k=C(n)-r$. Edges contribute at least $816r$. The nonedges are exactly the cores with $c=1$.

On the $351k$ draws for these nonedges, let $I$ be the sum of the numbers of *other* indices hitting at least four points. On a draw with at most one such index the loss of $B$ is at least 13. At most $I/2$ draws have two or more, giving loss at least $13[702k-I]_+/2$ on this class.

To bound $I$, let $R=B\setminus T$ for another block $T$, and $\ell=|R|$. On core $A=B\setminus P$ we have $|T\cap A|=6-|R\cup P|$. For three core hits, the outside pair must meet one of the $\ell$ outside points of $T$, giving $351-C(27-\ell)$ possibilities. For two hits, both outside points must be in $T$, giving $C(\ell)$ possibilities. The resulting bounds per index are

| $\ell$ | Bound on contributions to $I$ | Reason |
| --- | --- | --- |
| 1 | $26k$ | Deleted position is positive, so outside every nonedge. |
| 2 | $50t+k$ | The $t$ nonedges meeting $R$ once contribute 51 each, the remaining $k-t$ contribute 1 each. No nonedge equals $R$. |
| 3 | $72\min(k,3)+3k$ | At most three nonedges lie in $R$ and contribute 75 each. Every other nonedge contributes at most 3. |
| 4 | $6\min(k,6)$ | Only pairs in $R$ can contribute. |
| 5, 6 | 0 | Too few hits. |

Select $g=a+w$ one-point replacements, one at each positive position and one further at each position with $d_i\ge2$. Select one index per graph edge. There are at most $q=s-1-g-r$ further indices. If graph degrees are $\delta_i$, the sum of $t$ over selected edges equals $\sum_i\delta_i(n-1-\delta_i)$. This integer is even since $\sum_i\delta_i=2r$ and $\delta_i^2\equiv\delta_i\pmod2$. Cauchy–Schwarz gives $2r(n-1)-4r^2/n=4rk/n$ as an upper bound. Rounding down to an even integer gives

$$
J=2\left\lfloor 2rk/n\right\rfloor
$$

for $n>0$, with $J=0$ for $n=0$. For a deletion pair inside the graph, $t\le 2(n-2)$. For one meeting the zero positions at most once, $t\le\max(0,n-1)$. Thus, with $t_*=\max(0,2n-4,n-1)$, a bound for any further index is

$$
M=\max\{26k,50\min(k,t_*)+k,72\min(k,3)+3k\}.
$$

The fourth row is bounded by $26k$. Consequently $I\le I_*=26kg+50J+rk+qM$. Use the lower bound $W=13[702k-I_*]_+/2$ on the loss over nonedges.

If $a=6,w=0$, each position has exactly one replacement. If two added points differ, the corresponding pair has $u\ge2$, giving an extra 400 over the 416 already charged. Otherwise the seven blocks are the six-subsets of one seven-set. Each of these seven blocks as a draw has $z\ge7$, adding at least $7(48-48/7-24)=120$ to $Z_1$. Charge just 120 in either case. There are no zero positions in this case, so there is no overlap with the nonedge term.

Grouping all pairs by their zero and positive positions gives the promised single-copy bound

$$
\begin{aligned}
L_B\ge{}&Z_1+n(728(a-w)+416w)+416C(a-w)\\
 &+1716(C(a)-C(a-w))+816r+W+120\mathbf1_{a=6,w=0}.
\end{aligned}
$$

## Finite comparisons and rigidity

Minimize over integers $0\le w\le a\le6$, $0\le r\le C(6-a)$ and $a+w+r<s$. This includes every possible local profile, and relaxing feasibility is safe for lower bounds. For duplicates minimize over $0\le a\le6$. For the smaller loss bound $L$, the quantity $b(92064-L)$ is at most $s(92064-L)$, so use $86848h+\lfloor s(92064-L)/3\rfloor$.

| $h$ | $s$ | Profiles | Single | Duplicate | Upper bound |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 16 | 98 | 7459 | 9372 | 451226 |
| 1 | 13 | 95 | 9768 | 9372 | 445180 |
| 2 | 10 | 82 | 10272 | 9372 | 449336 |
| 3 | 7 | 48 | 10272 | 13056 | 451392 |
| 4 | 4 | 13 | 21936 | 14292 | 451088 |
| 5 | 1 | — | direct | — | 442113 |

Only $h=3,s=7$ can give equality. If at most six indices actually remain after removing the repeated types, they score at most $6\cdot92064/3=184128<190848$. Hence each removed type occurs exactly three times. Every remaining index must have loss 10272 and be a singleton. The only possible tuple is $(a,w,r)=(6,0,0)$. The differing-replacement case loses strictly more, so the seven blocks must be all six-subsets of a common seven-set.

Finally if two underlying sets share two points, take those points, extend to four points in each set, and complete their union to a six-point draw. It scores in both classes, forcing strict overcount in the upper bound. Conversely, pairwise intersections of size at most one preclude all such overlaps, giving the construction at the start. ∎

## Connection with the fixed prize model

Use a blue label for each of 16 tickets. A positive prize requires a matching blue label or at least four matching red points. For one ticket at most 63,928 red draws give at least three matches. Since $16\cdot63928<\binom{33}{6}$, a red draw exists on which every ticket matches at most two reds. Guaranteeing a positive prize therefore forces every blue label to occur, hence exactly once. Conversely such a bijection suffices.

Assume the top four prize classes each pay more than 32. For threshold purposes cap each single prize at 33. At least five red hits or four plus blue already passes the threshold. Otherwise the unique blue match pays 5 or 10, and each four-red match pays 10. At most two such matches pay at most 30 altogether, and three or more pay at least 35. This proves the stated score rule. The formal model in Ordinary.lean fixes this capped payout table. Special draws and extra awards are outside the model. The probability for a uniform draw is $451392/17721088$, approximately 2.5472%. No expected profit follows.

## Counting patterns after the classification

Allow arbitrary permutations of the red labels and of the blue labels. A shared point is specified by a subset of at least two of the four named groups. Each pair of groups occurs together at most once. There are $2^6$ choices with only pairwise points, $4\cdot2^3$ with one three-way point and any subset of the three remaining links, and one with a four-way point. Each extends uniquely up to relabeling by adding private points and unused points. The seven-set is distinguished. A transposition of two six-sets fixes $16+8+1=25$ patterns, a three-cycle fixes $4+2+1=7$. Burnside's lemma yields $(97+3\cdot25+2\cdot7)/6=31$ orbits. The script [checks/orbits.py](checks/orbits.py) reports both the orbits and counts on a labeled ground set. This last enumeration is outside the Lean theorems.

Problem, counterexample and solution contributor [@liucy0417](https://github.com/liucy0417). OpenAI ChatGPT/Codex assisted with the conjecture, counterexample, derivation, writing and verification. Three separate AI reviews informed the checks. External human review is pending. No priority claim is made.
