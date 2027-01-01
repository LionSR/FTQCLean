# Protecting some pairs at the price of single errors

What if all single-site errors must be correctable, but double errors
need extra protection only in one part of the device? What if the
decoder itself can decide which events to risk?

These questions give two different optimizations. In both, the
leading price of covering $b$ pairs on $n$ sites is
$\log_2(1+n+b)$ independent binary stabilizer checks. The following
bounds and limits are proved in Lean.

## A million sites

In the first three columns, choose **any** region of the indicated
size. Correct every Pauli fault on one site anywhere and every pair
in the region, with the same recovery. The fourth column is a lower
bound on splitting the register into a distance-five region and a
distance-three remainder.

| Region size | Pairs covered | Shared checks | Separate blocks need at least | Risk reduction in units of $p^2$ | Checks for that risk |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 90 | 4,005 | 22 | 38 | 4,004 | 22 |
| 562 | 157,641 | 23–24 | 43 | 157,640 | 23–24 |
| 2,562 | 3,280,641 | 25–28 | 47 | 3,280,613 | 25–28 |
| 10,698 | 57,218,253 | 29–32 | 51 | 57,216,212 | 29–32 |
| 43,402 | 941,845,101 | 33–36 | 55 | 941,708,847 | 33–36 |
| 174,402 | 15,207,941,601 | 37–40 | 59 | 15,199,100,717 | 37–40 |

The last two columns allow **any** decoder that always returns an
answer, including one that sometimes fails on single faults. Here
$0<p\le10^{-8}$ and the per-stage target in row $b$ of the risk
reduction column is $(499999500000-b)p^2$. The different pair counts
pay for possible triples within the region. The bounds apply over the
entire rate interval, with no independence assumption. The two
[region](../../FTQCLean/Stabilizer/CheckCost/Priority/Million.lean) and
[risk](../../FTQCLean/FT/Memory/FailurePrice/PairMillion.lean) certificates and
[regression examples](../../tests/PartialPairs.lean) use exact arithmetic.

## Number of pairs as the design input

Write $L(n,b)$ for the minimum when one may choose any $b$ pairs and
must correct those pairs together with all single errors. If
$n\ge8192$ and $0\le b\le\binom n2$, then
$$
\lceil\log_2(1+n+b)\rceil \le L(n,b)
\le \lceil\log_2(1+n+b)\rceil+10+(n\bmod 2).
$$
For $n\ge21846$ and $b\ge28n$ one can replace $1+n+b$ on both
sides by $1+3n+9b$ and $10$ by $7$. For feasible
$b=\lfloor c n^{1+u}\rfloor$ with fixed $c>0$ and $0\le u\le1$,
the optimum divided by $\log_2 n$ tends to **$1+u$**.

For $s\ge18$, even $n$ with $2^{s+1}\le3n$ and $n\le2^s$, **all**
$600b\le n$ cost exactly $s+2$ checks. This is also the minimum for
singles alone. At powers of two the maximum pair count at this
price has linear order, since $9b<n$ is necessary.

### How checks are shared

Use two tag bits to distinguish ordinary single errors from faults in
the protected region. Ordinary sites get three different nonzero
tags. Protected sites always give zero tags. On the other rows run
a distance-three construction and the [two-error circle](distance-five.md)
on disjoint registers. Their rows can be added, so the larger row
budget suffices. Commutators add too. To fit the specified length we
tile the ordinary part with 6, 8, 10 and 16-site packets and choose
the length of a commuting subset of the circle by binary polynomial
selection. A permutation moves the region to any requested sites.

The converse counts supports even with degenerate checks. For a
specified region of size at least 56 it also counts the three Pauli
labels per single fault and all nine per pair. Applying this stronger
count to an arbitrary family of pairs needs care. A degenerate
[star](star-memory.md) can fit twice as many labels as syndromes.

## Risk as the design input

Consider the [mandatory-answer memory](../../FTQCLean/FT/Memory/MandatoryAnswer/AnswerRank.lean)
with ideal syndrome increments and local-stochastic site faults.
For any nonempty schedule of $J$ block-rounds and total risk
$\epsilon<1$, set $\delta=\epsilon/J$. This criterion allows joint
processing, repeated blocks and correlations across rounds. Suppose
$$
n\ge8192,\quad 0<np\le1,\quad
\binom n3 p^3\le\delta\le np/2.
$$
Put
$$
B=\max(0,\lceil\binom n2-\delta/p^2\rceil),\qquad
D=\lceil\log_2(1+n+B)\rceil.
$$
The optimal rank $A(n,p,\delta)$ satisfies
$$
D-1\le A(n,p,\delta)\le D+11+(n\bmod 2).
$$
For $\delta\le\binom n2p^2$ the lower bound improves to $D$.
In particular, for **every** $u\in[0,1]$, take
$b=\lfloor n^{1+u}/4\rfloor$ and $\delta=(\binom n2-b)p^2$.
Then
$$
\frac{A(n,p,\delta)}{\log_2 n}\longrightarrow 1+u
$$
for **any** rate sequence eventually satisfying $0<np\le1$.
This resolves the transition between paying one and two checks per
address bit. No assumption that the decoder corrects singles is
needed for the lower bound. Sacrificing $a$ singletons increases the
required number of good pairs on the remaining sites by at least
$\binom{a+1}2$ when $B>0$.

### The triple remainder and higher layers

Suppose the success promise covers every support of size at most
$t$ and a family $F$ of $(t+1)$-sets. The minimal violations are the
missing $(t+1)$-sets and the $(t+2)$-sets all of whose $(t+1)$-subsets
are in $F$. Write $K(F)$ for the number of the latter. At
$(n-1)p\le1$ the exact worst-case probability of **violating the
promise**, clipped at one, is
$$
\left(\binom n{t+1}-|F|\right)p^{t+1}+K(F)p^{t+2}.
$$
A particular recovery could succeed outside its promise. By
Kruskal–Katona, if $|F|\le\binom m{t+1}$ then
$K(F)\le\binom m{t+2}$, attained on a complete region of size $m\le n$.
For pairs the second term counts triangles. Reserving up to
$\lceil3B/2\rceil$ pairs, capped at $\binom n2$, suffices throughout
the transition. The sharper triangle bound gives the table.

## Lean entry points

* [Simultaneous support packing](../../FTQCLean/Stabilizer/CheckCost/PairLayer/LayerRank.lean),
  [label counts](../../FTQCLean/Stabilizer/CheckCost/PairLayer/LayerPacking.lean),
  [sharing](../../FTQCLean/Stabilizer/CheckCost/Priority/Overlay.lean) and
  [packet lengths](../../FTQCLean/Stabilizer/CheckCost/Packets/Lengths.lean).
* [Pair bounds](../../FTQCLean/Stabilizer/CheckCost/PairLayer/PairSpace.lean),
  [limits](../../FTQCLean/Stabilizer/CheckCost/PairLayer/PairScaling.lean) and
  [exact intervals](../../FTQCLean/Stabilizer/CheckCost/PairLayer/FreePairs.lean).
* [Minimal violations](../../FTQCLean/FT/Noise/TailBounds/LayerRemainder.lean),
  [shadow bound](../../FTQCLean/ForMathlib/Combinatorics/ColexClique.lean)
  and [the exact reduction on risk intervals](../../FTQCLean/FT/Memory/CheckBudget/CliqueTrade.lean).
* [Sacrificed singles](../../FTQCLean/FT/Memory/FailurePrice/PairBalance.lean),
  [label converse](../../FTQCLean/FT/Memory/CheckBudget/Labeled.lean),
  [finite transition](../../FTQCLean/FT/Memory/FailurePrice/PairTrade.lean) and
  [all exponents](../../FTQCLean/FT/Memory/FailurePrice/PairScaling.lean).

These are space guarantees and existence results. They leave the
exact minimum inside the reported intervals, the fastest decoder
and noisy extraction circuits open.
