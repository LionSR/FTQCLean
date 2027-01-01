# Exact redundancy for one error, in both directions

Fix binary stabilizer codes of distance at least three, including
degenerate codes. A fixed state is allowed where the payload is zero.
The classification at fixed length is Theorem 1 of Yu, Bierbrauer,
Dong, Chen and Oh, [*All the stabilizer codes of distance 3*](https://arxiv.org/abs/0901.1968).
The proof below uses a numerical hole test. The payload and rate
inversions, rounding analysis and operational prices are further
results in this library.

## Three small integer computations

Write $F(n,r)$ for the test

$$2^r=3n+1\quad\text{or}\quad 2^r=3n+8\quad\text{or}\quad 2^r\ge 3n+12.$$

All logarithms here are binary. The Lean definitions are executable.

* **At fixed length** $n\ge5$ and $0\le r\le n$, a code with exactly
  $n-r$ logical qubits exists iff $F(n,r)$. Set
  $h=\lceil\log(3n+1)\rceil$. The optimum is $h$ if $F(n,h)$ and
  $h+1$ otherwise. For $n<5$ every site must be spent on redundancy.
  See `exists_single_iff` and `leastRank_three` in
  [SingleExact.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/SingleExact.lean).
* **At fixed payload** $k>0$, put $b=\lceil\log(3k+13)\rceil$.
  The least length `singleSize` is $k+b$ if $F(k+b,b)$ and $k+b+1$
  otherwise. For $k=0$ it is zero. In particular, the overhead for
  $10^3,10^6,10^{12}$ logical qubits is exactly $12,22,42$ sites
  respectively. See [SingleSize.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/SingleSize.lean).
* **At fixed rate** at least $1-1/a$, for an integer $a\ge2$ and
  positive payload, put $m=\lceil\log(3a)\rceil$ and
  $b=\lceil\log(3am+1)\rceil$. The minimum `densitySize` is the
  smallest of $(b+1)a$ and those $ba+j$ for $j=0,1,2,3$ passing
  $F(ba+j,b)$. These four tests suffice because when $ba$ fails
  the hole test but still fits in the cube, increasing the length
  by four would exceed the volume budget at rank $b$. See
  [SingleDensity.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/SingleDensity.lean).

| Rate required | Shortest length | Minimum redundancy there |
|---:|---:|---:|
| $1/2$ | 12 | 6 |
| $2/3$ | 21 | 6 |
| $9/10$ | 80 | 8 |
| $33/34$ | 341 | 10 |
| $99/100$ | 1,200 | 12 |
| $389/390$ | 5,461 | 14 |
| $999/1000$ | 16,000 | 16 |
| $1-10^{-6}$ | 27,000,000 | 27 |
| $1-10^{-12}$ | 48,000,000,000,000 | 48 |

The $33/34$ and $389/390$ rows illustrate the difference between
rounding a rate constraint and finding a feasible code. One extra
site buys enough syndrome structure at both boundaries. At fixed
length the minimum rank can also **decrease** as length increases.
It is $7,8,7$ at lengths $38,39,40$. Those jumps are included in
[the regression checks](../../tests/SingleExact.lean).

To compute a table, build the imported modules once, then run
[the Lean calculator](../../tools/single_budget.lean). Each command
prints CSV and accepts several input sizes.

```sh
lake build FTQCLean.FT.Memory.CheckBudget.PackedPlan FTQCLean.FT.Readout.Bounds.WireTime FTQCLean.Stabilizer.CheckCost.Redundancy.SingleDensity
lake env lean --run tools/single_budget.lean length 38 39 40
lake env lean --run tools/single_budget.lean payload 1000 1000000 1000000000000
lake env lean --run tools/single_budget.lean rate 34 100 390 1000
```

## How quickly does the minimum length grow?

Let $D(a)$ be the rate minimum, $L=\log(3a)$ and
$R(a)=D(a)/a-L-\log L$. The finite bounds are

$$0\le R(a)\le 1+\log\!\left(1+\frac{\log L+4}{L}\right).$$

Thus $(D(a)/a-L)/\log L\to1$. The next term cannot be a single
constant. **The set of cluster points of $R$ is exactly $[0,1]$.**
In particular an estimate $D=a(L+\log L+c)+o(a)$ with one fixed
$c$ is impossible. The rounding term matters on the scale of a
whole additional check at the target rate.

For example, let $1/2<c<1$ and
$a_r=\lfloor c2^r/(3r)\rfloor$. Eventually $D(a_r)=ra_r$ exactly,
and $R(a_r)\to-\log c$. The same limit holds whenever $a_r\to\infty$
and $3a_r r/2^r\to c$. The proof uses the finite window

$$2^{r-1}\le 3(r-1)a,\qquad 3ra+12\le2^r,\qquad r\ge4,$$

which forces $D(a)=ra$. The endpoints follow by closedness of the
cluster set. See [DensityRounding.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/DensityRounding.lean),
[DensityWindow.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/DensityWindow.lean)
and `SingleDensity.cluster_iff` in
[DensityLimits.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/DensityLimits.lean).

## Why the test is exact

For a pure code put the $3n$ single-error syndromes and zero in
the $r$-cube. The complement consists of distinct nonzero columns
with zero binary Gram matrix. For a cut by a linear functional its
size is even. The words of weight divisible by four form a linear
subspace, and at most one column is invisible to all of them.
Averaging the cuts and using the zero sum gives the half bound
`F2.WeightFloor.GramZero.half`. The gap argument leaves only
$0,7,8$ or at least $11$ missing columns. Eight is incompatible
with $2^r=3n+9$. The degenerate case uses the stronger local
packing margin and the short shadow obstruction. See
[GramGap.lean](../../FTQCLean/Binary/WeightFloor/GramGap.lean) and
[SingleHoles.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/SingleHoles.lean).

For sufficiency, construct commuting partial line spreads. At
rank $s+2$, $s\ge6$, peel off $2^s$ tagged sites if at least five
sites would remain. The suffix uses at most $s$ rows. Otherwise,
above the small cases, use a suffix of length ten or eleven and
an even prefix. [Stabilizer/CheckCost/Packets/Lengths.lean](../../FTQCLean/Stabilizer/CheckCost/Packets/Lengths.lean)
proves the needed lengths and [SpreadPasting.lean](../../FTQCLean/Stabilizer/CheckCost/Packets/SpreadPasting.lean)
proves the composition. [ShortSpreads.lean](../../FTQCLean/Stabilizer/CheckCost/Packets/ShortSpreads.lean)
and [SevenSpreads.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/SevenSpreads.lean)
supply the small witnesses.

With $n\ge5$, imposing purity under a rank **cap** changes exactly
one answer, $n=6,r=5$. A fixed qubit beside the five-qubit code
works at this budget. The MacWilliams and shadow identities force
exactly one stabilizer of weight one or two for any such code.
[SinglePurity.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/SinglePurity.lean)
proves this and restricts its weight distribution to two possibilities.

## When this is the actual memory minimum

Assume the ideal syndrome-increment model of
[the memory sizing note](memory-sizing.md), a nonempty schedule
of $J$ block-rounds and local stochastic Pauli noise at rate
$0\le p\le1$. If $N$ is either minimum above for positive payload
or the reciprocal rate target, and

$$J\binom N2 p^2\le\varepsilon<\min(1,Jp),$$

then $N$ is also the exact operational minimum against every such
noise law. The lower bound permits joint processing and correlations
across rounds. For $J=10^6$, $p=10^{-8}$ and $\varepsilon=10^{-4}$
the minimum for 1,000 logical qubits is 1,012 sites and the 99%
rate minimum is 1,200. At $p=10^{-10}$ and $\varepsilon=10^{-5}$
the 99.9% rate minimum is 16,000. See
[FT/Memory/BlockSize/SingleExact.lean](../../FTQCLean/FT/Memory/BlockSize/SingleExact.lean).

The classification concerns stabilizers. It does not classify
unrestricted subspaces. The memory implication assumes perfect
syndrome increments and a mandatory answer. It does not give a
threshold for noisy extraction.
