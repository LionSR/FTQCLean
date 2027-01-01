# The minimum time, and the price of saving a layer

Take $n=b^4$ data sites, $b=2^e$, and require at least $n-6b$ logical
qubits at distance at least three. Use the
[direct readout model](direct-scaling.md) with all-to-all connectivity,
ideal operations, product inputs, copying CNOTs and two-qubit layers.
The time counts the entire coherent part before product measurement.

**For $e\ge6$ the minimum is $3e+4$ layers even if controls are
unlimited.** At this deadline the minimum control count divided by $n$
tends to $9/10$. The minimum two-qubit gate count divided by $n$ tends
to $69/10$. One sequence of circuits attains both limiting constants.
Allowing one more layer takes the two constants to $3/4$ and $27/4$.

The new results are `PauliReadout.Latin.six_fast` in
[FT/Readout/Latin/Speed.lean](../../FTQCLean/FT/Readout/Latin/Speed.lean) and
`six_limit` and `fixed_curve` in
[FT/Readout/Latin/Curve.lean](../../FTQCLean/FT/Readout/Latin/Curve.lean).
They strengthen the [power-of-two trade](latin-readout.md) by
using the last fanout layer for data gates as well.

## Finite checks

All the rows below have **minimum depth at the listed control
budget**, ranging over codes as well as schedules. When $b=64$
no increase in the width can beat the first row for that block.

| Data sites | Required payload | Controls | Layers | Two-qubit gates achieved |
|---:|---:|---:|---:|---:|
| 1,048,576 | 1,048,384 | 946,176 | 19 | 7,237,440 |
| 1,048,576 | 1,048,384 | 786,432 | 20 | 7,077,696 |
| 16,777,216 | 16,776,832 | 15,138,816 | 22 | 115,801,728 |
| 16,777,216 | 16,776,832 | 12,582,912 | 23 | 113,245,824 |
| 16,777,216 | 16,776,832 | 9,830,400 | 25 | 110,493,312 |
| 16,777,216 | 16,776,832 | 6,291,456 | 30 | 106,954,368 |

At 22 layers in the larger block, every competitor needs at least
14,147,853 controls and 110,052,555 gates. See
[FT/Readout/Latin/Fast.lean](../../tests/LatinFast.lean) and
[LatinReadout.lean](../../tests/LatinReadout.lean). At $b=32$ the
19-layer optimum is conditional on the stated width. The tests
do not rule out 18 layers with more controls.

## All fixed offsets

Write $a=3u$, $n=b^{2u}$, $r=ab$, $u\ge2$, with $n-r$ logical
qubits requested. Put $L=(2u-1)e$. Write $A_*(T)$ and $G_*(T)$
for the separate minima under a deadline $T$. The competitors can
use other codes, redundant generators, unequal group sizes, and
arbitrary overlap. The minima refer only to the direct model.

* With $p=\lfloor\log_2 a\rfloor$ and $e\ge p+5u$, the absolute
  minimum depth is $L+a-p$. This finite result also allows $u$
  to grow. The condition on $e$ is sufficient. `six_fast` needs
  less for $u=2$.
* For fixed $u$, take $d\ge a$, $v=2^p<d<2v$, $T=L-p+d$.
  The offsets $d-p$ cover every integer from the minimum upward.
  Within a dyadic range the offsets are consecutive. After $2v-1$
  the next range begins at $2v+1$ with $p$ increased by one.
  For fixed $d,p$ as $e\to\infty$,
  $$
     \frac{A_*(T)}n\longrightarrow\frac{a(v-1)}{v(d-1)},\qquad
     \frac{G_*(T)}n\longrightarrow a+\frac{a(v-1)}{v(d-1)}.
  $$

The lower bound cuts the fanout trees at layer $h=L-p$. Copying
and early work compete for the same ports. The work of any
basis is at least $an-E$, where $E$ is the light-column allowance.
The basis has at most $r$ rows. The first $h+1$ layers can account
for at most $r2^h=an/v$ interactions. Only $d-1$ layers remain,
and the required control copies also have to be paid for in gates.

For the upper bound, partition the addresses by all differences
from the first symbol pair with one bit omitted.
[FT/Readout/Latin/Cosets.lean](../../FTQCLean/FT/Readout/Latin/Cosets.lean)
allows **batches of $2b$** per check, independent of $u$. Each
batch has even intersections after imposing any two check labels,
so the lifted schedule has no crossing corrections. A small
bipartite scheduling problem allocates entire batches. At the
fastest six-incidence deadline this uses
$12b^2\lceil3b^2/40\rceil$ controls.

[FT/Readout/Latin/Price.lean](../../FTQCLean/FT/Readout/Latin/Price.lean)
shows that when the finite hypotheses of `trade` hold, the width
exceeds $A_*(T)$ by at most $2br+\lfloor E/(d-1)\rfloor$.
The gate count exceeds $G_*(T)$ by at most this much plus $E$.
For $u=2$ one can take $E=18b^3+9b^2+43b+2$.

## A growing amount of time

For **any** integer sequence $s\to\infty$ with
$s=o(b^{2u-2})$, fixed $u\ge2$, and deadline $T=L+s$,
[FT/Readout/Latin/Law.lean](../../FTQCLean/FT/Readout/Latin/Law.lean) proves

$$
  A_*(T)\sim\frac{an}{s},\qquad G_*(T)\sim an.
$$

Under the stronger condition $s=o(b)$ it proves the second term

$$
  G_*(T)-an\sim\frac{an}{s}.
$$

Thus taking $s$ of order $\log n$ keeps logarithmic time while
reducing the controls to order $n/\log n$ and reaching the optimal
linear gate constant. These results make no locality, noisy-gate
threshold, or general quantum-circuit optimality claim.
