# When does rounding give the exact readout size?

In the ideal all-to-all [direct readout model](readout-circuit.md)
at distance three, let $k$ be the payload and $n$ the number of data
sites. Give a circuit one of these two gate allowances.

| Budget | Two-qubit gates allowed |
| --- | --- |
| [Fixed premium](paired-latin.md) | $n+2k+\lfloor(23/3)\sqrt k+g\rfloor$ |
| [Fixed total](total-gates.md) | $\lfloor 3k+(32/3)\sqrt k+g\rfloor$ |

Use the same surcharge $g=c k^\alpha$ above the leading prices,
where $c>0$ and $1/4<\alpha<1/3$. On a set of payloads of
**natural density one**, the exact optimum under both budgets is

$$\boxed{s=\left\lceil 3\sqrt k+\frac73-\frac{3c^2}{14}k^{2\alpha-1/2}\right\rceil.}$$

One direct circuit fits the smaller allowance at length $k+s$
and uses at most $s$ layers, $s$ controls and $s$ spare sites.
Every relaxed competitor at either budget, at any length, needs
at least $s$ of **each**. The exceptional set is common to all
three resources and all cost functions below. For every sufficiently
large $k$, including the exceptions, there are two adjacent integer
bounds (possibly equal) containing the prediction and all the
normalized optima.

This fills the interval between the [fourth-root distribution](critical-readout.md)
and the [growing advantage of a fixed total](cubic-readout.md).
The surcharge is measured from the displayed leading prices.
The two true minimum prices have fourth-root corrections.

## How much does rounding cost?

A cost $R$ of spare sites, controls and layers has weight $w>0$
when it is at least $w$ times the smallest input and equals $ws$
on the diagonal $(s,s,s)$. This includes one resource, their maximum
and nonzero sums with nonnegative integer weights. Write $F$ for
the minimum cost divided by $w$ under either budget. Put

$$A=g^2/\sqrt k,\qquad C=3\sqrt k+7/3-(3/14)A,\qquad
L(x)=\min(1,\max(0,x)).$$

For every real $x$, the fraction of $0\le k<N$ with $F-C<x$
tends to $L(x)$. The rounding error has the uniform distribution
on $[0,1]$ in this sense. Its mean tends to $1/2$, so

$$\lim_{N\to\infty}\frac1N\sum_{k<N}
\left(F(k)-3\sqrt k+\frac3{14}A(k)\right)=\frac{17}{6}.$$

These are averages over payloads. There is no randomness in the circuit.
A finite prefix, including any infeasible budgets there, does not
affect the limits.

The same results hold when $g/k^{1/4}\to\infty$, $g^3/k\to0$
and $A(k)-A(\lfloor\sqrt k\rfloor^2)\to0$. The last condition
controls variation within each interval between squares. Only the
frequency and average results need it. The adjacent bounds do not.

## The cube-root transition

Now let $g=c k^{1/3}$ with $c>0$. Ask whether **one** direct
circuit at the fixed total saves at least $d+1$ of all three
resources against **every** relaxed competitor at fixed premium,
where $d$ is a nonnegative integer. The lower and upper limits
of the fraction of such payloads lie in

$$\left[L\!\left(\frac{27}{686}c^3-d\right),
         L\!\left(\frac{99}{686}c^3-d\right)\right].$$

* At $c=1$ the frequency of a one-unit gain is bounded below
  by $27/686$ and above by $99/686$ in the limit, about 3.94%
  to 14.43%. The fixed total eventually matches or improves on
  the premium at every payload. A two-unit gain is eventually impossible.
* At $c=3$ a one-unit gain is guaranteed for every sufficiently
  large payload, since $27\cdot 3^3/686>1$.

These frequency bounds also hold for the event $P-T\ge d+1$,
where $P$ and $T$ are the normalized optima at fixed premium
and fixed total, possibly for different cost functions. The
lower and upper limits of the **average** of $P-T$ lie in
$[27c^3/686,99c^3/686]$. The inequalities do not identify an
exact frequency or mean at the transition.

More generally suppose $g/k^{1/4}\to\infty$, $g/\sqrt k\to0$
and $g^3/k\to z$ finite. For each row and every $\epsilon>0$,
the following bounds hold for all sufficiently large payloads.

$$\left\lceil C-u-\epsilon\right\rceil\le F\le
\left\lceil C-l+\epsilon\right\rceil.$$

| Budget | $l$ | $u$ |
| --- | ---: | ---: |
| Premium | $153z/686$ | $27z/98$ |
| Total | $108z/343$ | $18z/49$ |

With the same variation condition on $A$ as above, the lower and
upper limits of the fraction with $F-C<x$ lie between $L(x+l)$
and $L(x+u)$. The mean error has lower and upper limits between
$1/2-u$ and $1/2-l$. The gain bounds apply with $z$ in place of $c^3$.

## Finite savings

A panel at price $l$ and an obstruction to the next smaller cap
at price $u$ certify the same optimum $s$ throughout the inclusive
premium interval $[l,u]$ and total interval $3k+s+[l,u]$.
These intervals are sufficient. The tests do not require the
endpoints to be maximal.

| $k$ | $s$ | $l$ | $u$ |
| ---: | ---: | ---: | ---: |
| $10^{20}$ | 29,999,999,981 | 76,667,664,552 | 76,667,687,479 |
| $10^{40}$ | 299,999,999,999,999,997,860 | 766,666,667,666,544,432,374 | 766,666,667,666,777,765,156 |
| $10^{36}$ | 2,999,999,999,999,142,858 | 7,666,668,666,666,307,895 | 7,666,668,666,666,981,939 |
| $10^{36}$ | 2,999,999,999,999,142,857 | 7,666,668,666,667,474,556 | 7,666,668,666,668,148,601 |

At $k=10^{20}$ and $g=k^{3/10}=10^6$, the first row covers
**22,928** consecutive budgets of each kind. The premium is
76,667,666,666. Its allowance can fall by 2,114 gates. The fixed
total can fall by **2,133 gates**, from 300,000,000,106,667,666,666
to 300,000,000,106,667,664,533. In both cases every optimum
stays the same. The [inverse price bounds](gate-refund.md)
also show that a total cut of 2,320 gates is impossible.
At $k=10^{36}$ and $g=2k^{1/3}$ the premium
is in the third row and the total is in the fourth. The exact
gain is one of each resource.

## How the proof works

Set $t=\lfloor\sqrt k\rfloor$, $v=\sqrt k-t$ and test saving $r$
from $3t+1$. Write $D=63(k-t^2)+(56+42r)t$. The position between
squares matters at this scale. With $E=r+C-(3t+1)$ it cancels to
first order by the exact identity

$$D-9g^2-42E\sqrt k=-63v^2-(56+42r)v.$$

The trial $3t+1-r=\lceil C-x\rceil$ has $r/A\to3/14$,
as does the trial one layer below it. The right side divided
by $\sqrt k$ tends to zero. In the squared price comparison,
for any fixed $a,b$ and $qg/\sqrt k\to0$,

$$\frac{(3g+ar+q)^2+br^2-9g^2}{\sqrt k}\to\frac{9a}7z.$$

The [unequal panel](unequal-latin.md) gives $a=51/7$ and the
exclusion gives $a=9$ at fixed premium. At fixed total each
increases by three. Comparing to $42E$ gives the four coefficients
in the table. The proof keeps the integer ceilings on both sides.

For frequencies, on $k=t^2+i$ the center differs from
$C(t^2)+3i/(2t)$ by a term tending to zero. On the grid
$x+mi/n$ with $0\le i<n$ and positive integer $m$, the number
of ceilings increased by adding $b$ differs from $nL(b)$ by
at most $m$, uniformly in $x$. Shifting the grid by an integer
number of indices makes the sum telescope. The two nearest shifts
bound an arbitrary displacement. Summing over square intervals
and bounding the final incomplete interval gives the frequency
law. Finite upper and lower sums then give the mean.

The direct construction accounts for sign repairs and fanout.
The relaxed lower bounds permit free sign repairs and arbitrary
interleaving. The model excludes routing, noisy gates and decoding.

## Lean entry points

| Result | Proofs |
| --- | --- |
| Rounding and price | [`cut_ratio`](../../FTQCLean/Stabilizer/CheckCost/TotalGates/Whole.lean), [`demand`](../../FTQCLean/Stabilizer/CheckCost/TotalGates/WholeDemand.lean), [`price`](../../FTQCLean/Stabilizer/CheckCost/TotalGates/WholePrice.lean) |
| Grid count and frequencies | [`CeilingGrid.count`](../../FTQCLean/ForMathlib/Analysis/CeilingGrid.lean), [`Approx.density`](../../FTQCLean/ForMathlib/Analysis/CeilingFrequency.lean), [`slow_pow`](../../FTQCLean/ForMathlib/Analysis/SquareDrift.lean), [`UniformMean.tendsto`](../../FTQCLean/ForMathlib/Analysis/UniformMean.lean) |
| Common optimum | [`adjacent`, `Match.direct` and `Match.optimal`](../../FTQCLean/FT/Readout/TotalGates/Whole.lean), [`match_density`](../../FTQCLean/FT/Readout/TotalGates/WholeFrequency.lean) |
| Transition | [`GainTest.frequency`](../../FTQCLean/FT/Readout/TotalGates/WholeGap.lean), [`Measured.uniform`](../../FTQCLean/FT/Readout/TotalGates/WholeLaw.lean), [`Measured.constant_term` and `gap_mean`](../../FTQCLean/FT/Readout/TotalGates/WholeMean.lean) |
| Power laws | [`power_cap`, `power_match`, `power_mean`, `one_frequency`, `one_range` and `three_gain`](../../FTQCLean/FT/Readout/TotalGates/WholePower.lean) |
| Integer checks | [`Plateau.of_panel`](../../FTQCLean/FT/Readout/TotalGates/WholeFinite.lean), [examples](../../tests/WholeReadout.lean) |
