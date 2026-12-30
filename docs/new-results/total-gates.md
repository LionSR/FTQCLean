# Minimum total gate count at distance three

Fix the payload $k$. Let $W(k)$ be the minimum number of two-qubit
gates for [direct syndrome readout](readout-circuit.md), over all
register lengths $n$, control budgets $A$ and depths $T$. The
minimum is unchanged if sign repairs are free. The model has
all-to-all connectivity and ideal gates.

$$\boxed{W(k) = 3k + \frac{32}{3}\sqrt{k} + \Theta(k^{1/4}).}$$

This answers a different optimization question from minimizing
the [premium](paired-latin.md) $G-(n+2k)$. Shortening a register by
one site frees one gate for the premium if total cost $G$ stays
fixed. We must bound what a circuit can gain from this exchange.

## What the fourth-root term means

Set $t=\lfloor\sqrt k\rfloor$ and
$C(k)=(W(k)-3k-(32/3)\sqrt k)/k^{1/4}$. Then

$$\liminf C=\frac{\sqrt{14}}3,\qquad
\frac{\sqrt{98}}6\le\limsup C\le\frac{29\sqrt6}{18}.$$

The limit points form the whole closed interval between the two
envelopes. In particular, a single constant times $k^{1/4}$ cannot
give the next term with a smaller-order error.

For $k\ge56^8$ let $e(k)$ be the optimum premium. Let $E(k)$
be the [economical construction price](paired-latin.md#simultaneous-budgets-for-large-payloads).
We prove

$$3k+3t+1+e(k)\le W(k)\le3k+3t+4+E(k).$$

The lower bound uses the fact that every optimizing length has at
least $3t+1$ spare sites. The upper bound charges for all spare
sites used by the economical construction. The single-panel
subsequence attains the lower envelope. For panel parameter
$v\ge23$, the [position bound](readout-position.md#finite-prices)
puts it within 66 gates of the absolute optimum.
The separated high subsequence comes from the premium obstruction
at $k=(6u)^2+u$. Finally, $W$ is nondecreasing. Its normalized
residual cannot skip a fixed interval on a downward crossing.

## Why two busy sites matter

Let $q$ count the independent rows visible after projection away
from the low sites. Each costs a unit of register length. Write
$L$ for the peak load and $B$ for the sum of excesses
$(\mathrm{load}-3)_+$ off that peak. Let $X$ be the largest of
these excesses. A one-site moment estimate can count the same
pair of rows twice at two busy sites.

For sites $p,i$, let $P$ be the union of the sets of pairs
supplied by the two sites to the triangle count. If the load at
$i$ is $l$, we have

$$294|P|+(7q-3l)^2\le147q^2.$$

Partition the rows according to their three nonzero labels at
$p$, putting inactive rows into one of the classes. Between
classes, count all pairs. Inside a class, a new pair must have
both rows active at $i$ and the labels there must differ. For
$m$ active rows this adds at most $m^2/3$ pairs. Completing
squares gives the inequality above.

For a total budget $3k+d$, the premium $e$ now satisfies $e+q\le d$.
The two-site count and the moments of the remaining sites give

$$882k+(7q-3X)^2\le147q^2+98(B-X)^2+2352e+126q.$$

Combining this with the peak and parity constraints forces
$4B\le t$ when $3d\le32t+D$ and $8(D+1038)\le t$. The
smallest-class cut then bounds the loss in each resource. With
$M=\min(T,A,n-k)$,

$$5t(3t-M)_+\le (4D+1650)^2+264t.$$

The finite test `TotalTest` keeps more terms. For
$10.6t\le d\le10.7t$ and $t\ge65536$ the two-site bounds
give $B<t/6$, peak load greater than $3t-\lfloor t/180\rfloor$
and a smallest class of size greater than $11t/12$. The
ensuing price test rules out a cap of $3t$ at the tight
circuit's budget $G=3k+3t+1+\mathrm{tight}(k)$ for $k\ge56^8$.
Indeed three times the price has room for a rounding error
of $(36/25)\lfloor\sqrt t\rfloor$ before reaching the next
demand. This circuit minimizes depth, controls, spare sites,
their maximum and every nonnegative integer weighted sum at
its total budget.

## What an extra gate budget buys

At a [fourth-root surcharge](critical-readout.md) above
$3k+(32/3)\sqrt k$, the optimal savings have an exact limiting
distribution. For larger surcharges the fourth-root term is
negligible.

Give every competitor the same total gate count $G(k)$. Let
$g(k)>0$ eventually, with $k^{1/4}=o(g)$ and $g=o(\sqrt k)$.
Assume either of the following equivalent estimates.

$$G(k)=W(k)+(1+o(1))g(k)
\quad\text{or}\quad
G(k)=3k+(32/3)\sqrt k+(1+o(1))g(k).$$

For cost $R(b,A,T)$ with $b=n-k$, let $R_*(k)$ be its minimum
over circuits satisfying this gate budget. Suppose $w>0$ and
$w\min(b,A,T)\le R(b,A,T)$ with equality on the diagonal.
For integer costs and weights we prove

$$3w\sqrt k-R_*(k)
  =\left(\frac{3w}{14}+o(1)\right)\frac{g(k)^2}{\sqrt k}.$$

The cost can be one resource, the maximum of all three, or
any nonzero weighted sum with nonnegative integer weights.
For the sum, $w$ is the sum of the weights. The largest common
saving therefore agrees to leading order with the best saving
in each individual resource. Counting spare sites and controls
together gives a coefficient of $3/7$.

To see why this holds, use $e=G-3k-3t$ as the reference premium.
A shorter register can recover at most

$$\left\lfloor
\frac{(4(3e-23t)_++1650)^2+264t}{5t}
\right\rfloor$$

additional gates in its premium for all sufficiently large $k$.
The numerator is $O(g^2+t)$, so the recovered amount is $o(g)$.
Thus the [premium threshold](paired-latin.md#how-much-time-and-hardware-a-gate-budget-buys)
still excludes any saving with a coefficient above $3/14$.
Conversely, each trial below $3/14$ already fits the total
budget, since the construction uses at most $3t$ spare sites.

For $G=\lfloor 3k+(32/3)\sqrt k+c k^\alpha\rfloor$ with
$c>0$ and $1/4<\alpha<1/2$, the saving per unit of weight is
asymptotic to $(3c^2/14)k^{2\alpha-1/2}$. For example, doubling
a $k^{3/8}$ surcharge increases the leading simultaneous saving
from $(3/14)k^{1/4}$ to $(6/7)k^{1/4}$.

For $1/4<\alpha<1/3$ the [rounded formula](whole-readout.md)
$\lceil 3\sqrt k+7/3-(3/14)g^2/\sqrt k\rceil$ gives all the
optima per unit of weight on a set of density one. The rounding
error is asymptotically uniform on $[0,1]$. The [price step](gate-refund.md)
between adjacent caps is asymptotic to $(7/3)\sqrt k/g$.

For $k^{1/3}=o(g)$ and $g=o(\sqrt k)$ the
[next order separates the budgets](cubic-readout.md).
At equal surcharges above the leading prices, a fixed total
saves $\Theta(g^3/k)$ more units of all three resources than
a fixed premium. Even a discount of $g^2/(12\sqrt k)$ on the
total leaves a strictly positive gain of this order.

## What a resource cap costs

Let $G_R(k,c)$ be the fewest total gates needed to make
$R(n-k,A,T)\le c$, with the same $R,w$ as above. Whenever the
two budgets are individually attainable,

$$G_R(k,c)\le G\quad\Longleftrightarrow\quad R_*(k)\le c.$$

Take $s=3t+1-\rho$ and set $D_\rho=63(k-t^2)+(56+42\rho)t$.
For $t\ge65536+4200\rho$, every relaxed circuit with even one
of its three resources at most $s$ satisfies

$$3(3k+s)+23t+\lceil\sqrt{D_\rho}\rceil\le3G+48+10\rho.$$

This uses the register of size $k+s$ as a reference. The proof
also covers competitors with fewer spare sites. Write
$e_R=G_R(k,ws)-(3k+s)$. At $\rho=0$ the lower and upper limits of
$(e_R-(23/3)\sqrt k)/k^{1/4}$ are $\sqrt{56}/3$ and $\sqrt{182}/3$.
At $\rho=m+1$ for fixed $m\ge0$, its set of limit points is

$$\left[\frac{\sqrt{98+42m}}3,\frac{\sqrt{224+42m}}3\right].$$

If $m\to\infty$ with $m/t\to0$, the additional total work above
the **unconstrained optimum** obeys

$$G_R(k,w(3t-m))-W(k)=
  \left(\frac{\sqrt{42}}3+o(1)\right)\sqrt m\,k^{1/4}.$$

Both the $O(m+1)$ change in the reference length and the
$O(k^{1/4})$ oscillation of $W$ disappear on this scale. Squaring
the reciprocal of $\sqrt{42}/3$ recovers the coefficient $3/14$
in the inverse problem.

### A strict price increase for the next layer

Take $\rho\ge1$ and $t\ge65536+5500(\rho+1)$. Write $E'$ and $p'$
for the [reduced premium and panel parameter](paired-latin.md#reducing-the-batch-count-at-fixed-depth).
Let $Z=60p'+255+\lfloor173\rho/100\rfloor$. If

$$\lfloor\sqrt{D_\rho}\rfloor+Z\le\lfloor\sqrt{D_{\rho+1}}\rfloor,$$

then $G=3k+s+E'$ satisfies

$$G_R(k,ws)\le G<G_R(k,w(s-1)).$$

At this budget and at premium $E'$ the exact minimum cost is $ws$.
The proof excludes even a premium of $E'+1$ at the next cap.
This pays for the extra gate recovered by shortening the register.

For a test independent of the position between consecutive squares,
it suffices that $(224+42\rho)Z^2\le441t$. Indeed the increment
in demand is $42t$, and $D_{\rho+1}\le(224+42\rho)t$.
Putting $u=\rho+6$, the following simpler conditions suffice
for both the size and separation tests.

$$t\ge32768u^{5/3},\qquad t\ge u^3.$$

Here the first power comes from the panel and the second from
the linear error. The previous sufficient conditions for the
[premium](paired-latin.md#exact-resource-minima-at-the-smaller-price)
were $65536(\rho+2)^2$ and $49(\rho+2)^3$. At $k=10^{24}$ the
old conditions reach $\rho=2730$, the new powers certify $\rho=9994$,
and the integer test certifies $\rho=13033$. These are sufficient
guarantees for exact optimality at the constructed budget.

## One trillion logical qubits

Each row bounds the minimum total gates subject to any one of
the stated limits on depth, spare sites or controls. All lengths
are allowed. One circuit meets all three limits simultaneously.

The [unequal panels](unequal-latin.md#total-gates-at-variable-length)
reduce the upper bounds. The gap in the final column is the
difference between the new budget and the lower bound. Without a
limit we use the [three-peak converse](readout-position.md).

| Limit | Lower bound | Equal panels | Unequal panels | Gap |
| ---: | ---: | ---: | ---: | ---: |
| No limit | 3,000,010,667,856 | 3,000,010,669,176 | 3,000,010,669,172 | 1,316 |
| 3,000,001 | 3,000,010,669,148 | 3,000,010,669,176 | 3,000,010,669,172 | 24 |
| 2,999,989 | 3,000,010,674,494 | 3,000,010,674,532 | 3,000,010,674,520 | 26 |
| 2,999,876 | 3,000,010,690,434 | — | 3,000,010,690,521 | 87 |
| 2,999,733 | 3,000,010,701,034 | 3,000,010,701,222 | 3,000,010,701,210 | 176 |

At each of the first three capped rows' new gate budgets, each
resource minimum equals the displayed limit, even if the others
are free. The third equality persists through 3,000,010,690,525
gates. At 3,000,010,692,074 gates each minimum is either 2,999,858 or
2,999,859. At 3,000,010,692,149 gates the interval moves down by one.

The general step test also certifies that 3,000,010,676,546 gates
suffice for 2,999,982 units of each resource. Reducing any one
of them to 2,999,981 requires strictly more gates.

The [paired example](paired-latin.md#finite-budgets-including-small-payloads)
uses 3,000,010,701,246 gates, 3,008,988 spare sites and controls
and 2,999,989 layers. A board of width 999,884 with 40 extra
batches per side uses 3,000,010,701,222 gates and 2,999,733 of
each resource. This saves **256 layers, 9,255 spare sites,
9,255 controls and 24 gates**. At the paired gate count each
minimum is between **2,999,730 and 2,999,733**. The savings
in depth are between 256 and 259 layers.

A board of width 999,890 with 31 extra batches per side and
unequal outer classes saves another 12 gates at the same depth,
for a total saving of **36 gates**. At any gate budget from
3,000,010,701,210 through 3,000,010,701,218 each resource minimum
is between **2,999,731 and 2,999,733**.

The two-site bound first gives a lower bound on the peak load
and on the smallest class there. These imply that each pair of
rows at the full peak has a common neighbor, so at most one
can be absent from the visible basis. For cap $U=3t+1-\rho$
and actual peak load $l$, the premium at $3k+U+e$ gates is
at most $e+(U-l)$. The shift calculation uses this linear
allowance in both the largest-class cut and the final edge
count. At fixed premium the allowance is zero. Both versions
use the same quadratic comparisons.

## Lean entry points

| Result | Theorems |
| --- | --- |
| Minimum and equivalence | `StabCode.Work.totalWork_spec`, `PauliReadout.totalWork_iff`, `totalWork_relaxed_iff` |
| Two-site obstruction | `Symp.Checks.Corners.TwoSites.union_bound`, `StabCode.Work.PairProfile.concentrated` |
| Finite bounds | `PauliReadout.Relaxed.total_test`, `total_loss`, `total_peak`, `tight_total` |
| Optimal resources | `PauliReadout.ResourceCost.tight_total`, `total_interval` |
| Finite edge test | `StabCode.Work.PeakShift.edges`, `PauliReadout.Relaxed.total_peak_of_failed_test` |
| Variable-length peak price | `PauliReadout.Relaxed.total_peak_square`, `total_peak_price` |
| Resource caps | `PauliReadout.gatesAtCost_iff`, `ResourceCost.cap_oscillation`, `cap_spectrum`, `gatesAtCost_growing` |
| Strict increase | `PauliReadout.GateStep.reduced`, `uniform`, `optimal`, `gates` |
| Scaling | `StabCode.Work.totalWork_bounds`, `totalWork_limit`, `totalWork_theta` |
| Limit points | `totalWork_single`, `totalWork_oscillation`, `totalWork_spectrum` |
| Fixed total gate count | `PauliReadout.total_trial_fits`, `total_trial_excluded`, `resourceAtGates_inverse` |
| Extra gates above the minimum | `PauliReadout.extra_gates`, `resourceAtGates_surplus` |
| Power law | `PauliReadout.resourceAtGates_power`, `simultaneous_gates_power`, `wires_gates_power` |
| Bounds with unequal panels | `PauliReadout.ResourceCost.panel_bounds`, `panel_rate`, `cap_spread` |
| Examples | [TripartiteLatin.lean](../../tests/TripartiteLatin.lean) and [UnequalLatin.lean](../../tests/UnequalLatin.lean), sections **Total** |

These are results in the direct stabilizer readout model. They do
not include routing, decoding, or noisy operations. The exact
general finite optimum and the exact upper envelope remain open.
