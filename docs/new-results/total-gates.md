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

For $k\ge60^8$ let $e(k)$ be the optimum premium. Let $E(k)$
be the [economical construction price](paired-latin.md#simultaneous-budgets-for-large-payloads).
We prove

$$3k+3t+1+e(k)\le W(k)\le3k+3t+4+E(k).$$

The lower bound uses the fact that every optimizing length has at
least $3t+1$ spare sites. The upper bound charges for all spare
sites used by the economical construction. The single-panel
subsequence costs at most 179 gates above the absolute optimum
under the same size condition. It attains the lower envelope.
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

The finite test `TotalTest` keeps more terms. For the tight
circuit, with $G=3k+3t+1+\mathrm{tight}(k)$ and $k\ge60^8$,
it gives $n-k>3t-86$. A second application of the peak price
rules out even one saved site. The same circuit minimizes depth,
controls, spare sites, their maximum and every nonnegative integer
weighted sum at this total budget.

## What an extra gate budget buys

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

## One trillion logical qubits

Each row bounds the minimum total gates subject to any one of
the stated limits on depth, spare sites or controls. All lengths
are allowed. One circuit meets all three limits simultaneously.

| Limit on one resource | Lower bound | Constructed gates | Gap |
| ---: | ---: | ---: | ---: |
| No limit | 3,000,010,667,744 | 3,000,010,669,176 | 1,432 |
| 3,000,001 | 3,000,010,669,148 | 3,000,010,669,176 | 28 |
| 2,999,989 | 3,000,010,674,494 | 3,000,010,674,532 | 38 |
| 2,999,733 | 3,000,010,701,034 | 3,000,010,701,222 | 188 |

At the first two capped rows' constructed gate counts, each resource
minimum equals the displayed limit, even if the others are free.
At 3,000,010,692,074 gates each minimum is either 2,999,858 or
2,999,859. At 3,000,010,692,149 gates the interval moves down by one.

The [paired example](paired-latin.md#finite-budgets-including-small-payloads)
uses 3,000,010,701,246 gates, 3,008,988 spare sites and controls
and 2,999,989 layers. A board of width 999,884 with 40 extra
batches per side uses 3,000,010,701,222 gates and 2,999,733 of
each resource. This saves **256 layers, 9,255 spare sites,
9,255 controls and 24 gates**. At the paired gate count each
minimum is between **2,999,730 and 2,999,733**. The savings
in depth are between 256 and 259 layers.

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
| Scaling | `StabCode.Work.totalWork_bounds`, `totalWork_limit`, `totalWork_theta` |
| Limit points | `totalWork_single`, `totalWork_oscillation`, `totalWork_spectrum` |
| Fixed total gate count | `PauliReadout.total_trial_fits`, `total_trial_excluded`, `resourceAtGates_inverse` |
| Extra gates above the minimum | `PauliReadout.extra_gates`, `resourceAtGates_surplus` |
| Power law | `PauliReadout.resourceAtGates_power`, `simultaneous_gates_power`, `wires_gates_power` |
| Examples | [TripartiteLatin.lean](../../tests/TripartiteLatin.lean), section **Total** |

These are results in the direct stabilizer readout model. They do
not include routing, decoding, or noisy operations. The exact
general finite optimum and the exact upper envelope remain open.
