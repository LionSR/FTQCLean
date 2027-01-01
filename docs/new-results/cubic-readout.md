# How many resources does charging for the register save?

Consider the ideal all-to-all model of [direct syndrome readout](readout-circuit.md)
at distance three. There are $k$ logical qubits and $n$ data sites.
With the same surcharge $g=g(k)$ above each leading price, compare

| Budget | Limit on two-qubit gates |
| --- | --- |
| [Fixed premium](paired-latin.md) | $n+2k+\lfloor(23/3)\sqrt k+g\rfloor$ |
| [Fixed total](total-gates.md) | $\lfloor3k+(32/3)\sqrt k+g\rfloor$ |

The first allowance falls by one gate for each data site removed.
The second stays fixed, so a shorter circuit can use those gates
elsewhere. The allowances agree up to rounding at $n=k+3\sqrt k$.

Assume $g^3/k\to\infty$ and $g/\sqrt k\to0$. **Charging for the
actual register saves an additional $\Theta(g^3/k)$ layers,
controls and spare sites simultaneously.** The circuit meeting
the total budget beats even a premium competitor optimizing
only one of the three resources. The comparison allows every
register length.

For $g=c k^\alpha$ with $c>0$ and $1/3<\alpha<1/2$, the extra
saving grows as $k^{3\alpha-1}$. At $\alpha=3/8$ the two
budgets agree on the leading $(3c^2/14)k^{1/4}$ saving.
Their difference grows as $k^{1/8}$.

For smaller surcharges, [whole-unit bounds](whole-readout.md)
give a common exact optimum on a set of density one for
$1/4<\alpha<1/3$ and bound the frequency of a simultaneous
one-unit advantage at $\alpha=1/3$.

## What the constants mean

Write $A=g^2/\sqrt k$ and $H=g^3/k$. A cost $R$ of spare sites,
controls and layers has unit weight $w>0$ if it charges at least
$w$ times their minimum and exactly $ws$ when all three equal $s$.
This includes one resource, their maximum and any nonzero sum
with nonnegative integer weights. Divide each optimized cost
by its own weight. Denote the results by $P$ at fixed premium
and $T$ at fixed total. They can use different cost functions.

The table bounds the lower and upper limits of each expression.
Equivalently, any open enlargement of the indicated interval
contains the expression for all sufficiently large $k$.

| Quantity | Lower bound | Upper bound |
| --- | ---: | ---: |
| $(3\sqrt k-P-(3/14)A)/H$ | $153/686$ | $27/98$ |
| $(3\sqrt k-T-(3/14)A)/H$ | $108/343$ | $18/49$ |
| $(P-T)/H$ | $27/686$ | $99/686$ |

The last line follows because the first two intervals are disjoint.
The bounds do not identify an exact limiting coefficient.

Now change the total surcharge to $g+cA+o(A)$. Both bounds
on the last line move by $3c/7$. **The total budget can give up
$A/12$ gates** and the remaining interval is still positive,
$[5/1372,149/1372]$. In fact any discount $xA$ with
$0<x<9/98$ leaves room for a simultaneous gain.
With the $A/12$ discount, choose any $0<d<5/1372$. For all
sufficiently large payloads one direct circuit uses at most
$s$ of each resource, while every relaxed competitor at the
original premium needs at least $s+\lfloor dH\rfloor$ of each.
The proof checks feasibility of the premium as well.

## Certified integers

Use $g=k^{3/8}$, $t=\sqrt{k}$ and $e=\lfloor(23/3)t+g\rfloor$
at the following squares. The total budget is $3k+3t+e$ less
the discount shown. Each row gives an upper bound on **all**
three resources for one direct circuit and a lower bound on
**each** for any relaxed premium competitor. All numbers are
integer certificates, independent of the asymptotic estimates.

| $k$ | Discount | Direct upper | Premium lower | Extra units guaranteed |
| ---: | ---: | ---: | ---: | ---: |
| $10^{16}$ | 0 | 299,997,829 | 299,997,832 | 3 |
| $10^{24}$ | 0 | 2,999,999,785,402 | 2,999,999,785,441 | 39 |
| $10^{32}$ | 0 | 29,999,999,978,568,282 | 29,999,999,978,568,676 | 394 |
| $10^{48}$ | 0 | 2,999,999,999,999,785,713,970,848 | 2,999,999,999,999,785,714,010,206 | 39,358 |
| $10^{24}$ | 83,334 | 2,999,999,785,438 | 2,999,999,785,441 | 3 |
| $10^{48}$ | 83,333,333,334 | 2,999,999,999,999,785,714,006,562 | 2,999,999,999,999,785,714,010,206 | 3,644 |

For example at $10^{24}$, the undiminished total allowance
is $3k+10{,}667{,}666{,}666{,}666$. A panel saving 214,599
from $3t+1$ fits. At premium 7,667,666,666,666 even saving
214,561 from $3t+1$ on one resource is impossible.
The relaxed comparison allows arbitrary interleaving and charges
only for data interactions. The direct witness accounts for
fanout and signs. These are bounds on circuits in the model.
They exclude noise, routing and decoding.

## Measuring from the actual minima

Let $e_*(k)$ and $W(k)$ be the absolute minima of premium and total
cost respectively. For large $k$ the integer margin

$$\Delta=W(k)-(3k+3\lfloor\sqrt k\rfloor+1+e_*(k))$$

is nonnegative and at most $5k^{1/4}$. Give each optimizer
exactly $d=d(k)$ additional gates above its own minimum, with
$d^3/k\to\infty$ and $d/\sqrt k\to0$. Denote the normalized
resource costs by $P_d,T_d$. Then

$$\boxed{P_d-T_d=\frac{3d\Delta}{7\sqrt k}+\Theta(d^3/k).}$$

After subtracting the displayed term and dividing by $d^3/k$,
the same bounds $27/686$ and $99/686$ apply. In particular the
gap tends to infinity and is itself $\Theta(d^3/k)$ whenever
$d^2/\sqrt k\ge k^{1/4}$ eventually. The proof allows different
lengths at the two optima. Below that scale the unknown margin
can matter.

## Why the next order separates

Set $t=\lfloor\sqrt k\rfloor$ and test saving
$\rho=\lfloor(3/14)A+bH\rfloor$ from $3t+1$.
The common demand is $D=63(k-t^2)+(56+42\rho)t$.
The trial was chosen so that $42(3/14)A\sqrt k=9g^2$.
After this cancellation the two limits needed are

$$\frac{D-9g^2}{Ag}\to42b,\qquad
\frac{(3g+a\rho+o(A))^2+7\rho^2-9g^2}{Ag}\to\frac{9a}{7}.$$

The position between squares contributes $O(1/H)$ in these units.
The quadratic term $\rho^2$ contributes $O(g/\sqrt k)$.
The same second limit holds with any fixed coefficient on $\rho^2$.
In three times the premium, the [reduced unequal panel](unequal-latin.md)
recovers $(51/7)\rho$ up to $o(A)$. The lower bound allows at most
$9\rho+o(A)$. Thus $a$ is $51/7$ on the construction side and
$9$ on the exclusion side. At a fixed total, shortening the register
adds $3$ to both values of $a$. This moves each threshold for $b$
by $9/98$, more than the width $18/343$ of either interval.

For the two exact minima, expand the squares of the two surcharges.
Their fourth-root residuals squared and divided by $\sqrt k$ are
bounded. The cross term gives $3d\Delta/(7\sqrt k)$ up to a
bounded error. Dividing that error by $d^3/k$ makes it vanish.

## Lean entry points

The resource comparison theorems are in `PauliReadout.Cubic`.

| Result | Proofs |
| --- | --- |
| Two scales | [`CubicSurplus` and `trial_second`](../../FTQCLean/Stabilizer/CheckCost/TotalGates/Cubic.lean), [`demand_limit` and `price_limit`](../../FTQCLean/Stabilizer/CheckCost/TotalGates/CubicDemand.lean), [`overhead_small`](../../FTQCLean/Stabilizer/CheckCost/TotalGates/CubicPrice.lean) |
| Feasible and excluded savings | [`premium_fits`, `total_fits`, `premium_excluded` and `total_excluded`](../../FTQCLean/FT/Readout/TotalGates/Cubic.lean) |
| Optimized costs | [`premium_bounds`, `total_bounds`, `difference` and `difference_theta`](../../FTQCLean/FT/Readout/TotalGates/CubicBounds.lean), [`power_theta`](../../FTQCLean/FT/Readout/TotalGates/CubicPower.lean) |
| Changing the allowances | [`first_shift`](../../FTQCLean/Stabilizer/CheckCost/TotalGates/CubicTransfer.lean), [`adjusted`, `shifted` and `discount`](../../FTQCLean/FT/Readout/TotalGates/CubicTransfer.lean) |
| One direct circuit | [`Advantage.of_prices`, `advantage` and `discounted_advantage`](../../FTQCLean/FT/Readout/TotalGates/CubicWitness.lean), [integer tests](../../tests/CubicReadout.lean) |
| Exact minima | [`lengthMargin` and `min_shift`](../../FTQCLean/Stabilizer/CheckCost/TotalGates/CubicMinimum.lean), [`extra_bounds`, `extra_unbounded`, `extra_theta` and `extra_cubic`](../../FTQCLean/FT/Readout/TotalGates/CubicMinimum.lean) |
