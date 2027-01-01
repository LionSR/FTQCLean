# How many gates can we remove without giving up a layer?

Consider [ideal direct syndrome readout](readout-circuit.md) at distance
three with all-to-all gates. The [whole-unit formula](whole-readout.md)
predicts the number of layers, controls and spare sites at a given
gate allowance. Here we invert that formula and measure the price
of the **next** unit, including the effect of integer rounding.

For a payload $k$, compare two ways of setting the budget $B$.

| Convention | Budget $B$ | Total gates allowed at length $n$ |
| --- | --- | --- |
| Premium | $\lfloor(23/3)\sqrt k+g\rfloor$ | $n+2k+B$ |
| Total | $\lfloor3k+(32/3)\sqrt k+g\rfloor$ | $B$ |

Choose a cost $R$ of the three resources with positive integer
weight $w$. The cost must be at least $w$ times the smallest input
and equal $ws$ on $(s,s,s)$. Examples are a deadline, the maximum
of the three counts, and any nonzero sum with nonnegative integer
weights. Each optimization may use a different register length.

Let $m$ be the minimum cost at budget $B$, and $P(c)$ the minimum
budget allowing cost at most $c$. At a fixed total this is
[`gatesAtCost`](../../FTQCLean/FT/Readout/TotalGates/Cap.lean).
Define two integer gate counts

$$D=B-P(m),\qquad U=P(m-w)-B.$$

* $D$ is the **largest cut** that leaves the optimum unchanged.
* $U$ is the **least increase** that improves the cost by at least $w$.

The proofs check feasibility at both caps for all sufficiently
large payloads. At $w=1$, $D+U$ counts exactly the consecutive
budgets giving the current optimum. At larger weights the interval
covers costs in $(m-w,m]$, so it can include intermediate costs.
The cut allows reoptimizing the circuit.

## Scaling and savings

Let $g=c k^\alpha$ with $c>0$ and $1/4<\alpha<1/3$, and put
$\beta=1/2-\alpha$. The following statements hold for each budget.

$$\boxed{D+U\sim\frac{7}{3c}k^\beta.}$$

This is a limit along all payloads, including exceptions to the
rounded formula. For every real $x$ the limiting fractions of
$0\le k<N$ satisfying the two tests are

| Test | Limit, with $L(t)=\min(1,\max(0,t))$ |
| --- | ---: |
| $D\ge xk^\beta$ | $L(1-3cx/7)$ |
| $U\le xk^\beta$ | $L(3cx/7)$ |

For instance, a cut of half the leading price step preserves the
optimum on a set of density $1/2$. Adding that many gates is enough
to buy the next unit on a set of density $1/2$. The two counts are
linked by their sum.

For one circuit at each payload below $N$, the **total** gate
savings and the total prices of the next unit satisfy

$$\lim_{N\to\infty}\frac{\sum_{k<N}D(k)}{N^{3/2-\alpha}}
=\lim_{N\to\infty}\frac{\sum_{k<N}U(k)}{N^{3/2-\alpha}}
=\frac{7}{6c(3/2-\alpha)}.$$

At $g=k^{3/10}$, the step grows as $(7/3)k^{1/5}$ and the total
savings as $(35/36)N^{6/5}$. The factor $1/(3/2-\alpha)$ accounts
for the different step sizes at different payloads. These are
averages over payloads, with no random circuit assumption.

## Finite tests

These bounds on the true optimal prices are certified by integer
arithmetic, separately from the limits. The column $s$ means that
the optimum is $ws$ for every admissible cost.

| $k$ | $g$ | Budget | $s$ | Maximum cut $D$ | Next unit $U$ |
| ---: | ---: | --- | ---: | ---: | ---: |
| $10^{12}$ | 4,800 | Total | 2,999,998 | 213 to 329 | 159 to 274 |
| $10^{20}$ | $10^6$ | Premium | 29,999,999,981 | 2,114 to 2,300 | 20,815 to 21,002 |
| $10^{20}$ | $10^6$ | Total | 29,999,999,981 | 2,133 to 2,319 | 20,795 to 20,982 |

For the last row, removing 2,133 gates is safe. Removing 2,320
is impossible while keeping the optimum. At least 20,795 extra
gates are necessary to improve by one unit, and 20,982 suffice.
At both caps the lower bounds cover relaxed competitors at every
length. The upper bounds use a single panel circuit meeting all
three caps, including the cost of signs and fanout.

## Why the coefficient is $7/3$

Write $C=3\sqrt k+7/3-(3/14)g^2/\sqrt k$ and
$\lambda=3g/(7\sqrt k)$. Suppose $g/k^{1/4}\to\infty$,
$g/\sqrt k\to0$ and $g^3/k\to z$ finite. Let $a=a(k)$ be
any cost cap for which $s=\lfloor a/w\rfloor$ stays within
a bounded distance of $C$. The lower and upper limits of

$$\lambda(B-P(a))-(s-C)$$

are bounded by $l$ and $u$ from the [whole-unit comparison](whole-readout.md#the-cube-root-transition).
To see this, change the surcharge to $g-(s-C+x)/\lambda$.
The new continuous prediction is $s+x+o(1)$. When $x<l$
the cap fits, and when $x>u$ it is excluded. The price argument
works for arbitrary bounded changes to $s-C$ at each payload.
It keeps both floor operations on the budgets.

Applying this comparison to $a=m$ and $a=m-w$ cancels the
position within the rounding interval. Since $u-l=18z/343$
for either budget, the lower and upper limits of $\lambda(D+U)$
lie in $[1-18z/343,1+18z/343]$. At the cube root with $c=1$
the relative deviation is therefore at most about 5.25% in the
limit. Below the cube root $z=0$ and we get the exact coefficient.

For frequency and mean statements also assume
$A(k)-A(\lfloor\sqrt k\rfloor^2)\to0$ for $A=g^2/\sqrt k$.
The power laws above satisfy this condition. Put $\delta=18z/343$.
The lower and upper limits of the fraction with $\lambda D\ge x$
lie between $L(1-x-\delta)$ and $L(1-x+\delta)$.
For $\lambda U\le x$ the bounds are $L(x-\delta)$ and $L(x+\delta)$.
The averages of $\lambda D$ and $\lambda U$ have lower and upper
limits in $[1/2-\delta,1/2+\delta]$. At $z=0$ summation by parts
converts the mean to the stated cumulative formula for power laws.

The bounds leave the exact transition coefficients and some finite
prices open. These gate budgets model ideal extraction. They exclude
routing, noise and decoding.

## Lean entry points

The two conventions are `PauliReadout.Whole.Charge.premium` and
`PauliReadout.Whole.Charge.total`.

| Result | Proofs |
| --- | --- |
| Cap perturbations and inverse prices | [`Near.target` and `Near.rounded_shift`](../../FTQCLean/Stabilizer/CheckCost/TotalGates/LocalPrice.lean), [`price_iff`](../../FTQCLean/FT/Readout/TotalGates/Charge.lean), [`price_bounds` and `price_limit`](../../FTQCLean/FT/Readout/TotalGates/LocalInverse.lean) |
| Price steps | [`prices_iff`, `width_bounds` and `width_limit`](../../FTQCLean/FT/Readout/TotalGates/GateWidth.lean), [`valid`, `Valid.unchanged`, `Valid.upgrade_iff` and `split_limit`](../../FTQCLean/FT/Readout/TotalGates/Refund.lean) |
| Frequencies and averages | [`refund_frequency`, `upgrade_frequency` and `uniform`](../../FTQCLean/FT/Readout/TotalGates/RefundLaw.lean), [`mean_limits`](../../FTQCLean/FT/Readout/TotalGates/RefundMean.lean) |
| Power laws and sums | [`PowerMean.stolz` and `PowerMean.weighted`](../../FTQCLean/ForMathlib/Analysis/PowerMean.lean), [`power_step`, `power_frequency` and `power_sum`](../../FTQCLean/FT/Readout/TotalGates/RefundPower.lean) |
| Integer certificates | [`PriceRange.of_panel` and `PriceRange.bounds`](../../FTQCLean/FT/Readout/TotalGates/RefundFinite.lean), [tests](../../tests/GateRefund.lean) |
