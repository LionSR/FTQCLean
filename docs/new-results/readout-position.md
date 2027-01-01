# How often does optimal readout cost more?

For distance-three [direct syndrome readout](readout-circuit.md), let
$e(k)$ minimize the [gate premium](paired-latin.md) $G-(n+2k)$,
and let $W(k)$ minimize the [total number of gates](total-gates.md) $G$.
Both minima range over all register lengths, control counts and depths.
They can use different circuits. We count two-qubit gates in the
ideal all-to-all model. Routing, decoding and noise costs are outside
this model.

Subtract the known leading terms and measure the remainder in units of
$k^{1/4}$. For $k>0$ put

$$P(k)=\frac{e(k)-(23/3)\sqrt{k}}{k^{1/4}},\qquad
C(k)=\frac{W(k)-3k-(32/3)\sqrt{k}}{k^{1/4}}.$$

Both have limit inferior $\sqrt{14}/3\simeq1.247$. How far above
that price should a gate budget allow? **For a set of payloads of
lower density at least one half, both corrections exceed
$\sqrt{77}/6\simeq1.462$.** More generally, for $56\le x\le98$,

$$\liminf_{N\to\infty}
\frac{\#\{0< k<N:\min(P(k),C(k))>\sqrt{x}/6\}}{N}
\ \ge\ \frac{98-x}{42}.$$

At $x=56$ the fraction tends to one. At $x=87.5$ the guarantee
is one quarter. These bounds give frequencies for the two costs
**together**, even though they are minimized separately. The exact
limiting fractions for the optima at intermediate levels and the
exact limit superior of each correction remain open.

## Finite prices

There is a simple integer test. For $k\ge 2^{32}$ set
$t=\lfloor\sqrt{k}\rfloor$, $v=k-t^2$ and $u=3v\bmod 2t$. Compute

$$Q=56t+28\min(3u,2t-u),\qquad
R=\left\lceil\frac{\sqrt{Q}}2\right\rceil.$$

Lean uses $R=1+\lfloor\sqrt{\lfloor(Q-1)/4\rfloor}\rfloor$.
The two lower bounds are

$$\boxed{3e(k)\ge23t+R-180,\qquad 3W(k)\ge9k+32t+R-174.}$$

In particular $R\ge\lceil\sqrt{14t}\rceil$. The earlier uniform
bounds deducted 514 and 511 respectively, the latter for $k\ge56^8$.
The three maxima $Q=98t$ occur at offsets $t/6,5t/6,3t/2$
when integral. The minima $56t$ occur at $0,2t/3,4t/3,2t$
when integral. Even at the final offset the remainder wraps to zero.

| Payload $k$ | $R$ | Necessary premium | Necessary total gates |
| ---: | ---: | ---: | ---: |
| 4,294,967,296 | 958 | 502,702 | 12,885,601,200 |
| 998,228,118,565 | 3,741 | 7,661,054 | 2,994,695,014,090 |
| 1,000,000,000,000 | 3,742 | 7,667,854 | 3,000,010,667,856 |
| 1,000,001,500,000 | 4,950 | 7,668,257 | 3,000,015,168,259 |

The second row is the [single-panel family](paired-latin.md#attaining-the-fourth-root-lower-envelope)
at parameter 89. At every parameter $m\ge23$ this family has
$R=42m+3$. Substitution certifies a premium within **64 gates**
of the optimum and a total within **66 gates**. The earlier bounds
were 176 and 179 gates. At $m=89$ a circuit uses at most
2,994,695,014,156 gates with 2,997,343 spare sites and at most
as many controls and layers.

For $10^{12}$ logical qubits the [unequal panel](unequal-latin.md)
uses at most 3,000,010,669,172 gates. The interval containing the
unrestricted minimum has shrunk from 1,428 gates to 1,316.
The circuit is unchanged. The improvement comes from excluding
cheaper competitors.

## Why there are three peaks

Write $\sigma=3e(k)+180-23t$. If $\sigma^2>25t$, the desired
inequality $Q\le4\sigma^2$ follows from $Q\le98t$.
Otherwise consider the busiest site of a reduced optimal check
family. Let $\ell$ count the rows there. For $j=0,1,2$ the proof
splits at successive values of $\ell$.

| Peak load | Lower bound on $4\sigma^2$ | Reason |
| --- | --- | --- |
| $\ell\le3t+2+j$ | $56t+252v-168jt$ | Count edges available at the peak and away from it. |
| $\ell\ge3t+3+j$ | $112t+56jt-84v$ | Keep the endpoints of two-row sites in the cut. |

For the second row a largest-class estimate rules out a Pauli
class of size $t+3$ or more. At load $3t+3$ a class of size $t+2$
already gives the first falling line. At higher loads the two
classes $A,B$ of odd-degree rows have equal size. If the third
class is larger, its endpoints can be charged to the rows outside
the odd set. If it is smaller, let $D$ be the set of rows appearing
at two-row sites. Cut off $A$ together with all rows outside
$B\cup D$. The contributions of the two rectangles joining $A,B$
to the third class cancel. Each selected star crosses this cut
twice, which pays for the endpoints that would otherwise weaken
the estimate.

Take $j$ so $0\le3v-2jt\le2t$. The smaller of the two entries
in the table is precisely $Q$, including at a shared endpoint.
For the total gate count, any length with $n-k\ge3t+2$ pays
for that many sites in addition to the premium and $3k$.
For shorter lengths the existing peak bound at $3t+1$ suffices.

## From counts to density

For $0<d\le42t$, the offsets with $Q\ge56t+d$ form the disjoint
union of three integer intervals. For $j=0,1,2$ their endpoints are

$$\left\lceil\frac{d+168jt}{252}\right\rceil
\ \le v\le\
\left\lfloor\frac{56t+56jt-d}{84}\right\rfloor.$$

The count differs from $(42t-d)/21$ by at most three. At $d=21t$
and $t>0$ the exact count is $t+3$ if $12\mid t$, $t+1$ if
$4\mid t$ but $12\nmid t$, and $t$ otherwise. For instance
1,000,001 of the 2,000,001 payloads from $10^{12}$ up to the
next square satisfy $Q\ge77t$.

Summing over square intervals and allowing a partial last interval
gives, for every $N\ge1$ and $56\le x\le98$,

$$\left|
\frac{\#\{0\le k<N: Q(k)\ge x\lfloor\sqrt{k}\rfloor\}}{N}
-\frac{98-x}{42}\right|\le\frac{13}{\sqrt N}.$$

This is the distribution of the **certificate**. To pass to strict
thresholds for the actual costs, first test at $y>x$. On certified
payloads $k\ge2^{32}$ the two corrections are at least
$\sqrt y/6-68/k^{1/4}$ and $\sqrt y/6-69/k^{1/4}$ respectively.
Only finitely many such payloads can miss the strict threshold at
$x$. Let $y$ decrease to $x$.

## Lean entry points

The names below are in `StabCode.Work` unless otherwise stated.

| Result | Main declarations |
| --- | --- |
| Endpoint cuts | [`Symp.Checks.Corners.SitePartition.high_cuts`](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/EndpointCut.lean), [`PositionWindow.height`](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/PeakHeight.lean) |
| Three positions | [`premium_position_shift`](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Position.lean), [`positionDemand`, `positionRoot`, `premium_thirds_lower`](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Thirds.lean) |
| Total cost and single panels | [`totalWork_thirds`, `Symp.Checks.TripartiteLatin.Sharp.premium_gap`, `Sharp.total_gap`](../../FTQCLean/Stabilizer/CheckCost/TotalGates/Thirds.lean) |
| Counting | [`Thirds.offset_card`, `highOffsets_bounds`, `highOffsets_half`](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Frequency.lean) |
| Certificate density | [`Thirds.fraction_bound`, `Thirds.density`](../../FTQCLean/Stabilizer/CheckCost/FourthRoot/Distribution.lean) |
| Joint price thresholds | [`thirds_cost`, `gateFraction_liminf`, `gateFraction_half`, `gateFraction_one`](../../FTQCLean/Stabilizer/CheckCost/TotalGates/Distribution.lean) |
| Examples | [Positions and counts](../../tests/ReadoutPosition.lean), [single panels](../../tests/TripartiteLatin.lean), [unequal panels](../../tests/UnequalLatin.lean) |
