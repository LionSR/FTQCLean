# How much work does a larger check budget save?

Use $n$ data qubits, allow redundancy $r$, require at least $n-r$
logical qubits and distance at least three. Use the ideal all-to-all
[direct readout model](direct-scaling.md). The two-qubit gates here
include fanout CNOTs. These new results optimize over codes as well
as generating families and circuits.

**Doubling a logarithmic redundancy budget saves more than 55% of
the leading gate cost and more than 23% of the leading depth at
full width.** Compared with $r=2\lceil\log_4(4n)\rceil+6$,
take $r=2\lceil\log_2 n\rceil$. Write $L=\log_2 n$ and allow $n$
controls. Then $G/(nL)$ goes from a limiting $3/4$ to a constant
$c$ with $0.3300<c<0.3303$. Depth divided by $L$ goes from $7/4$
to $1+c$. See `StabCode.LayerScale.double_log` in
[DoubleLog.lean](../../FTQCLean/FT/Readout/Bounds/DoubleLog.lean). The
coefficient bounds use exact integer comparisons.

## Four sharp prices

Let $A\ge r$ be the budget of controls, $B=\min(A,n)$ and
$H=\lceil\log_2\lfloor n/r\rfloor\rceil$. The optima are taken
separately. The first three apply to every such $A$.

| Minimized quantity | Asymptotic equivalent |
|---|---:|
| Total two-qubit gates $G$ | $3nX/2$ |
| Maximum number of rows touching any one data site | $3X/2$ |
| Maximum weight of any measured row | $3nX/(2r)$ |
| Depth $T$ less $H$, if $B/r\to\infty$ | $3nX/(2B)$ |

There are two regimes for the syndrome weight $X$. All positive
constants below are independent of $n$.

* If $r\sim a\log_2 n$ for $a>1$, then $X=pr$ where $0<p<1/2$
  is the unique solution of $H_2(p)=1/a$. Here $H_2$ is binary
  entropy in bits. At full width the depth coefficient is
  $1+3ap/2$ on $\log_2 n$.
* If $r/\ln n\to\infty$ and $\ln r/\ln n\to0$, then
  $X=\ln n/\ln(r/\ln n)$. For instance, choosing
  $r\sim(\ln n)^a$ for $a>1$ brings the work per site down to
  $\frac{3}{2(a-1)}\ln n/\ln\ln n$ to leading order.

The shared theorem is `StabCode.LayerScale.static_limits` and
`time_limit` in [LayerOptima.lean](../../FTQCLean/FT/Readout/Bounds/LayerOptima.lean).
The two choices of $X$ come from `logarithmic` and `fraction` in
[EntropyProfile.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/EntropyProfile.lean)
and `superlogarithmic` in
[SuperlogLayers.lean](../../FTQCLean/Stabilizer/CheckCost/PairLayer/SuperlogLayers.lean).
[LogBudget.lean](../../FTQCLean/FT/Readout/Bounds/LogBudget.lean) handles
full width with arbitrary rounding whose relative cost vanishes.

## A finite comparison

At $n=1,048,576$ the following are bounds on the absolute optima
with any $A\ge r$ and no deadline. A range records uncertainty in
the minimum. The larger redundancy buys lower work with the same
number of data sites.

| Redundancy budget | Minimum payload | Optimal peak site load | Optimal two-qubit gates |
|---:|---:|---:|---:|
| 64 | 1,048,512 | 8–9 | 7,501,336–9,437,184 |
| 185 | 1,048,391 | **6** | 5,753,939–6,291,456 |

[EntropyPricing.lean](../../tests/EntropyPricing.lean) checks both
rows using `PauliReadout.finite_pricing`. The peak load of six is
exact, with no assumption of purity on competitors.

## Why the two sides match

1. Restrict to $k$ free data sites, where $k$ is the actual number of
   logical qubits. The $3k+1$ syndromes are distinct, including zero.
   Let $K=3k+1$, let $W$ be the total incidence count, write $h$ for
   binary entropy in nats and put $b=\ln((1-p)/p)$. A basis of
   size $s$ obeys
   $$\ln K\le s h(p)+(2W/K-sp)b.$$
   The intercept $h(p)-pb$ is positive. This lets the proof price a
   budget $r\ge s$ even for a degenerate code and redundant list.
   See [LayerEntropy.lean](../../FTQCLean/Stabilizer/CheckCost/PairLayer/LayerEntropy.lean)
   and [BitEntropy.lean](../../FTQCLean/Binary/Boltzmann/BitEntropy.lean).
2. To attain the price, pack copies of a small commuting set of
   checks. A copy on five sites realizes every four-subset of six
   rows. A second copy type on six sites can be extended in triples
   of rows. At weight $2u$ each site touches exactly $3u$ rows in
   these copies. For $n\ge6$, $u\ge2$, $r\ge3u$, it suffices that
   $\binom r{2u}\ge54n$ (or $45n$ for $u=2$) for a peak at most
   $3u$. An extra factor $r$ allows deterministic balancing of
   check loads. The packing argument avoids previous syndromes
   and those of a bounded remainder, and controls the sum of
   squared row loads by cyclic averaging. See
   [PermPacking.lean](../../FTQCLean/ForMathlib/Combinatorics/PermPacking.lean)
   and [Stabilizer/CheckCost/Packets/Family.lean](../../FTQCLean/Stabilizer/CheckCost/Packets/Family.lean).
3. The two sides of the entropy crossing differ by $O(\ln r)$
   nats in these regimes. Rounding the syndrome weight upwards
   to an even integer costs at most two bits. The bounded remainder
   makes the results hold at every sufficiently large length.
4. [Diagonal.lean](../../FTQCLean/FT/Readout/Bounds/Diagonal.lean) realizes
   any basis at exactly its incidence count using one control per
   check. For depth, the converse permits overlapping copying and
   data gates. The upper bound `layer_plan` in
   [LayerTime.lean](../../FTQCLean/FT/Readout/Bounds/LayerTime.lean)
   achieves both the gate and time prices to first order in one
   circuit, including the cost of whole control groups.

## What near-optimality forces

For logarithmic redundancy with fixed multiplier above one, let
$G\sim3npr/2$ and extract any basis with check weights $w_j$ and
total weight $W\le G$. The following sum divided by $r$ tends to zero.
Each summand is nonnegative.

$$
(r-s)+\frac{2(G-W)}{K}+\sum_{j=1}^s(2w_j/K-p)^2.
$$

Thus nearly all the rank is needed, repeated work is negligible
and normalized basis weights concentrate in mean square. The last
statement allows a small number of outliers. It follows from a
quadratic entropy remainder in
[BinaryPinsker.lean](../../FTQCLean/ForMathlib/Analysis/BinaryPinsker.lean)
and `StabCode.layoutLoss_limit` in
[LayerRigidity.lean](../../FTQCLean/Stabilizer/CheckCost/PairLayer/LayerRigidity.lean).

These are existence and converse results. The packing proof does
not supply a fast search algorithm, local routing, or a threshold
for a noisy extraction circuit.
