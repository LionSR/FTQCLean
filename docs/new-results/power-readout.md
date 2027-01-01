# The integer steps in the cost of readout

Use $n$ data sites, require at least $n-r$ logical qubits and
distance at least three. Allow $A\ge r$ controls. In the
[direct readout model](direct-scaling.md) the gate cost includes
all two-qubit gates. There is no deadline in this result. A site's
load counts the checks touching it.

## Main prices

Fix an integer $s\ge2$. Let both $n$ and $r$ grow with
$r^{s-1}=o(n)$ and $n=o(r^s)$. No exact power law, primality
or divisibility assumption is needed. Put $d_s=\lceil 3s/2\rceil$.

* The minimum gate count $G$ satisfies $G/n\to d_s$.
* The smallest possible maximum check weight is asymptotic to
  $d_s n/r$.
* The smallest possible maximum site load is **eventually
  exactly** $\max(4,d_s)$.
* For $s\ge3$ the savings below $d_s n$ are of order $r^{s-1}$.
  This order is achievable while respecting the optimal site cap.

These are new results. See `StabCode.PowerBand.charges` and
`degree` in [PowerCosts.lean](../../FTQCLean/FT/Readout/Bounds/PowerCosts.lean)
and `PauliReadout.step_savings` in
[StepSavings.lean](../../FTQCLean/FT/Readout/Bounds/StepSavings.lean).
The [exponent criterion](../../FTQCLean/Stabilizer/CheckCost/Redundancy/PowerBand.lean)
gives the following examples for $\log r/\log n\to p$.

| Exponent $p$ | Step | Limiting gates per site | Eventual least peak |
|---|---:|---:|---:|
| $(1/2,1)$ | 2 | 3 | 4 |
| $(1/3,1/2)$ | 3 | 5 | 5 |
| $(1/4,1/3)$ | 4 | 6 | 6 |
| $(1/5,1/4)$ | 5 | 8 | 8 |
| $(1/6,1/5)$ | 6 | 9 | 9 |

This covers all the open intervals. At $n$ comparable to a
power $r^s$ the constants can matter. See the separate
[Latin construction](latin-speed.md) for one such boundary.

## Why limiting the busiest site changes the average

On step two the infimum over fixed site caps is approached
strictly from above. For a fixed cap $D\ge4$, both $G/n$ and
the optimal maximum check weight times $r/n$ have limit

$$
c_D=
\begin{cases}
24/7 & 4\le D\le16,\\[2pt]
3+\dfrac{3(D-3)}{3+\lfloor D^2/3\rfloor} & D\ge17 .
\end{cases}
$$

In particular the first improvement beyond four requires
seventeen, when the price becomes $113/33$. As $D$ increases,
$c_D-3\sim9/D$. These are fixed-cap limits. Interchanging them
with an arbitrary growing cap is not asserted here.
[PowerCosts.lean](../../FTQCLean/FT/Readout/Bounds/PowerCosts.lean)
contains `plateau` and `beyond`.

### Counting the repeated pairs

1. On a basis of rank $r_0$, at least $n-2r_0$ sites have
   globally distinct labels among those sites, all of weight at
   least two. This follows by first restricting to free sites and
   then removing any site with a singleton label. The original
   coordinates are retained for the commutator calculation.
2. At a retained site of load three, the rows have three
   different nonzero Pauli types. The three single-error labels
   are exactly the pairs of these rows. Every pair must
   anticommute locally again at a different site, because the
   checks commute on the full register. It cannot recur as a
   label on another retained site.
3. At load $d$, classes of sizes $a,b,c$ supply at most
   $ab+ac+bc\le\lfloor d^2/3\rfloor$ such pairs. At load four
   the only way to reach five would have sizes $2,1,1$. The two
   singleton classes already form a two-bit label, leaving at
   most four pairs available. The maximum contribution per
   extra interaction is therefore governed by
   $\max(7,(3+\lfloor D^2/3\rfloor)/(D-3))$ for $D\ge5$,
   and is seven for four.
4. Charging even the discarded sites to their actual work yields
   $G\ge c_D(n-2r_0)$. For a cap of three one must have
   $n\le4r_0$. The argument allows degenerate stabilizers and
   redundant lists.

See [CleanSites.lean](../../FTQCLean/Stabilizer/CheckCost/Layouts/CleanSites.lean),
[Stabilizer/CheckCost/Corners/Charge.lean](../../FTQCLean/Stabilizer/CheckCost/Corners/Charge.lean)
and [Stabilizer/CheckCost/Corners/Converse.lean](../../FTQCLean/Stabilizer/CheckCost/Corners/Converse.lean).

### Constructions attaining the price

* **Cube.** Take the 12 edges as check labels and the eight
  vertices and six faces as sites. A vertex touches its three
  edges with different Pauli types. A face uses one Pauli type on
  each opposite pair. Every corner is counted twice. The result
  uses 48 interactions on 14 sites, with peak four.
* **Translated parabolas.** Split $D$ points of the parabola
  $(x,x^2)$ into three classes as equal as possible, over the
  smallest ternary field of order at least $D$. Put one site on
  each translate. Two active points determine the translate
  because the ordered difference gives both the sum and the
  difference of their first coordinates. For every locally
  anticommuting pair $x,y$, the rows $x,y,-x-y$ form an affine
  triangle. Translation symmetry supplies the other two edges.
  A single three-interaction site on each such triangle restores
  commutation. Counting edges gives exactly the second price.

See [CubeTile.lean](../../FTQCLean/Stabilizer/CheckCost/Corners/CubeTile.lean),
[AffineTriangles.lean](../../FTQCLean/Stabilizer/CheckCost/Layouts/AffineTriangles.lean),
[ParabolaChecks.lean](../../FTQCLean/Stabilizer/CheckCost/Layouts/ParabolaChecks.lean)
and [PeakTile.lean](../../FTQCLean/Stabilizer/CheckCost/Corners/PeakTile.lean).

## Higher steps and arbitrary lengths

A site with three labels of weight at least $s$ pays the rounded
charge because each interaction sets two syndrome bits. Rounding
only after summing would lose half a gate per site for odd $s$.
[StepLower.lean](../../FTQCLean/Stabilizer/CheckCost/Layouts/StepLower.lean)
charges every deficit to the finite light layers. For the upper
bound, remove one coordinate from a constant-weight tile to
obtain the preceding odd threshold. Its missing bit is determined
by the original weight, so this preserves separation.

[Stabilizer/CheckCost/Layouts/Packing.lean](../../FTQCLean/Stabilizer/CheckCost/Layouts/Packing.lean)
places each tile using only rows with room for it. A vanishing
fraction of reserved rows suffices to avoid all previously used
labels. A short final register built from five-site codes and
tetrahedra never exceeds peak four.
[PowerLayout.lean](../../FTQCLean/Stabilizer/CheckCost/Layouts/PowerLayout.lean)
transfers finite prices to all sufficiently large lengths.
A separate construction on two sets of rows places order
$r^{s-1}$ sites at the preceding, cheaper step.

## Finite results at 1,048,576 sites

| Redundancy | Required payload | Least peak load | Two-qubit gate bounds |
|---:|---:|---:|---:|
| 64 | 1,048,512 | 8–9 | 7,663,088–9,437,184 |
| 185 | 1,048,391 | 6 | 5,753,939–6,291,456 |
| 700 | 1,047,876 | 5 | 4,993,330–5,242,880 |
| 16,384 | 1,032,192 | 4 | 3,482,771–3,595,136 **at cap four** |

The first lower bound improves the unrounded entropy example.
Only the final gate interval assumes a fixed site cap. See
[PowerPricing.lean](../../tests/PowerPricing.lean) and
[EntropyPricing.lean](../../tests/EntropyPricing.lean).
The statements concern ideal, all-to-all direct syndrome circuits.
They do not certify routing cost or fault tolerance of a noisy
implementation.
