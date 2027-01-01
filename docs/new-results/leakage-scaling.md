# How many wires does a toric memory with leakage need?

**The lifetime costs a factor of $ℓ$ in the sufficient noise rate. It costs
no factor of $ℓ$ in the distance.** This resolves the lifetime gap in
[the earlier note](leakage-surface.tex) for its local-stochastic Pauli model.
The result holds even for the existing minimum-mechanism decoder. A second
decoder gives a smaller sufficient wire count.

All results below concern the library's four-layer toric extraction circuit.
The Lean namespace is `Toric.Extraction.Leakage`. These are new results in
this library. The references in the original note motivate the problem.

## Experiment and guarantees

Take an $L$ by $L$ torus with $L ≥ 2$, $T$ noisy rounds, one perfect terminal
readout and lifetime $ℓ ≥ 1$. Each ordinary faulty location can carry an
arbitrary allowed label. A leak starting on wire $w$ in round $t$ can place
labels on any subset of the locations touching $w$ from $t$ through
$t+ℓ-1$, truncated to the run. The labels can depend on the entire history.
The probability of any specified $a$ ordinary faults and $b$ leak starts
occurring together is at most $p^a p_L^b$, with $p,p_L ≥ 0$.
This is the joint local-stochastic law of
[LeakageThresholdDefs](../../FTQCLean/FT/Counting/Leakage/ThresholdDefs.lean).

The decoder sees just the syndrome record. Failure means that the corrected
final data differs from the intended state by more than a stabilizer and a
global phase. Define

$$
M=\lceil T/ℓ\rceil,\qquad Q=(16ℓ+2)p+4ℓ p_L,\qquad d=\lceil L/4\rceil.
$$

For either decoder, if its ratio $r$ is below one, then

$$
P_{\rm fail} \le \frac{LM}{100}\,\frac{r^d}{1-r}.
$$

| Decoder | Ratio $r$ | Convenient bound | Lean theorem in [LeakageBlocks](../../FTQCLean/FT/Counting/Leakage/Blocks.lean) |
| --- | --- | --- | --- |
| Original minimum number of mechanisms | $2e^3\,74^2 Q$ | $220000 Q$ | `failureMass_le_compressed` |
| Minimum number of spacetime blocks | $4e^2\,74^2 Q$ | $161850 Q$ | `block_failureMass_le` |

The first line changes only the proof. The second uses the same raw record
and a different minimization objective. Neither decoder observes leak starts.

For comparison, `Leakage.failureMass_le` uses
$Δ_ℓ=7ℓ\,115201(2ℓ+1)$ and requires
$\max(p,p_L)<(2eΔ_ℓ)^{-2}$. Its exponential factor is
$(2eΔ_ℓ\sqrt{\max(p,p_L)})^{\lceil L/(7ℓ)\rceil}$.
The table evaluates the three **sufficient rate cutoffs** for $p=p_L$,
rounded for display. They are analytic guarantees, not estimates of a
device threshold.

| Lifetime | Earlier proof | Same decoder, new proof | Block decoder |
| ---: | ---: | ---: | ---: |
| 1 | $5.78·10^{-15}$ | $2.07·10^{-7}$ | $2.81·10^{-7}$ |
| 2 | $5.20·10^{-16}$ | $1.08·10^{-7}$ | $1.47·10^{-7}$ |
| 10 | $1.18·10^{-18}$ | $2.25·10^{-8}$ | $3.06·10^{-8}$ |
| 100 | $1.29·10^{-22}$ | $2.27·10^{-9}$ | $3.09·10^{-9}$ |

For example, $\max(p,p_L)≤1/(5000000ℓ)$ gives $r≤121/125$ for the
original decoder. The side may grow along any sequence tending to infinity.
If $r≤ρ<1$ uniformly, failure tends to zero even for
$M≤c L^a s^d$ eventually, provided $c,s≥0$ and $sρ<1$. This includes
size-dependent lifetimes, rates, label choices and sample spaces.
See `compressedRatio_le_of_rate`, `failureMass_tendsto_zero_compressed`
and `footprint_min` in [LeakageResources](../../FTQCLean/FT/Counting/Leakage/Resources.lean).

## Why the exponent is sharp

1. **Spatial distance.** Track the two Pauli sectors through each matching.
   All faults touching any of the four wires with one HGP coordinate
   can affect at most two parallel cuts in each orientation of each sector,
   however long they persist. With fewer than $\lceil L/2\rceil$ such
   coordinates a cut is missed in every case. A silent history then has
   trivial logical winding. See `spatial_distance` and `le_two_mul_card_of_logical`
   in [LeakageGeometry](../../FTQCLean/FT/Counting/Leakage/Geometry.lean).
2. **Attainment.** At every other star along a horizontal row put a data Z
   on the west CNOT in one round and a Z on both outputs of the east CNOT
   in the following round. The two detector columns have their endpoints in
   the same time slice. They cancel around the row while the Z loop remains.
   For odd $L$ the last star supplies only the west CNOT. Hence the minimum
   number of mechanisms explaining a silent logical history is exactly
   $\lceil L/2\rceil$ for $T,ℓ≥2$. See `effectiveDistance_eq` in
   [LeakageDistance](../../FTQCLean/FT/Counting/Leakage/Distance.lean).
3. **Blocks.** Group starts by coordinate and by bins of $ℓ$ rounds. Each
   actual mechanism is charged once. Each bin contains at most $16ℓ+2$
   ordinary locations and $4ℓ$ leak starts per site. Its detectors lie in
   a three-by-three box in that bin or the next, so the overlap graph has
   degree at most $5^2·3-1=74$. The distance bound still applies.
4. **Counting.** Minimum-mechanism failure gives a connected witness with
   at least half its vertices faulty. Its image is connected, but many
   faults can map to the same block. An image of size $j$ requires at least
   $k=\lceil j/2\rceil$ original faults inside it. Their total rate is at
   most $jQ≤2kQ$. Bounding the degree-$k$ coefficient of
   $\prod_i(1+p_i x)$ at $x=1/(2Q)$ gives $(2eQ)^k$ for $Q>0$. The
   zero-rate case is separate. The block decoder instead pays $(4Q)^k$
   by counting subsets. Each connected set was counted once per root.
   Dividing by the minimum size and grouping sizes $2k-1,2k$ gives the
   displayed bound with $d=\lceil L/4\rceil$, including for odd distances.
   See [MechanismCompression](../../FTQCLean/FT/Counting/ToricCircuit/MechanismCompression.lean)
   and `SimpleGraph.sum_connectedClustersGE_le_half` in
   [Peierls](../../FTQCLean/FT/Counting/Peierls.lean).

## Converse for every record-only Pauli decoder

For $1≤m≤\min(T,ℓ)-1$ and $0≤2mp_L≤1$, a **single** allowed distribution
with zero ordinary faults forces every decoder to have

$$
P_{\rm fail} \ge \frac12\min\left(1,\;
L\left\lfloor\frac{T-1}{m}\right\rfloor (2mp_L)^d\right).
$$

Take $m=ℓ-1$ when $T≥ℓ≥2$. The power of $p_L$, the linear factor in $L$
and the order of the time factor all agree with the upper bound for
leakage alone, with different constants inside the exponential.
The power also matches along $p=p_L$ because a zero-ordinary-fault
distribution is still allowed.

The construction pairs the stars used in the distance proof. For each
pair it draws a side and one of $m$ possible start times. The missing
member of an incomplete pair contributes no fault. Complementing all
sides leaves the complete record unchanged and changes the logical class.
Each prescribed compatible leak fixes a different draw. The experiment
can be placed in any row and any disjoint start window. A nonempty set of
specified leaks occurs in at most one placement, so mixing the placements
increases the total probability of ambiguity without violating the rate
constraints. Extra probability mass is assigned to a clean run.

A second construction uses data idles in the last round and permits
$m=\min(T,ℓ)≥1$. In particular, to guarantee failure strictly below $1/2$
one needs $p_L<1/(2m)$, irrespective of $L$. This proves the inverse-lifetime
order when $T≥ℓ$. It does not establish an iid converse or a sharp threshold
constant. See `exists_hard_ensemble_spacetime`, `exists_hard_ensemble` and
`HardEnsemble.for_estimate` in [LeakageConverse](../../FTQCLean/FT/Counting/Leakage/Converse.lean).

## Sizing a memory

Give [LeakageSizing](../../FTQCLean/FT/Counting/Leakage/Sizing.lean) integers
$0≤u<v$ with $r≤u/v$. For target $2^{-k}$, `sideFor u v M k` with proof of
$u<v$ returns the **least side certified by this test**. The comparison
uses only natural numbers.

$$
L≥2,\qquad LM 2^k v u^d ≤ 100(v-u)v^d.
$$

For $u2^b≤v$ and integer $b≥1$, put $n=k+\lceil\log_2 M\rceil$ (taking
the log term as zero at $M=0$). Then
`sideFor_le_sideBound` gives a side no larger than
$\max(2,4\lceil(n+\lceil\log_2(n+1)\rceil-2)/b\rceil-3)$.
There are exactly $4L^2$ data and ancilla wires together.
Conversely, for $k≥2$, $1≤m≤\min(T,ℓ)-1$ and $2mp_L≥2^{-b}$,
`ReliableAt.bits_le` requires

$$
k+\left\lceil\log_2\left(L\left\lfloor(T-1)/m\right\rfloor\right)\right\rceil
  ≤ b\lceil L/4\rceil+1.
$$

The sufficient and necessary values of $b$ usually differ.
`wireCost_le` and `ReliableAt.wireCost_ge` turn these inequalities into wire
bounds. At fixed positive rates safely below threshold the wire cost grows
quadratically in the target error bits plus the logarithm of the run length.

For $T=10^7$, $ℓ=10$, $p=p_L=10^{-9}$ and $k=40$, the new rate
certificate for the original decoder gives side 53 (11,236 wires), and the block certificate gives
side 45 (8,100 wires). The converse with $m=9$, $b=26$ rules out sides
below 9 (324 wires). Decreasing both rates to $10^{-10}$ gives side 29
(3,364 wires) for the original decoder. Each number is checked by Lean in
[the regression tests](../../tests/Leakage/Sizing.lean).

```sh
lake build FTQCLean.FT.Counting.Leakage.Resources
lake env lean -DwarningAsError=true tests/Leakage/Sizing.lean
```

The circuit is fixed. Wire counts exclude the cost of the process that
limits the lifetime, classical computation and any hardware outside that
model. The two decoders use exhaustive finite searches. The argument does
not cover coherent leakage, loss with skipped gates, or a rotated patch.
