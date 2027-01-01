# Minimum depth and gate count for direct syndrome readout

How fast can a high-rate code correct one error if it measures its
checks directly? These new Lean results optimize over both the
stabilizer and the circuit. They go beyond the [three-quarter law
for mean check weight](check-density.md) by controlling the worst
load on each side of the circuit, including a sharp order for the
second term.

## Results

Let $n$ be the number of data qubits, $L=\lceil\log_2 n\rceil$,
$s=\lceil\log_4(4n)\rceil$ and $r=2s+6$. Require distance at least
three and at least $n-r$ logical qubits. This gives away at most
eight logical qubits relative to the Hamming bound. Let $A$ be the
total control budget and $B=\min(A,n)$. Minimize depth $T$ and
two-qubit gate count $G$ separately. For every sufficiently large
integer length the results are as follows.

| Budget | Optimum |
|---|---|
| $A\ge n$ | $T=\tfrac74 L-\Theta(\sqrt L)$ even with unbounded excess controls |
| $A\ge C L^{3/2}$ for a sufficiently large constant $C$ | $T=L+\tfrac34(n/B)L-\Theta((n/B)\sqrt L)$ |
| $B/L\to\infty$ or $B$ an exact positive multiple of $r$ | $(T-L)B/(nL)\to3/4$ |
| Any $A\ge r$ | $G=\tfrac34 nL-\Theta(n\sqrt L)$ |

For instance, with $A=r$ the optimal depth is asymptotic to
$3n/4$. At half as many controls as data sites it is asymptotic to
$5L/2$. Doubling that control budget reduces the leading depth by
30 percent. All these results are in the direct model below.

The main limit statements are `PauliReadout.full_limit`,
`adjusted_limit`, `adjusted_limit_growing` and `gate_limit` in
[ReadoutScaling.lean](../../FTQCLean/FT/Readout/Bounds/ReadoutScaling.lean).
[FullWidth.lean](../../FTQCLean/FT/Readout/Bounds/FullWidth.lean) gives
the following explicit estimate for $A\ge n$ and $n>4^{14}$ with
$u=\lfloor\sqrt L\rfloor$,

$$14L\le8T+44u+104,\qquad 16T+u\le28L+257.$$

The constants are conservative. The square-root savings are
asymptotic. At a concrete length the construction itself can be
used much earlier. [A checked example](../../tests/ReadoutScaling.lean)
on 1,000,000 sites gives at least 999,972 logical qubits in 39
layers, with 999,992 controls and at most 22,000,776 two-qubit
gates. There is no claim of exact optimality at that length.

## What gets counted

[DirectPlan.lean](../../FTQCLean/FT/Readout/DirectPlan.lean)
defines `Plan`, `Direct` and the larger converse class `Relaxed`.
Start one bit per measured row, grow its dedicated group by CNOTs
and use one controlled data operation per incidence. Gates sharing
a wire require different layers. The construction permits overlap
and corrects nontrivial ordering signs by CZs before the product
basis change. `Plan.extract` proves the exact syndrome projection
for every data input and raw outcome. `Plan.unitary` proves
unitarity. Connectivity is unrestricted, gates are ideal, and
only two-qubit operations are charged. This does not bound the cost
of fault tolerance for the extraction circuit itself or of general
joint measurement architectures.

## Achievability

* [QuaternaryTail.lean](../../FTQCLean/Classical/QuaternaryTail.lean)
  proves that a fraction at least $1/28$ of the four-letter words
  of length $s$ have weight at most $(3s-l)/4$ when $4l^2\le s$.
  The second and fourth moments on one bit imply a frequently
  occurring letter. Translate it to zero.
* [QuaternaryBalance.lean](../../FTQCLean/Classical/QuaternaryBalance.lean)
  balances the nonzero frequencies using cyclic shifts, with
  room for a partial orbit. Reserve the zero word.
* [PackedColumns.lean](../../FTQCLean/Stabilizer/CheckCost/Packets/PackedColumns.lean)
  replaces each word by eight sites. Six fixed check rows separate
  their 24 error labels, with exactly four incidences per row and
  three per site. A nonzero letter activates two further rows at
  every site of its group. Every choice commutes.
* [PasteColumns.lean](../../FTQCLean/Stabilizer/CheckCost/Packets/PasteColumns.lean)
  pastes in a [short final register](../../FTQCLean/Stabilizer/CheckCost/Packets/ShortSpreads.lean)
  at the reserved zero projection. [PackedFamily.lean](../../FTQCLean/Stabilizer/CheckCost/Packets/PackedFamily.lean)
  proves `Symp.Checks.Packed.low_peaks`. Every site meets at most
  $(3s+6-l)/2$ checks and every check touches at most
  $n(3s+1-l)/(4s)$ sites. Take $l=\lfloor\sqrt s/2\rfloor$.
* [DepthUpper.lean](../../FTQCLean/FT/Readout/Bounds/DepthUpper.lean)
  gives `packed_plans`. For each $c\ge1$ with $a=rc\le n$, the
  same code achieves the two bounds simultaneously,

$$2G+l\,n\le (3s+15)n,\quad
2Ta+l\,n\le 2\lceil\log_2 c\rceil a+(3s+17)n.$$

Group rounding from
$B$ down to $r\lfloor B/r\rfloor$ costs at most a factor
$1+1/\lfloor B/r\rfloor$ on the term for data interactions.

## Converse

[PartialCost.lean](../../FTQCLean/Stabilizer/CheckCost/LatinSquare/PartialCost.lean)
uses the entropy deficit of the syndrome set on sites free of
stabilizers. Even if the stabilizer is degenerate, the total cost
of **any** subset of $u$ basis rows is at least
$(3nu-(3v+1)n)/4$ whenever $v^2\ge13u$.

[DepthLower.lean](../../FTQCLean/FT/Readout/Bounds/DepthLower.lean)
retains an independent subset of the actual scheduled measurements.
An early cut at $h=\lceil\log_2\lfloor n/r\rfloor\rceil$ leaves
fewer than $2n$ data interactions possible in the first $h+1$
ticks. In the tail at most $B$ data interactions fit per tick.
Thus even with arbitrary interleaving, redundant checks, and all
CNOTs and signs free in the gate count,

$$3sn\le 2G+(9\lfloor\sqrt s\rfloor+8)n,\quad
2hB+3sn\le 2TB+(9\lfloor\sqrt s\rfloor+12)n.$$

`Relaxed.discrete_lower` gives a further bound if $u$ groups
must have at most $c$ controls each. Then
$4uTc\ge3nu-(3v+1)n$. This accounts for whole wires when averaging
the width alone would be misleading.

[DepthOptimum.lean](../../FTQCLean/FT/Readout/Bounds/DepthOptimum.lean)
takes the integer infima. `Scale.whole_interval`,
`Scale.wide_interval` and `Scale.gate_interval` give finite bounds
and `Scale.upper` gives an attainable joint budget.
