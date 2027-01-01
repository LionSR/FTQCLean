# The middle range of the qutrit quantum Hamming bound

For a qutrit subspace code of length $n$, dimension $K\ge2$ and
distance at least $2t+1$, the library now proves

$$
 K V \le 3^n,\qquad V=\sum_{i=0}^{t}8^i\binom ni.
$$

The [public theorem](../../FTQCLean/Quantum/Code/Qudit/Qutrit.lean) is
`QCode.quditHammingBound_three`. The version ending in a prime takes
an arbitrary distance $d$ and sets $t=\lfloor(d-1)/2\rfloor$. Both
include degenerate, impure and nonadditive codes. The assumption $K\ge2$
matters because one-dimensional subspaces detect every error under the
library's definition.

The bound is due to [Zhang and Chen](https://arxiv.org/abs/2606.22538v2).
The library already covered $17n\le72t$ and $373t\le84(n-1)$.
The new proof fills the open interval between these ranges, using the
same filter as their equation (9) and different estimates. In particular,
the proof below does not require the large finite sweep of $(t,n,s)$
triples described in the [research notes](../research/quantum-hamming/qhb_qudit_q3_routes.md).

## A resource constraint

At $n=4400$ and distance at least $2001$, Singleton gives $K\le3^{400}$.
The packing inequality gives $K<3^{365}$, so at most 364 full logical
qutrits fit. The [regression test](../../tests/QutritHamming.lean) proves
this directly from the last summand of $V$, using falling factorials.
It also checks an even-distance example. These are exclusions. Existence
at the upper limits remains a separate question.

## Proof guide

All modules below are in [Quantum/Code/Qudit](../../FTQCLean/Quantum/Code/Qudit).
Write $L_s$ for the qutrit Lloyd polynomial, $C_s$ for the intersection
of two radius-$t$ Pauli balls with centres at distance $s$, and $B_s$
for the existing crude upper bound on $C_s$.

1. **Remove small and short instances.** In `QutritVolume` the last term
   bounds $23/24$ of the volume from below for $n\ge4t$. This reduces
   $1\le t<48$ to 47 integer inequalities at the longest middle length.
   For larger radii, keeping the terms $t-1,t,t+1,t+2$ of a tilted
   binomial sum extends $V\le81^t$ to $17n\le72t+68$ in the middle
   range. Quantum Singleton then suffices.
2. **Apply the filter.** For the remaining lengths we have $t\ge48$,
   $72t+68\le17n$ and $84n\le373t+84$. Put
   $h(s)=(n-s)(9s+n+7t-1)$. The existing transform in `QutritBridge`
   reduces the proof to $V Q_s\le81h(s)L_s^2$ for $1\le s\le2t$.
   Here $Q_s=\sum_{i=-2}^2 a_i C_{s+i}$ with the first term zero at
   $s=1$. `QutritRegion` gives the explicit coefficients.
3. **Use cancellation.** In `QutritIncrement`, $3(C_k-C_{k+1})\le2B_k$
   for $2\le k\le2t$. A binomial coefficient at an interior position
   takes at most half the mass of its row. The exceptional endpoint
   contributes at most one third of the full crude count by comparison
   with the adjacent row. Since $a_2\le-4a_1/5$, the two forward terms
   together contribute at most $11a_1 B_{s+1}/15$.
4. **Control the inner shells.** If $200s\le371t+400$ and $s\ge2$,
   `QutritBands` supplies $b>0$ with $9/100\le b^2\le27/50$,
   $B_{s+1}\le b^2 B_s$, and
   $9tb\le(1-b)(8(n-s)b-(s-1))$. The dual Krawtchouk recurrence in
   `QutritLloydRatio` propagates this last inequality backwards to
   give $0\le b L_j\le L_{j+1}$ for $1\le j\le s$.
   For $s\ge15$, 21 rational intervals cover every radius. On each
   interval a quadratic minorant certifies a cubic in the support
   fraction $r/s$. For $2\le s<15$, 31 intervals with direct neighbour
   tests suffice. Lean checks the table, its coverage and both endpoint
   inequalities. The first step uses $b=367/500$ and
   $B_2\le(149/250)B_1$.
5. **Close the comparison.** `QutritChain` starts with $VB_1\le L_1^2/2$
   and obtains $VB_s\le5L_s^2/9$ for all remaining inner shells.
   The same $b$ controls the preceding and following shells. Thus for
   $z=b^2$ it suffices to check
   $a_{-1}/z+a_0+11a_1z/15\le(9/5)81h(s)$.
   Multiplication by $z$ leaves a convex quadratic. `QutritEnvelope`
   proves the two endpoint inequalities and handles $s=1$ separately.
6. **Outer shells.** For $200s\ge371t+400$, `QutritTail` bounds the
   relevant consecutive increment ratios from below by 19 and gets
   $Q_s\le0$, including the last two shells. The proofs meet in
   `QuditBridge.Middle.core` in `QutritCore`. The module `Qutrit`
   combines this result with the volume bounds and the two previously
   proved ranges.

The proof uses exact arithmetic and kernel reduction. The only axioms
reported for the public theorems are `propext`, `Classical.choice` and
`Quot.sound`.
