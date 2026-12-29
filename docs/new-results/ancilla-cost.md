# One additional gate per physical qubit

In the [direct readout model](readout-circuit.md), let $G(n,k,A)$ denote the least
two-qubit gate count at distance at least three with at least $k$ logical qubits on
$n$ physical sites, at most $A$ controls and no deadline. The gate count includes
the control trees and any sign corrections. Extra physical sites must be checked.

**Result.** There is a function $e(k)$ of the logical payload alone such that

$$G(n,k,A)=n+2k+e(k)\quad(n\ge k+2e(k),\ A\ge n-k).$$

In particular the marginal price of a physical site is exactly one gate.
Write $t=\lfloor\sqrt{k}\rfloor$ and $s=\lfloor\sqrt{2t}\rfloor$. The finite estimates

$$3k\le e(k)(2e(k)+1),\qquad e(k)\le\min(13t+26,\ 9t+13s+41)$$

give $e(k)=\Theta(\sqrt k)$. The lower bound $n+2k+e(k)$ holds at every
feasible width and deadline. The upper estimate $n+2k+9t+13s+41$ already
holds at $n\ge k+3t+5s+16$ for $A\ge n-k$.

For a million logical qubits, 1,003,236 physical sites and at most 3,236 controls,
3,012,849 gates suffice. At and beyond 1,019,226 physical sites the exact
one-gate increment applies. See [tests/AncillaCost.lean](../../tests/AncillaCost.lean).

## Proof

1. **One square.** Use three classes of $b$ rows. The site $(i,j)$ carries
   one incidence in each class, addressed by $i,j,i+j$ over the cyclic group.
   Append a single common site carrying X, Z, Y on the three classes. Each
   pair of rows from different classes meets exactly once on the grid and once
   on the added site. The checks commute and all nonidentity one-site syndromes
   remain distinct and nonzero. This costs $3b(b+1)$ gates on $b^2+1$ sites.
2. **Two squares.** Fill most of $k$ with one square. The remainder is at most
   $2t$, so the rounding loss on the second square costs only $O(k^{1/4})$.
   Discard redundant checks, then add fixed qubits for one gate each.
3. **Converse.** Restrict to $k'$ free sites, where $k'\ge k$ is the actual
   payload. A basis of the restricted rows has size $q$. The lightest layers of
   its binary syndrome cube bound the work on the free sites. The lost rank
   bounds the number of singly touched sites off that register. Together they
   force $q\le2e$ and $3k\le2e+\binom q2$ if the total work is at most
   $n+2k+e$. They also force at least $n-k-2e$ singly touched sites.
4. **Compression.** Each of those sites has its own weight-one stabilizer.
   Delete as many as needed, losing all their incidences and no payload.
   Consequently the optimum excess over all lengths can be attained at
   $k+2e(k)$ sites. Padding gives every larger length. The diagonal sweep
   realizes the incidence price as an actual circuit. An optimizer at this
   price has one control per row, zero sign gates, and exactly one interaction
   per fixed site.

These are new work estimates for this model. Lengthening and direct sums use
the rules of Calderbank, Rains, Shor and Sloane, Theorem 6. Added qubits make
the padded code degenerate. The argument permits large checks, all-to-all gates,
a long serial schedule and arbitrary redundant presentations in the converse.
It makes no circuit-noise or geometric locality claim.

## Lean statements

* [LatinCorner](../../FTQCLean/Stabilizer/LatinCorner.lean) and
  [SquareRootUpper](../../FTQCLean/Stabilizer/SquareRootUpper.lean) prove
  `Symp.Checks.Latin.square_code` and `StabCode.Work.Fits.two`.
* [SquareRootWork](../../FTQCLean/Stabilizer/SquareRootWork.lean),
  [DropFixed](../../FTQCLean/Stabilizer/DropFixed.lean) and
  [PayloadPremium](../../FTQCLean/Stabilizer/PayloadPremium.lean) prove
  `StabCode.IsGeneratedBy.premium`, `drop_fixed` and
  `StabCode.Work.iff_of_length`.
* [AncillaCost](../../FTQCLean/FT/Readout/AncillaCost.lean) proves
  `PauliReadout.leastGates_payload`, `leastGates_extra`, `leastGates_squares`
  and `Plan.optimal_structure`.
