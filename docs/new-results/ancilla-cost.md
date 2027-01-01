# One additional gate per physical qubit

In the [direct readout model](readout-circuit.md), let $G(n,k,A)$ denote the least
two-qubit gate count at distance at least three with at least $k$ logical qubits on
$n$ physical sites, at most $A$ controls and no deadline. The gate count includes
the control trees and any sign corrections. Extra physical sites must be checked.

**Result.** There is a function $e(k)$ of the logical payload alone such that

$$G(n,k,A)=n+2k+e(k)\quad(n\ge k+2e(k),\ A\ge n-k).$$

In particular the marginal price of a physical site is exactly one gate.
Write $t=\lfloor\sqrt{k}\rfloor$ and $s=\lfloor\sqrt{2t}\rfloor$. The finite estimates

$$225k\le 4e(k)^2+600e(k),\qquad e(k)\le 8t+12s+30$$

give $e(k)=\Theta(\sqrt k)$ with lower coefficient $7.5$ and upper
coefficient $8$. The [paired Latin construction and parity bound](paired-latin.md)
close this gap at $23/3$ and reduce the sufficient length for the exact price law. The lower bound $n+2k+e(k)$ applies to every feasible width
and deadline. The upper estimate already holds at $n\ge k+3t+5s+14$ for
$A\ge n-k$.

At one million logical qubits, three trimmed squares of orders 1001, 33 and 5
use 1,003,118 physical sites and at most 3,118 controls. The optimum is between
**3,010,696 and 3,011,420 gates** using the parity bound for the lower endpoint.
The compressed one-gate increment holds from 1,003,699 physical sites onward,
improving on 1,016,604 from the first compression argument. See [tests/AncillaCost.lean](../../tests/AncillaCost.lean).

## Proof

1. **One square.** Use three classes of $b$ rows. The site $(i,j)$ carries
   one incidence in each class, addressed by $i,j,i+j$ over the cyclic group.
   Append a single common site carrying X, Z, Y on the three classes. Each
   pair of rows from different classes meets exactly once on the grid and once
   on the added site. The checks commute and all nonidentity one-site syndromes
   remain distinct and nonzero. The rows sum to zero in
   phase space. Delete one, reducing the work to $(3b-1)(b+1)$ and guaranteeing
   at least $(b-1)(b-2)$ logical qubits on $b^2+1$ sites.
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

## Tightening the converse

On the full basis, consider the sites touched at most twice. For a presentation
at the optimum, every fixed site is touched exactly once. Adjoining one error
representative per singleton syndrome to the stabilizer therefore spans both
Pauli axes at every site touched at most twice. This bounds the rank $q$ visible
on the remaining sites. Keep a corresponding sublist of the original checks.
Write $f_i$ for the excess of its load at site $i$ above three, clipped at zero,
and $H=\sum_i f_i$. The rank count and the commutation constraints imply

$$3q+2H\le2e,\quad 6k\le q^2+6e,\quad 9k\le\sum_i f_i^2+24e.$$

The last inequality counts the pairs of locally anticommuting checks that
must meet again. As $f_i\le q$, their second moment is at most
$\min(H^2,q^2+(H-q)^2)$. If $3H\le5q$ this makes
$25\sum_i f_i^2\le(3q+2H)^2$. Otherwise the pair count alone suffices.
Combining these estimates gives the displayed lower bound on $e$.

These are new work estimates for this model. Lengthening and direct sums use
the rules of Calderbank, Rains, Shor and Sloane, Theorem 6. Added qubits make
the padded code degenerate. The argument permits large checks, all-to-all gates,
a long serial schedule and arbitrary redundant presentations in the converse.
It makes no circuit-noise or geometric locality claim.

## Lean statements

* [LatinCorner](../../FTQCLean/Stabilizer/CheckCost/LatinSquare/Corner.lean) and
  [SquareRootUpper](../../FTQCLean/Stabilizer/CheckCost/LatinSquare/SquareRootUpper.lean) prove
  `Symp.Checks.Latin.square_code` and `StabCode.Work.Fits.two`.
* [SquareRootWork](../../FTQCLean/Stabilizer/CheckCost/LatinSquare/SquareRootWork.lean),
  [DropFixed](../../FTQCLean/Stabilizer/ErrorStructure/Erasure/DropFixed.lean) and
  [PayloadPremium](../../FTQCLean/Stabilizer/CheckCost/LatinSquare/PayloadPremium.lean) prove
  `StabCode.IsGeneratedBy.premium`, `drop_fixed` and
  `StabCode.Work.iff_of_length`.
* [PremiumMoment](../../FTQCLean/Stabilizer/CheckCost/LatinSquare/PremiumMoment.lean) and
  [TrimBudget](../../FTQCLean/Stabilizer/CheckCost/LatinSquare/TrimBudget.lean) prove
  `StabCode.Work.moments`, `premium_bounds` and `Fits.competitive`.
* [AncillaCost](../../FTQCLean/FT/Readout/Bounds/AncillaCost.lean) proves
  `PauliReadout.leastGates_payload`, `leastGates_extra`, `leastGates_squares`
  and `Plan.optimal_structure`.
