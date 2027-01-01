# When a fixed site doubles the label count

At $n=1366$, 13 checks suffice for every single Pauli error and
1,365 extra pairs. One more pair needs at least 14. The extremal
graph must include **all** pairs through one site. The code fixes
that site by a weight-one stabilizer. This is an exact case of the
[partial-pair problem](partial-pairs.md).

## The construction and its converse

Let $m=(4^r-1)/3$, $r\ge3$, and $n=m+1$. Start with a perfect
quantum Hamming code on $m$ sites and add a fixed qubit. There is
one new independent check and no new logical qubit. Since errors at
the fixed site can be removed independently, a fault on any pair
containing it leaves at most one ordinary error. More generally this
works for $t$ errors and every $(t+1)$-set meeting the fixed site.

For the one-error case and **every** feasible budget $b$,
$$
L(n,b)\le2r+1\quad\Longleftrightarrow\quad b\le m.
$$
Here $L$ minimizes the rank over codes correcting all singles and
some $b$ pairs. In the feasible range $b\le m$ equality holds in
the rank bound. At $b=m$, the count of labelled errors including
identity is
$$
1+3n+9m=2\cdot 2^{L(n,m)}.
$$
Counting all Pauli labels as distinct syndromes would overcharge
this family by a full bit.

Conversely, suppose $W=2^{\mathrm{rank}}\le6n-4$ with $n\ge18$.
No graph has more than $n-1$ correctable pairs together with the
singles. At equality the graph is a star and a weight-one stabilizer
occurs at the center. Without **any** such stabilizer, $2b\le n$.

The proof also gives a general bound
$1+3n+9b\le2W+84$ for $n\ge128$ without a cap on $W$. For each
$k$ with $4(k+1)+10\le n$, at least one of the following holds.
$$
1+3n+9b\le W+k(6n-4),\qquad
W\ge 2^{k+1}(1+3(n-4(k+1))).
$$
If the span of checks of weight at most four has rank at most $k$,
set one independent **bit** per pivot to zero. This removes at most
$6n-4$ labels per pivot and prevents all collisions. Otherwise,
remove the supports of $k+1$ independent short rows. The remaining
singletons must fit in a subspace of codimension $k+1$.
Keeping the degree of a pivot site in the first bound forces the
star at equality.

## Exact memory risk for every rate

Assume $r\ge5$ and a nonempty schedule of $J$ stages. In the
mandatory-answer model with ideal syndrome increments and arbitrary
local-stochastic faults of rate $0\le p\le1$, put
$$
q(m,p)=\min\left(\binom m2p^2,\frac{mp}{2}\right).
$$
The least achievable worst-case risk at rank **at most** $2r+1$ is
$$
\min(1,J q(m,p)).
$$
At $m=1365$ and $p=1/1000$ the one-stage value is exactly
$273/400$. The converse permits arbitrary sacrificed singletons,
correlations between stages and joint processing. In particular,
it does not impose a distance in advance.

More generally the lower bound holds for $n\ge128$, $m=n-1$ and
$W\le6n-4$. At positive rates an optimum attaining this bound below
one must have a weight-one stabilizer. If no site is fixed the
lower bound gains at least
$$
\left\lfloor\frac{n-2}{8}\right\rfloor
\min\left(p^2,\frac{p}{n-2}\right)
$$
per stage before clipping. The proof constructs admissible noise on
omitted pairs with a degree bound at each site, including the case
where singletons can be sacrificed.

## Lean entry points

* [Bit counting](../../FTQCLean/Stabilizer/CheckCost/Incidence/BitVolume.lean),
  [pivot packing](../../FTQCLean/Stabilizer/CheckCost/Incidence/PivotPacking.lean) and
  [the one-bit bound](../../FTQCLean/Stabilizer/CheckCost/PairLayer/LayerPivots.lean).
* [Construction and rank threshold](../../FTQCLean/Stabilizer/CheckCost/PairLayer/StarLayer.lean),
  [degree](../../FTQCLean/Stabilizer/CheckCost/PairLayer/LayerDegree.lean) and
  [rigidity](../../FTQCLean/Stabilizer/CheckCost/PairLayer/StarRigidity.lean).
* [Noise witnesses](../../FTQCLean/FT/Noise/Risk/PairCoverRisk.lean),
  [risk lower bound](../../FTQCLean/FT/Memory/MandatoryAnswer/StarLower.lean),
  [schedule equivalence](../../FTQCLean/FT/Memory/MandatoryAnswer/Star.lean) and
  [examples](../../tests/PartialPairs.lean).
