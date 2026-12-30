# How many redundant quantum registers are needed?

Take a block of $n$ physical registers of local dimension $q$.
We require exact correction of up to $t$ arbitrary register errors,
expressed by a subspace code with distance at least $2t+1$. Write
$k$ for the number of full logical registers, so the dimension is
$q^k$. The cost is $r=n-k$, measured in whole registers.
Let $r_*$ be its minimum over all such codes. We count a block
with no logical register as having cost $n$.

See [shared power checks](power-checks.md) for sharper costs, including
exact single-error optima and an improved leading constant for sparse errors.

## Exact finite estimates

Put $V_j=\sum_{i=0}^j(q^2-1)^i\binom ni$. For $q\ge2$, define

$$
 H=\lceil\log_q V_t\rceil,\qquad
 P=\left\lceil\log_q\frac{V_{2t}-1}{q-1}\right\rceil,\qquad
 G=\left\lfloor\log_q\left((q-1)\binom{2t}t\right)\right\rfloor.
$$

For $1\le t$ and $2t\le n$, the new
[redundancy comparison](../../FTQCLean/Quantum/Code/Qudit/Redundancy.lean)
gives

$$
 \min(n,\max(4t,H))\le r_*\le\min(n,P),
 \qquad P+G\le 2H.
$$

* The first inequality is necessary for every $q\ge2$. It combines
  quantum Singleton with the [all-dimension packing theorem](../../FTQCLean/Quantum/Code/Qudit/Every.lean).
  The latter now includes [all qutrit lengths](qutrit-hamming.md).
* The existence inequality $r_*\le\min(n,P)$ uses a prime power $q$.
  The last inequality comparing the two numerical budgets holds for
  every $q\ge2$.
* At $t=0$ the full block is feasible. At $4t\ge n$ the optimum is
  $n$ by quantum Singleton. Lean includes both cases.

These are code parameters. The proofs give neither a decoding-time
guarantee nor a fault-tolerant circuit for the codes. In particular, $P$
is a sufficient budget and need not be optimal.

## Checked examples

The [test file](../../tests/QuditRedundancy.lean) uses a
[verified integer recurrence](../../FTQCLean/Quantum/Code/Qudit/RedundancyCheck.lean).
Each row includes a proof of existence with the given number of logical
registers. The bound on all codes comes from the packing and Singleton
inequalities.

| $q$ | $n$ | $t$ | Necessary redundancy | Sufficient redundancy | Guaranteed logical registers |
|---:|---:|---:|---:|---:|---:|
| 3 | 100 | 3 | 17 | 30 | 70 |
| 2 | 1,024 | 16 | 141 | 253 | 771 |
| 4 | 1,024 | 16 | 90 | 163 | 861 |
| 3 | 10,000 | 100 | 697 | 1,268 | 8,732 |

For the first row the ordinary Gilbert–Varshamov test needs 31
registers. Projective counting alone improves it by at most one,
as proved by `QCode.Redundancy.comparison`. The much larger saving $G$
is relative to doubling the packing cost.

## Why the two budgets are close

1. In the [symplectic averaging proof](../../FTQCLean/Symplectic/ProjectiveGV.lean)
   of the quantum Gilbert–Varshamov bound (Gottesman, Section 7.1,
   after eq. (7.2)), it suffices to exclude one nonzero vector per
   line. All other elements are nonzero scalar multiples of it.
   Thus the exact sufficient test for distance $w+1$ becomes
   $(V_w-1)(q^{n+k}-q^{n-k})<(q-1)(q^{2n}-1)$.
   The [Hilbert-space theorem](../../FTQCLean/Quantum/Code/Qudit/Projective.lean)
   constructs an isotropic stabilizer code in either characteristic
   and uses a [local isometry](../../FTQCLean/Quantum/Code/Alphabet.lean)
   to put it into any physical bases with at least $q$ levels.
2. For the [volume comparison](../../FTQCLean/Quantum/Code/Qudit/VolumeDoubling.lean),
   a Pauli of weight at most $2t$ is the sum of two radius-$t$
   Paulis in at least $\binom{2t}t$ ways. At distance $2t$ one may
   split the support evenly. Moving the centres closer only increases
   their intersection, by the balanced increment identity
   (Zhang–Chen, arXiv:2606.22538v2, eq. (12)).
   Exactly $V_t$ ordered pairs sum to zero. Counting the other pairs
   gives $\binom{2t}t(V_{2t}-1)\le V_t(V_t-1)$. This yields the
   integer saving $G$ including all rounding.

## Scaling with the number of errors

The [volume estimates](../../FTQCLean/Quantum/Code/Qudit/VolumeEstimate.lean)
trap $V_t$ between $((q^2-1)n/t)^t$ and $e^t$ times that value.
Write $L=t\log_q(n/t)$. The
[finite estimates](../../FTQCLean/Quantum/Code/Qudit/RedundancyBounds.lean)
give $L\le r_*\le 2L+10t$ for prime powers and $1\le t\le n/2$.

At fixed $q$, as $n/t\to\infty$, $H/L\to1$ and $P/L\to2$.
The exact leading constant for the optimum is not identified by these
two estimates alone. The [asymptotic theorems](../../FTQCLean/Quantum/Code/Qudit/RedundancyScaling.lean)
also give a rate criterion. For any sequence of prime powers, positive
block lengths and $0\le t\le n$, the maximum rate $k/n$ tends to one
if and only if $t/n$ tends to zero. This includes radii that grow with
the block size.
