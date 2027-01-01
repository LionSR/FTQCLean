# Sharing checks at high quantum code rates

Let $q$ be a prime power. We want to correct any $t$ errors in a block of
$n$ registers with $q$ levels each. The [redundancy convention](qudit-redundancy.md)
counts one register for each unit of $n-k$ when the code has dimension
$q^k$. Write $R$ for the smallest possible redundancy over all subspace
codes, including degenerate and nonadditive codes.

## What changes

The [Lean examples](../../tests/PowerChecks.lean) check the following
whole-register budgets. The projective column is the sufficient
Gilbert–Varshamov cost from the [volume comparison](qudit-redundancy.md).
The last column gives a guaranteed number of logical registers.

| $q$ | $n$ | $t$ | Necessary | Projective | Shared checks | Logical |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1,000 | 1 | 12 | 23 | 12 | 988 |
| 2 | 1,000,000 | 1 | 22 | 43 | 22 | 999,978 |
| 2 | 1,024 | 2 | 23 | 42 | 32 | 992 |
| 2 | 1,024 | 3 | 33 | 60 | 42 | 982 |
| 3 | 729 | 2 | 16 | 29 | 20 | 709 |
| 2 | 65,535 | 3 | 51 | 97 | 96 | 65,439 |
| 2 | 1,000,001 | 3 | 62 | 120 | 83 | 999,918 |
| 2 | 1,048,576 | 16 | 302 | 574 | 482 | 1,048,094 |

For the binary two-error row, [norm-one triples](distance-five.md) now
reduce 32 checks to 26 and improve the asymptotic coefficient from 3
to the optimal 2. The first two shared costs are optimal. For the other rows the
necessary and sufficient columns leave a gap. Use the smaller of the
projective and shared costs at a specific length. The projective test
can win for short blocks or a large incomplete grid.

## A sharp single-error result

For $t=1$ the [single-error theorems](../../FTQCLean/Quantum/Code/Qudit/SingleError.lean)
give, for every $n>0$,

$$
 \lceil\log_q n\rceil+1\le R\le\lceil\log_q n\rceil+12.
$$

If $q^3\mid n$, $m\ge3$ and $n\le q^m$, then $R\le m+2$.
If also $1+(q^2-1)n>q^{m+1}$, then $R=\min(n,m+2)$ by
packing. In particular $R=m+2$ at $n=q^m$, with no restriction on
the parity of $m$. For example 729 qutrits store 721 logical qutrits
optimally. For each fixed $q$, `QCode.Redundancy.single_limit` proves
that $R/\log_q n\to1$ and $R$ divided by the projective budget tends
to $1/2$ along the full sequence of lengths.

## The construction

The starting points are the affine checks of D. Gottesman,
*Class of quantum error-correcting codes saturating the quantum
Hamming bound*, Phys. Rev. A 54, 1862 (1996), and the BCH
[Vandermonde power-sum argument](../../FTQCLean/Classical/Cyclic/HartmannTzeng.lean).
The library already treats the binary power-of-two family in
[GottesmanFamily](../../FTQCLean/Stabilizer/CodeFamilies/GottesmanFamily.lean).
Here the extension permits weighted, incomplete grids and higher
distances. The statements below are derived in the linked proofs.

1. Choose distinct site labels $x_i$ in an extension $L/\mathbb F_q$ of
   degree $m$, nonzero base-field weights $w_i$ and $\alpha$ outside
   $\mathbb F_q$. In [PowerChecks](../../FTQCLean/Quantum/Code/Qudit/PowerChecks.lean)
   the symplectic dual equations test the moments of the coefficients
   $\alpha w_i X_i-Z_i$ at the nodes $x_i$. The two scalar checks
   enforce the constant moment. Each further power costs at most
   $m$ checks. Vanishing of the moments of orders $0,\ldots,2t-1$
   forces both coordinates to vanish on any support of size at most
   $2t$, by Vandermonde and $\alpha\notin\mathbb F_q$.
2. When $r\ge2$ divides $m$, choose $\alpha$ in the degree-$r$
   subfield. Raising a moment to the power $q^r$ then preserves the
   coefficients. [PowerBudget](../../FTQCLean/Quantum/Code/Qudit/PowerBudget.lean)
   charges exactly $c_r=2t-1-\lfloor(2t-1)/q^r\rfloor$ positive
   powers for $t\ge1$, skipping multiples of $q^r$.
3. [Mixed differences](../../FTQCLean/ForMathlib/Algebra/DifferenceDegree.lean)
   give commutation on each grid separately. The power $x^j$ has
   additive degree at most the base-$q$ digit sum of $j$, since the
   Frobenius map is additive. The product of two affine checks has
   degree at most $2D$ if each paid digit sum is at most $D$.
   A grid with $d\ge2D+1$ free coordinates and zero-sum weights in
   each coordinate annihilates this product. [PowerGrid](../../FTQCLean/Quantum/Code/Qudit/PowerGrid.lean)
   allows any subset of the possible grid prefixes. The Vandermonde
   guarantee still applies to their union.
4. For one error take $d=3$ and $r=m$. Full grids have $q^3$ sites.
   Grids of side two with weights $1,-1$ have eight sites in any
   characteristic, so [padding](../../FTQCLean/Quantum/Code/Padding.lean)
   wastes at most seven sites. For higher radii take $r=2$, $m$ the
   smallest even integer at least $\lceil\log_q n\rceil$, and
   $d=2D+1$, where $D$ is the maximum digit sum over $0\le j<2t$.
   Use the complete $q^d$-site grids and put a separate code on the
   remaining $e=n\bmod q^d$ sites. The [parallel-encoder lemma](../../FTQCLean/Quantum/Code/Parallel.lean)
   covers general errors across both blocks. If $m<d$ the whole block
   is the remainder.

## Higher-radius scaling

Write $P(q,e,t)$ for the projective budget on the remainder. The
[split construction](../../FTQCLean/Quantum/Code/Qudit/SplitPower.lean)
proves $R\le S$ for the computable budget

$$
 S=2+c_2m+\min\{e,P(q,e,t)\}.
$$

For $n,t\ge1$, [PowerEstimate](../../FTQCLean/Quantum/Code/Qudit/PowerEstimate.lean)
bounds $S-c_2\log_q(n/t)$ between zero and
$t((4q+2)\log_q t+8q+18)$. The latter is independent of $n$.
[PowerScaling](../../FTQCLean/Quantum/Code/Qudit/PowerScaling.lean)
proves two limits for fixed $q$.

* For fixed $t\ge1$, $S/(t\log_q(n/t))\to c_2/t$.
  For $q=2$, $t=3$, the multiplier is $4/3$ compared with $2$
  for the projective estimate.
* If $t\to\infty$, $n/t\to\infty$ and
  $\log_q t/\log_q(n/t)\to0$, the same ratio tends to $2-2/q^2$
  and $S/P(q,n,t)\to1-1/q^2$. For qubits the latter is $3/4$.

These are exact-correction code budgets. The proofs do not establish
optimality at higher radius, efficient decoding, low check weight,
or a reduction in fault-tolerant circuit depth.
