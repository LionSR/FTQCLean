# Two checks per address bit for two arbitrary qubit errors

Let $R(n)$ be the least number of redundant qubits in a code on $n$
physical qubits correcting **any two** Pauli errors. Logical dimensions
are whole powers of two. Let $S(n)$ be the least stabilizer rank with
the same guarantee. Write $s=\lceil\log_2 n\rceil$.

For **every** $n\ge8192$,
$$
2s+1\ \le\ R(n)\ \le\ S(n)\ \le\ 2s+7.
$$
The last term drops to $2s+6$ at even length and to $2s+4$ if also
$s$ is odd. Both optima divided by $\log_2 n$ tend to **2**.
For $n=2^s$ and $s\ge8$ the sharper interval is
$$
2s+3\ \le\ R(2^s)\ \le\ S(2^s)\ \le\
2s+4+2((s+1)\bmod 2).
$$
For odd $s$ this leaves just **one** check between the converse
and the construction.

## What this saves

The [checked examples](../../tests/DistanceFive.lean) give whole-qubit
budgets. The first two sufficient columns are the projective
Gilbert–Varshamov and [split power-check](power-checks.md) certificates
at the same length. The last two columns use the circle construction.

| Physical | Necessary | Projective | Split | Circle | Logical guaranteed |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 256 | 19 | 34 | 26 | 22 | 234 |
| 512 | 21 | 38 | 32 | 22 | 490 |
| 1,024 | 23 | 42 | 32 | 26 | 998 |
| 2,048 | 25 | 46 | 38 | 26 | 2,022 |
| 8,192 | 29 | 54 | 44 | 30 | 8,162 |
| 500,000 | 41 | 78 | 62 | 42 | 499,958 |
| 1,000,000 | 43 | 82 | 62 | 46 | 999,954 |
| 1,000,001 | 43 | 82 | 63 | 47 | 999,954 |
| 1,000,000,000,000 | 82 | 162 | 122 | 86 | 999,999,999,914 |

At fixed radius two the optimal price divided by the projective
budget tends to $1/2$. Dividing by the split budget gives $2/3$.
The lower bound allows degeneracy and nonadditive subspaces.
These are redundancy bounds. They do not price the circuit for
measuring a high-weight Pauli operator.

## Why the construction works

1. **Count all two-error patterns.** The quantum Hamming ball has
   $1+3n+9\binom n2\ge4n^2$ elements. Its rounded binary logarithm
   is $2s+3$ at $n=2^s$, $s\ge4$. This packing bound follows from
   the library's unrestricted quantum Hamming theorem. The
   one-dimensional exception is handled by the optimization over
   feasible logical dimensions.
2. **Use the norm-one circle.** In the field with $2^{2m}$ elements,
   take $x^{2^m+1}=1$. A nonzero sum $z=x+y$ fixes the product,
   since $z^{2^m}xy=z$. This fixes the unordered pair. For odd
   $m$ the circle is a union of $(2^m+1)/3$ triples
   $(x,\omega x,\omega^2 x)$, one per candidate qubit. Each third
   column is the sum of its siblings. Hence a sum on distinct
   sites cannot look like a singleton, or like a different pair.
3. **Make the Pauli checks commute.** In quaternary coordinates
   each site contributes $m^2$ binary entries, from pairing the
   first $m$ rows with the last $m$. Their vanishing implies the
   other commutators vanish too. Select precisely the requested
   number of sites with all these sums zero. This costs candidate
   sites but no extra check rows.
4. **Two ways to choose the length.** For $d$ constraints and
   a power of two $L>d$, $L+d$ candidates suffice for an $L$-site
   zero sum. Chevalley–Warning applies to the linear conditions and
   elementary symmetric polynomials of degrees $1,2,4,\ldots,L/2$.
   By Lucas' theorem these force a multiple of $L$. The only
   positive possibility is $L$. Reuse the spare positions for any
   multiple of $L$.
5. **Fill the gaps between powers.** Given $5h$ candidates with
   $h\ge20(\lfloor d/2\rfloor+1)$, select $2h$ of them. The
   one-sided Krawtchouk bound
   $K_{2h}(0)+2^d K_{2h}(j)\ge0$ in length $5h$ forces a positive
   MacWilliams coefficient at that weight. It follows from
   geometric decay while the recurrence is positive, contraction
   of a quadratic form up to the middle, and reflection. Combining
   both methods costs at most $33d+60$ extra sites for a large
   even target. For odd length append one fixed qubit.

The classical Sidon property is reviewed in Czerwinski and Pott,
[*On large Sidon sets*](https://arxiv.org/abs/2411.12911), p. 2,
including references [17, 18]. The analogous **classical**
quaternary redundancy exponent $c(4,5)=2$ appears in Yekhanin and
Dumer, [Section II](https://arxiv.org/abs/cs/0406039). The proofs here
establish commutation, the binary stabilizer and the finite-length
costs directly. No classical existence theorem or conjectural
quantum-code table is assumed.

## Applying this to a noisy memory

With ideal syndrome increments, allow arbitrary local-stochastic
Pauli faults at site rate $p$, including correlations across
$m$ block-rounds. Put $\delta=\epsilon/m$ for total risk
$0\le\epsilon<1$. If
$$
0<np\le1,\qquad \binom n3p^3\le\delta\le n^2p^2/16,
$$
the **optimal** independent-check count with a mandatory answer is
$2\log_2 n+O(1)$. This remains true when a decoder may sacrifice
some pairs. The converse counts successfully decoded pairs on a set
of free sites. The construction corrects all pairs.

At $n=m=10^6$, $p=10^{-10}$ and $\epsilon=1/2048$ the optimum is
between 42 and 46. The lower endpoint here is weaker than 43 for
correcting every pair because the promises differ. With a rejection
option the exact answer is 24. In the [flagged model](silent-pairs.md),
for $0\le u<1$, $n^2p\le n^u$ and
$n^{1+u}p^2\le\delta\le c n^{1+u}p^2$ for fixed $c$, the ratio of
the optimum with flags to the optimum without tends to
$$
\frac12\left(u+\frac{1-u}{H_2(1/3)}\right).
$$

## Lean entry points

* [Norm-one triples](../../FTQCLean/Binary/NormOneSidon.lean) and
  [the exact check criterion](../../FTQCLean/Stabilizer/CheckCost/DistanceFour/CheckSidon.lean).
* [Power-of-two selection](../../FTQCLean/Binary/Tricolor/PowerSelection.lean),
  [shell estimate](../../FTQCLean/Quantum/Code/Enumerators/EvenShell.lean),
  [MacWilliams selection](../../FTQCLean/Quantum/Code/Enumerators/EvenSelection.lean)
  and [additive overhead](../../FTQCLean/Quantum/Code/Enumerators/ThinSelection.lean).
* [Quaternary shortening](../../FTQCLean/Stabilizer/CheckCost/DistanceFour/SidonQuaternary.lean)
  and [finite stabilizer bounds](../../FTQCLean/Stabilizer/CheckCost/DistanceFour/DistanceFiveSpace.lean).
* [Subspace bounds](../../FTQCLean/Quantum/Code/Qudit/TwoErrors.lean)
  and [both limits and ratios](../../FTQCLean/Quantum/Code/Qudit/TwoErrorScaling.lean).
* [Operational minimum](../../FTQCLean/FT/Memory/MandatoryAnswer/AnswerRank.lean),
  [mandatory-answer scaling](../../FTQCLean/FT/Memory/MandatoryAnswer/AnswerScaling.lean),
  [flag ratio](../../FTQCLean/FT/Memory/FailurePrice/FlagRatio.lean) and
  [million-site comparison](../../FTQCLean/FT/Memory/MandatoryAnswer/AnswerMillion.lean).

The constructions are existence proofs. They do not emit a list of
a million sites, an efficient decoder or a fault-tolerant measurement
schedule. The finite open intervals above are genuine gaps.
