# The price of distance four

Let $r_4(n)$ be the minimum rank of a binary stabilizer on $n$
sites with distance at least four. A code of this distance can
correct one unknown error and detect a double by declining to
give an ambiguous correction. It can correct any three known
erasures. Correcting every unknown double needs distance five.
We count independent checks, with no claim of low circuit depth.

[RankOptimum.lean](../../FTQCLean/Stabilizer/RankOptimum.lean)
proves attainment and the exact relation to payload. An
$[[n,k,\ge d]]$ stabilizer exists iff `leastRank n d + k ≤ n`.

## Finite budgets

| Physical sites | Checks required by one-error packing alone | New distance-four lower bound | Constructed upper bound |
| ---: | ---: | ---: | ---: |
| 1,000 | 12 | 14 | 18 |
| 1,000,000 | 22 | 25 | 32 |
| 1,000,000,000,000 | 42 | 47 | 62 |

[DistanceFour.lean](../../tests/DistanceFour.lean) checks both
sides and the existence of a code with 999,968 logical qubits
at a million sites. The lower bound includes all degeneracies.
The exact optimum inside each interval remains open.

### Construction

Use a binary tri-colored matching of $m$ triples in $s$ bits,
meaning $x_i+y_j=z_k$ iff $i=j=k$. Give each site the columns
$(10,x_i)$ and $(01,y_i)$, so their sum is $(11,z_i)$.
Every dependence on at most three distinct sites is ruled
out by the tags and the matching. See
[TaggedTriples.lean](../../FTQCLean/Stabilizer/TaggedTriples.lean).

The remaining issue is commutation. Take the product of three
matchings of even sizes. Pair indices within each factor and keep
any number of complete $2\times2\times2$ boxes. Any two check
coordinates ignore one of the three axes, hence their local
symplectic contributions cancel. Only one pair of tag bits is
needed for the whole product.
[TripleBoxes.lean](../../FTQCLean/Stabilizer/TripleBoxes.lean)
proves the construction for the Pauli stabilizer itself.

[TricolorTables.lean](../../FTQCLean/Binary/TricolorTables.lean)
certifies sizes 2, 6 and 16 in 2, 4 and 6 bits by integer masks.
For $t\ge3$, every multiple of eight up to $16^t$ needs at most
$6t+2$ checks. This gives **1.5 checks per address bit** on the
power family. For $n\le 2^b$, $b\ge9$, the uniform upper bound is
$2r_4(n)\le 3b+7+2(n\bmod8)$, including padding by fixed qubits.
See [DistanceFourSpace.lean](../../FTQCLean/Stabilizer/DistanceFourSpace.lean).

### Converse

Write $r=r_4(n)$, $V(r,a)=\sum_{0\le j<a}\binom rj$. For any
three cutoffs with $a+b+c>r$,

$$3n\le\max\{9r,V(r,a)+V(r,b)+V(r,c)\}.$$

The stronger $3n$ in place of $n$ uses **all six permutations** of
the Pauli labels at each site. The additive incidence tensor on
the columns of a pure code is the sum over sites of binary
three-dimensional determinants. Its slice rank is $3n$. The proof
in [AlternatingTriples.lean](../../FTQCLean/Binary/AlternatingTriples.lean)
shortens two of the three spaces in forward site order and the
other in reverse. The local dimensions telescope.

The opposite inequality follows by expanding the incidence
polynomial on the binary cube. This uses the polynomial method
of [Blasiak et al.](https://arxiv.org/abs/1605.06702), Lemma 4.7,
Proposition 4.8 and Theorem 4.14. The determinant variant and
its distance-four application are new results in this library.
To handle degeneracy, remove the support of a nonzero dual
word of weight at most three. This deletes at least one check.
The punctured checks need not commute. The proof works for
arbitrary check spaces satisfying the distance test.
See [PureTransfer.lean](../../FTQCLean/Symplectic/PureTransfer.lean)
and [DistanceFourVolume.lean](../../FTQCLean/Stabilizer/DistanceFourVolume.lean).

For a closed form, set $A=H(1/3)=\ln3-\tfrac23\ln2$. Then

$$n^3 4^r\le 27^r,\qquad n\sqrt{r+1}\le 2e^{Ar}.$$

Consequently $Ar\ge\ln n+\tfrac12\ln\ln n-\ln2-\tfrac12\ln A$
for $n>1$. The proof in
[DistanceFourLog.lean](../../FTQCLean/Stabilizer/DistanceFourLog.lean)
uses an exact binomial recurrence. The log-log correction is
one-sided. No claim of a matching second-order term is made.
