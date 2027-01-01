# The price of distance four

Let $r_4(n)$ be the minimum rank of a binary stabilizer on $n$
sites with distance at least four. A code of this distance can
correct one unknown error and detect a double by declining to
give an ambiguous correction. It can correct any three known
erasures. Correcting every unknown double needs distance five.
We count independent checks, with no claim of low circuit depth.

[RankOptimum.lean](../../FTQCLean/Stabilizer/CheckCost/Redundancy/RankOptimum.lean)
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
[TaggedTriples.lean](../../FTQCLean/Stabilizer/CheckCost/DistanceFour/TaggedTriples.lean).

The remaining issue is commutation. Take the product of three
matchings of even sizes. Pair indices within each factor and keep
any number of complete $2\times2\times2$ boxes. Any two check
coordinates ignore one of the three axes, hence their local
symplectic contributions cancel. Only one pair of tag bits is
needed for the whole product.
[TripleBoxes.lean](../../FTQCLean/Stabilizer/CheckCost/DistanceFour/TripleBoxes.lean)
proves the construction for the Pauli stabilizer itself.

[Binary/Tricolor/Tables.lean](../../FTQCLean/Binary/Tricolor/Tables.lean)
certifies sizes 2, 6 and 16 in 2, 4 and 6 bits by integer masks.
For $t\ge3$, every multiple of eight up to $16^t$ needs at most
$6t+2$ checks. This gives **1.5 checks per address bit** on the
power family. For $n\le 2^b$, $b\ge9$, the uniform upper bound is
$2r_4(n)\le 3b+7+2(n\bmod8)$, including padding by fixed qubits.
See [Stabilizer/CheckCost/DistanceFour/Space.lean](../../FTQCLean/Stabilizer/CheckCost/DistanceFour/Space.lean).

### Converse

Write $r=r_4(n)$, $V(r,a)=\sum_{0\le j<a}\binom rj$. For any
three cutoffs with $a+b+c>r$,

$$3n\le\max\{9r,V(r,a)+V(r,b)+V(r,c)\}.$$

The stronger $3n$ in place of $n$ uses **all six permutations** of
the Pauli labels at each site. The additive incidence tensor on
the columns of a pure code is the sum over sites of binary
three-dimensional determinants. Its slice rank is $3n$. The proof
in [AlternatingTriples.lean](../../FTQCLean/Binary/Tricolor/AlternatingTriples.lean)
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
and [Stabilizer/CheckCost/DistanceFour/Volume.lean](../../FTQCLean/Stabilizer/CheckCost/DistanceFour/Volume.lean).

For a closed form, set $A=H(1/3)=\ln3-\tfrac23\ln2$. Then

$$n^3 4^r\le 27^r,\qquad n\sqrt{r+1}\le 2e^{Ar}.$$

Consequently $Ar\ge\ln n+\tfrac12\ln\ln n-\ln2-\tfrac12\ln A$
for $n>1$. The proof in
[Stabilizer/CheckCost/DistanceFour/Log.lean](../../FTQCLean/Stabilizer/CheckCost/DistanceFour/Log.lean)
uses an exact binomial recurrence. The log-log correction is
one-sided. No claim of a matching second-order term is made.
## The exact leading price

Let $L=\ln n$ and $B=4\ln 2/\sqrt 3$. For all $n>1$,

$$L+\tfrac12\ln L-\ln2-\tfrac12\ln A
 \ \le\ A r_4(n)\ \le\
 L+B\sqrt{L/A}+\ln(L+1)+40.$$

In particular

$$\lim_{n\to\infty}\frac{r_4(n)}{\log_2 n}
 = \frac{\ln 2}{A}=\frac{1}{H_2(1/3)}=1.0889736868\ldots.$$

[Stabilizer/CheckCost/DistanceFour/Scaling.lean](../../FTQCLean/Stabilizer/CheckCost/DistanceFour/Scaling.lean)
proves the finite band and the limit. The upper bound here uses
a large combinatorial matching, whereas the smaller explicit
tables give the better finite examples above.

### Large matchings

In $3q$ bits, take two disjoint $q$-sets and their union. Each
of the three parts has $V=\binom{3q}q$ vertices of degree
$D=\binom{2q}q$. Hash both sets by subset sums in the cyclic group
of size $6D$. An averaging argument isolates at least half the
edges from all their neighbors. Choose two offsets to align the
two labels on a progression-free set in the lower half of the
group. The absence of progressions forces every mixed additive
triple of the resulting binary columns to have three equal
labels. Isolation forces it to be a single edge.

This proves the finite inequality
$V\,\mathrm{rothNumberNat}(3D)\le72Dm$ for some matching size $m$.
The result is `F2.Tricolor.from_roth` in
[Binary/Tricolor/Behrend.lean](../../FTQCLean/Binary/Tricolor/Behrend.lean).
[BehrendLog.lean](../../FTQCLean/ForMathlib/Combinatorics/BehrendLog.lean)
gives a tuned estimate from Mathlib's sphere construction. For
$u=3q$, [Binary/Tricolor/Capacity.lean](../../FTQCLean/Binary/Tricolor/Capacity.lean)
now gives

$$\ln m\ge Au-B\sqrt{u}-\ln(u+1)-11.$$

[Binary/Tricolor/Sizing.lean](../../FTQCLean/Binary/Tricolor/Sizing.lean)
inverts this estimate and handles the integer rounding.
Any size-$m$ matching in $u$ bits gives all multiples of eight
up to $8m$ at rank at most $u+8$. Padding the remainder establishes
the upper bound on the optimum.

The binary matching exponent goes back to Fu and Kleinberg,
*Improved lower bounds for testing triangle-freeness in Boolean
functions via fast matrix multiplication*. The proof here adapts
[Kleinberg, Sawin and Speyer](https://arxiv.org/abs/1607.00047),
Lemmas 8–12 and Theorems 2 and 13. In their final modulus
estimate, using the exact binary degree in place of the number
of vertices improves the displayed square-root coefficient from
$2\sqrt{2\ln 2\, A}$ to $4\ln 2/\sqrt 3$. The optimal
second-order term for these matchings remains open here.
