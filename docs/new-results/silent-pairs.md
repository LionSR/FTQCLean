# When can a flag save checks?

A detector may reject a run, but must accept and correct it if
each block-round has at most one Pauli error. A **silent error**
is a wrong final logical correction on an accepted run. We bound
its unconditional probability. A rejected run requires a separate
response from the application. No free retry, restoration of an
unknown input, or conditional-on-acceptance guarantee is assumed.

## A million-site example

Use one million sites per block, one million block-rounds in total,
ideal syndrome increments, a local-stochastic rate of $10^{-10}$
per site per round, and a silent-error target of $1/2048$ for
the whole run. Both models allow arbitrary joint processing
of the syndrome history. The noise can be correlated across
sites, blocks and rounds.

| Promise | Independent checks per block | Payload per block |
| --- | ---: | ---: |
| May flag, must correct every single per stage | **Exactly 24** | **999,976** |
| Must return an answer every run | 42 to 46 | 999,954 to 999,958 |

The same flagged decoder bounds the probability of **either**
a rejection **or** a wrong answer by $1/200$. This is the cost of
weakening the promise. The comparison saves at least 18 checks
(over 42% of the check count).

[FT/Memory/FailurePrice/SilentMillion.lean](../../FTQCLean/FT/Memory/FailurePrice/SilentMillion.lean)
proves the existence of the code, a basis of checks and a joint
decision rule (`Million.achieve`), optimality even for redundant
measurements (`Million.necessary`) and the converse for mandatory
answers (`Million.always_answer`). The [two-error construction](distance-five.md)
proves the matching upper estimate of 46 checks. These are space bounds. The
check weights, classical processing time and noisy measurement
circuits are outside this model.

## The full tradeoff

Call an unordered pair of sites vulnerable if some labeling of
that double error is indistinguishable from a mandatory correction
in a different logical coset. Write $R(n,b)$ for the minimum
stabilizer rank on $n$ sites allowing at most $b$ vulnerable
pairs. [Stabilizer/CheckCost/SilentPairs/Rank.lean](../../FTQCLean/Stabilizer/CheckCost/SilentPairs/Rank.lean)
proves attainment, monotonicity and both endpoints. With no
vulnerable pairs one pays exactly for distance four. With all
pairs allowed one pays for distance three.

For $0\le u\le1$, the new leading coefficient is
$$
\lim_{n\to\infty}\frac{R(n,\lfloor n^{1+u}\rfloor)}{\log_2 n}
=u+\frac{1-u}{H_2(1/3)}.
$$
Here $H_2$ is binary entropy in bits. The coefficient decreases
strictly from about 1.089 to 1. The same formula holds for any
budget for which $\log q/\log n\to u$, with
$q=\min(n,1+2b/n)$. See
[SilentScaling.lean](../../FTQCLean/Stabilizer/CheckCost/SilentPairs/Scaling.lean).

For finite sizes put $A=H_2(1/3)\ln2$, $g=1-A/\ln2$,
$L=\ln(n/q)$ and $P=4\ln2/\sqrt3$. For every $n\ge1$,
$$
0\le A R(n,b)-(\ln n-g\ln q)
\le P\sqrt{L/A}+\ln(L+1)+48.
$$
The error depends on the effective number of groups.
When $q$ is a fixed fraction of $n$ it stays bounded.
The two sides are in
[Stabilizer/CheckCost/SilentPairs/Converse.lean](../../FTQCLean/Stabilizer/CheckCost/SilentPairs/Converse.lean)
and [Stabilizer/CheckCost/SilentPairs/Sizing.lean](../../FTQCLean/Stabilizer/CheckCost/SilentPairs/Sizing.lean).

### Finite results at a million sites

| Allowed number of vulnerable pairs $b$ | Certified optimum or interval |
| ---: | ---: |
| 0 | 25 to 32 |
| 127,500,000 | 24 to 28 |
| 31,249,500,000 to 200,601,778,130 | **24** |
| 249,999,500,000 to 433,620,000,322 | **23** |
| 499,999,500,000 (all) | **22** |

See [SilentMillion.lean](../../FTQCLean/Stabilizer/CheckCost/SilentPairs/Million.lean)
and [the distance-four estimates](distance-four.md).
These intervals are sufficient for the displayed optima. We
have not located all transitions. For a general block the new
converses include the following integer tests with payload $k$
and rank $r$.
$$
(3k)^{53}\le 2^{45r}(6k+18b)^4,\qquad
12k^2\le k(2^r+8)+18b .
$$

## From pair counts to whole-run probabilities

For a mandatory radius $t$, a support $U$ forces a possible silent
failure precisely if there is a set $V$ of at most $t$ sites with
$U\cup V$ an uncorrectable erasure. Every valid detector must
accept the offending syndrome. One bounded-distance detector
attains the lower bound simultaneously for every support.
Mandatory correction through $t$ and safe detection or correction
through $s\ge t$ are equivalent to distance at least $s+t+1$.
See [FT/Memory/FailurePrice/Flagged.lean](../../FTQCLean/FT/Memory/FailurePrice/Flagged.lean).

Let $\mathcal M_t$ be the inclusion-minimal forced supports.
For $m>0$ block-rounds, target $\epsilon<1$ and $(n-1)p\le1$,
the exact minimax criterion is
$$
d\ge2t+1,\qquad m\sum_{U\in\mathcal M_t}p^{|U|}\le\epsilon .
$$
[FT/Memory/FailurePrice/SilentRun.lean](../../FTQCLean/FT/Memory/FailurePrice/SilentRun.lean)
proves this for arbitrary joint acceptance and recovery, even
when errors may cancel between stages of a block. The converse
tests a single active stage, then uses the local-stochastic
direct-sum law. The forward direction can reuse one detector.

For $t=1$, the leading contribution is exactly $mbp^2$ if the
code has $b$ vulnerable pairs. It suffices to add
$m\binom n3 p^3$ for all higher layers. Rejections and wrong
answers together cost at most $m\binom n2 p^2$. These bounds in
[FT/Memory/FailurePrice/SilentRisk.lean](../../FTQCLean/FT/Memory/FailurePrice/SilentRisk.lean)
give the numerical comparison above.

Even with a varying physical rate $p>0$, the same leading
coefficient $u+(1-u)/H_2(1/3)$ applies to the optimum at
per-stage silent targets between $n^{1+u}p^2$ and a fixed
positive multiple of this amount, below one, when
$n^2p\le n^u$. See
[FT/Memory/FailurePrice/SilentScaling.lean](../../FTQCLean/FT/Memory/FailurePrice/SilentScaling.lean).
If an answer is mandatory, $n\ge64$, $0<np\le1$
and $\epsilon\le mn^2p^2/16$ with $0\le\epsilon<1$,
[FT/Memory/MandatoryAnswer/PowerPacking.lean](../../FTQCLean/FT/Memory/MandatoryAnswer/PowerPacking.lean)
gives $2^r\ge n^2$. The [flag ratio](../../FTQCLean/FT/Memory/FailurePrice/FlagRatio.lean)
therefore tends to $(u+(1-u)/H_2(1/3))/2$ throughout $0\le u<1$,
using the matching upper bound in [distance five](distance-five.md).

## How the codes and converses work

* **Construction.** Label the groups by a binary tri-colored
  matching and their local addresses by three permutations
  satisfying $x_i+y_i=z_i$. Two common bits distinguish Pauli
  types. Every collision stays in one group. An address space
  of size $M$ gives at most $n(M-1)/2$ vulnerable pairs. Using
  complete eight-site boxes certifies commutation. The balanced
  version charges for occupied addresses to within four sites
  per group and allows odd address lengths. See
  [TaggedBlocks.lean](../../FTQCLean/Stabilizer/CheckCost/SilentPairs/TaggedBlocks.lean)
  and [Stabilizer/CheckCost/SilentPairs/Grid.lean](../../FTQCLean/Stabilizer/CheckCost/SilentPairs/Grid.lean).
* **Counting converse.** Restrict to $k$ free sites, so no
  nonzero stabilizer is supported there. Rotate the three
  Pauli labels to obtain $3k$ disjoint additive triangles with
  at most $6k+18b$ mixed and diagonal solutions in total.
  The binary Fox–Lovász bound yields
  $(1+g)\ln(3k)\le Ar+g\ln(6k+18b)$.
  [Stabilizer/CheckCost/SilentPairs/Bound.lean](../../FTQCLean/Stabilizer/CheckCost/SilentPairs/Bound.lean)
  makes this precise for arbitrary stabilizers.
* **Dense converse.** Fix a first site. The nine label sums
  per safe partner are distinct even across partners. All
  lie outside the mandatory single-error syndromes. Counting
  these slots proves the second integer test. See
  [Stabilizer/CheckCost/SilentPairs/Packing.lean](../../FTQCLean/Stabilizer/CheckCost/SilentPairs/Packing.lean).

The additive input is the binary case of Fox and Lovász,
[*A tight bound for Green's arithmetic triangle removal lemma in vector spaces*](https://arxiv.org/abs/1606.01230),
Theorem 3. With $N=2^r$, $a$ disjoint triangles force at least
$(a/N)^{1+1/g}N^2$ solutions.
[TriangleCounting.lean](../../FTQCLean/Binary/Tricolor/TriangleCounting.lean)
uses an extremal sublist, a linear projection, the tri-colored
bound on its residual fibers, and tensor powers. The sharp
exponent has no prefactor. [TriangleRemoval.lean](../../FTQCLean/Binary/Tricolor/TriangleRemoval.lean)
also derives the binary removal implication of Theorem 1. The
new applications above use only characteristic two.
