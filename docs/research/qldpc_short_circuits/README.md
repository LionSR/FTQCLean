# Unfinished idea for decoding with short stabilizers

**Unproved.** This archive preserves a follow-up excluded from
[PR #304](https://github.com/LionSR/FTQCLean/pull/304). The first patch
contains a Lean fragment that **does not compile**. Its opening paragraph
describes the intended result too strongly. No improved threshold or
decay rate has been established by this work.

## Question and assumptions

Consider one CSS sector with ideal syndrome $H1_E$, binary checks of
weight at most $b+1$ for $b\ge 2$, and a minimum-weight correction $C$
with the fixed colexicographic tie-break of
[BinarySearch](../../../FTQCLean/FT/Decoding/BinarySearch.lean).
Assume $\Pr[J\subseteq E]\le p^{|J|}$ for every set $J$. There is no
independence assumption. A logical error has a witness inside
$E\mathbin{\triangle}C$ that is a circuit, meaning a minimal nonempty
kernel support. The relevant circuits have size at least the protected
distance $d$.

The row-counting bound in
[CircuitPacking](../../../FTQCLean/FT/Decoding/CircuitPacking.lean)
uses $B=2b\sqrt{p(1-p)}$ as the exponential base for $0\le p\le 1/2$
and $B\le 1$. At $B=1$ the [critical decoding result](../qldpc_critical_decoding.md)
gives a cube-root exponent for a single protected bit in the uniform
binary problem. Could a **short stabilizer cover** restore exponential
decay in $d$ at that point for a restricted class of CSS codes?

The proposed extra hypothesis is that every site of a relevant witness
belongs to a zero-syndrome stabilizer support of size at most $w$.
The intended counting argument also needs a uniform bound on overlap.
One possible formulation limits the union of covering supports through
any one site to at most $m$ sites. Whether this gives the needed
accounting is open. A sparse detector alone does not supply this
hypothesis.

## Argument recorded before work stopped

1. Grow a prefix $U$ by adding a fresh site in a row odd on $U$.
   There are at most $b$ choices. This uses the irreducible-error
   enumeration of [Dumer, Kovalev and Pryadko, Lemma 4 and Eqs. (11)–(12)](https://arxiv.org/abs/1412.6172).
2. Suppose an odd row meets a short circuit $S$ disjoint from $U$.
   Consider two extensions $U\cup A$ and $U\cup A'$ with disjoint parts
   in $S$. Start by adding one site of the row to the first part. While
   $A\cup A'$ is a nonempty proper subset of $S$, minimality gives a row
   odd on that union. The two extensions disagree on that row, and the
   remaining part of $S$ meets it. The proposed step adds a remaining
   site to the odd extension. The goal is a partition of $S$ between
   the two searches.
3. For a completed partition let $T$ be the less preferred side.
   If $T\subseteq C$, flipping $S$ would improve the correction.
   Consequently a residual witness containing $T$ should require
   $E\cap T\ne\varnothing$. The fragment attempts the local comparison
   and the extension step. It has no global counting argument.
4. To charge that constraint under correlated faults, the proposed
   weight on a fresh $T$ was
   $$
   (1+y)^{|E\cap T|}-\mathbf{1}_{E\cap T=\varnothing},
     \qquad y=(1-2p)/p.
   $$
   For $0<p\le 1/3$ the intended subset coefficients
   $y^{|J|}-(-1)^{|J|}$ are nonnegative. The candidate reduction
   relative to the unconstrained tilted cost is a factor
   $1-2^{-|T|}$. The idea was to use the unused-site moment estimate in
   [CriticalTilt](../../../FTQCLean/FT/Decoding/CriticalTilt.lean)
   for successive disjoint sets.

The tentative target was to replace $B$ by $B/z$ in the rooted bound,
with $z>1$ and $z^m\le 1+1/(2(2b)^w)$. This is a conjectured scale
for the missing estimate. Even the existence of a uniform gain by
this argument is unproved.

**Main gap.** A single local comparison does not control the sum over
all large witnesses. The argument still needs a weighted branching
bound that accounts for all other children, overlapping short circuits
and repeated visits. It must justify how often a fresh comparison is
available and how to preserve the moment inequalities through the
search. The CSS specialization and any resulting change in the
exponential base remain open. No running-time guarantee was derived.

## Recovered files

* [Short-circuit fragment and diagnostics](short-circuits.patch).
  The source is preserved byte for byte from the working tree based on
  [b4839b346](https://github.com/LionSR/FTQCLean/commit/b4839b34655658497a61e29bd5a98a6c3cc073c6).
  At line 71 the attempted unfolding of the odd-row predicate failed.
  Lean also reported an unclosed namespace at end of file. These are
  the recorded diagnostics, with no claim that they exhaust the issues.
* [Two standalone decoder checks](decoder-checks.patch). Each enumerates
  all 512 binary three-by-three matrices and all eight words. The first
  checks minimum weight, the tie-break and query and call counts. The
  second checks consistency, candidate selection and bit separation for
  three small barrier settings. Those settings exercise the implementation
  outside the analytic scaling regime. Neither check tests the conjecture.

The patches only create files under the scratch directory if applied.
The two checks are separate programs with overlapping names. The
archive adds no Lean imports. Only patch extraction and byte comparison
were repeated during recovery.

Earlier working drafts are superseded by
[LocalChannelRecovery](../../../FTQCLean/FT/Decoding/LocalChannelRecovery.lean),
[LocationClusters](../../../FTQCLean/FT/Decoding/LocationClusters.lean)
and [QuietQueries](../../../FTQCLean/FT/Decoding/QuietQueries.lean).

OpenAI Codex (GPT-6) wrote the original scratch work and prepared this
archive. No priority claim is intended.
