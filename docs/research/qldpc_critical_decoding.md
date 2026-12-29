# Decoding at critical row width

Let $H$ be a binary parity-check matrix with row weight at most $b+1$,
where $b\ge2$. For $0<p\le1/2$, suppose the physical errors obey

$$
  \Pr[T\subseteq E]\le p^{|T|}\quad\text{for all }T,
  \qquad B=2b\sqrt{p(1-p)}\le1.
$$

At **equality** the [optimal uniform exponential base](qldpc_syndrome_packing.md#the-sharp-uniform-exponential-base)
for a specified bit is one. Nevertheless a decoder can make the
error vanish, even faster than every inverse polynomial in distance.
The change is to test the occupancies of several prefixes of a
potentially ambiguous set.

## Upper bound at and below the transition

Let $L_{\mathrm{obs}}$ be any binary observable matrix supported on
a set $I$. Assume $H f=0$, $L_{\mathrm{obs}} f\ne0$ imply $|f|\ge d$.
There are no degree conditions on columns of $H$ or rows of
$L_{\mathrm{obs}}$. For integers $h,k\ge0$, $L>0$ with
$64h^2\le L$ and $1+2kL\le d$, one deterministic, syndrome-consistent
decoder works simultaneously for every local stochastic law above.
Its residual changes an observable with probability at most

$$
 \frac{|I|}{b}\left(48 b^{-h}+(15/16)^k\right).
$$

Taking $k=11h$ and $L=64h^2$ for $h\ge1$ gives

$$
   \Pr[\text{failure}]\le\frac{49|I|}{b}\,2^{-h}
   \quad\text{if } d\ge1+1408 h^3.
$$

For any fixed power $r$, $|I|\le d^r$ thus suffices for vanishing
joint error. We can also predict the register with the same bound
using only the checks selected by the [local search](qldpc_local_search.md)
to depth $2kL$ on each site of $I$. That estimate uses at most
$|I|\sum_{j<2kL} b^j$ probes and only ensures the correct observable
values. A full correction uses the full syndrome. The reference solver
enumerates words. Neither this time cost nor the probe count at
depth proportional to distance is a general efficient decoder.
For $B<1$ the [minimum-weight estimate](qldpc_syndrome_packing.md)
can be much stronger.

In Lean see `SyndromePacking.Critical.failProb`, `consistent`,
`signs_error`, `cube_penalty`, `cube_length` and `eventually_small` in
[`CriticalDecoding.lean`](../../FTQCLean/FT/Decoding/CriticalDecoding.lean).
For a single protected bit choose the corresponding coordinate
projection. For CSS phase correction use the $X$-check matrix and
a full set of logical $X$ signs. The assumption then uses the
$Z$ distance. Small stabilizer supports cause no loss in the bound.
The estimates assume ideal check results.

## Decoder

Start at each $i\in I$ with $U=\{i\}$. Take a nonzero row of
$H1_U$ by a fixed rule. Extend $U$ by one fresh site of that row in
all possible ways. Each step branches at most $b$ times. Stop a
branch if no such extension is available. Group steps into blocks of
length $L$. For a proposed solution $E$, examine the walk
$2|U\cap E|-|U|$ at block boundaries.

* With no remaining pairs flag $E$ if the current walk is nonnegative.
* With pairs left, flag if the walk reaches $h$ at the start, middle
  or end of the next pair. Also flag if the next blocks $A,B$ have
  fault counts differing by at most $2h$ and the recursive test flags
  after the pair.

Any branch can raise a flag. Return any unflagged syndrome solution,
falling back to a consistent decoder when none exists.

If two solutions disagree on an observable, their symmetric difference
contains a minimal nonempty kernel support $C$ changing that observable.
It contains some $i\in I$ and has size at least $d$. Until $C$ is
exhausted, any nonempty partial subset of it has an odd row. Since $C$
itself has even row parities there is a fresh site in that same row
inside $C$. Thus a branch stays inside $C$ for all $2k$ blocks.
On that branch the two walks are negatives of each other. If neither
reaches $h$, their block boundary heights have absolute value less
than $h$. The fault counts in adjacent equal-length blocks then differ
by at most $2h$. The last weak-majority test flags one solution.
This proves that all unflagged solutions agree. It suffices to bound
the probability of flagging the true error.

## A strict loss for balanced blocks under correlated faults

Use $u=\sqrt{(1-p)/p}$ and $y=u^2-1$. The prefix score is
$W(U,E)=(1+y)^{|U\cap E|}/u^{|U|}$. Its expected value is at most
$((1+py)/u)^{|U|}\le b^{-|U|}$. Hence crossing the upper barrier
costs an extra $u^{-h}\le b^{-h}$ by Markov's inequality. At $B=1$
this argument by itself gives no decay for a terminal majority, since
the factor $b^{-|U|}$ pays exactly for the possible branches.

Here is the additional estimate, in
[`CriticalTilt.lean`](../../FTQCLean/FT/Decoding/CriticalTilt.lean).
Fix disjoint fresh blocks $A,B$ of size $L$ and put $S=A\cup B$.
Choose a complex number $z$ of norm one with real part $1-1/L$.
Use phases $z_i=z$ on $A$ and $\bar z$ on $B$. In the expansion over
subsets $T\subseteq E\cap S$, multiply the coefficient $y^{|T|}$
by $1+\Re\prod_{i\in T} z_i$. This weight is nonnegative. Summing
the expansion gives

$$
  (1+y)^{|E\cap S|}
  \left[1+\Re\prod_{i\in E\cap S}(1-s+s z_i)\right],
  \qquad s=\frac{y}{1+y}.
$$

The local stochastic upper bound replaces $y$ by $py$ and $E\cap S$
by $S$, so $s$ becomes $s/2$. Under the branching condition
$p\le1/14$, whence $12/13\le s\le1$. For $z_t=1-t+tz$,
$|z_t|^2=1-2t(1-t)/L$.

* In the reference expression the real part is $|z_{s/2}|^{2L}$,
  at most $11/16$ by Bernoulli's inequality.
* On actual errors with counts differing by $j\le 2h$, the common
  powers of $z_s$ and $\bar z_s$ contribute at least $6/7$. The
  remaining real part is at least $1-j^2(1-\Re z_s)\ge 15/16$.
  Their product is at least $4/5$.

Thus the cost of a pair with these counts, weighted by $W(S,E)$,
is at most $b^{-2L}$ times $(1+11/16)/(1+4/5)=15/16$. This remains
true with any additional set of unused sites required to be faulty,
paying $p$ per site. This last feature (`Bound.attach` and `Tilt.pair`)
allows iteration on unnormalized weighted measures with arbitrary
correlations.

After paying for branching, the normalized error bounds obey
$R_0=1$, $R_{k+1}\le 3 b^{-h}+(15/16)R_k$. Summation gives the
claimed bound. The cube root comes from balancing the barrier $h$
with the number of pairs $k$ that fit in distance $d$.

## Context

[Richardson, Shokrollahi and Urbanke, Theorem 5 and Example 11](https://www.josephboutros.org/ldpc_vs_turbo/ldpc_Richardson_Urbanke_Shokrollahi_ITfeb01.pdf)
give the same numerical stability expression for binary symmetric
channel density evolution with variable degree two. The cube-root
scale has a precedent in probability theory. For example,
[Jaffuel, Proposition 1.4](https://arxiv.org/pdf/0911.2227) gives a
stretched exponential in $n^{1/3}$ for a branching random walk
surviving below a barrier. Here the search is built from an arbitrary
fixed check matrix. Branches can overlap and physical errors can be
correlated even at large distances. The proof uses the subset
inequalities directly. No branching-process limit is assumed.

## Verification

```sh
lake build FTQCLean.FT.Decoding.CriticalDecoding
```

The Lean development is by OpenAI Codex (GPT-6). No priority claim
is intended.
