# What can a fixed set of syndrome queries protect?

Let $H$ be any binary parity-check matrix with row weight at most $a+1$,
$a\ge1$. Let $E$ be a random set of faulty sites with
$\Pr[T\subseteq E]\le p^{|T|}$ for every set $T$. A decoder receives the
ideal syndrome $H1_E$. Define

$$
    B(a,p)=2a\sqrt{p(1-p)}.
$$

A bit $i$ is protected to distance $d$ if every kernel word containing
$i$ has weight at least $d$. For any depth budget $t\ge0$, a fixed,
nonadaptive set of at most $\sum_{j<t}a^j$ syndrome bits suffices for
the predictor below to satisfy

$$
  \Pr[\widehat E_i\ne 1_E(i)]\le \frac{B(a,p)^{\min(d,t+1)}}{a}
   \qquad(0\le p\le1/2,\ B(a,p)\le1).
$$

There is no limit on column weights. At $t=d-1$ this recovers the
[sharp uniform base for one bit](qldpc_syndrome_packing.md#the-sharp-uniform-exponential-base).
For a CSS detector a **physical** bit can have very low bit distance
because of stabilizers. A separate comparison to minimum weight below
controls logical recovery even in this case.

## The recursive predictor

[`BinarySearch.lean`](../../FTQCLean/FT/Decoding/BinarySearch.lean)
defines `SyndromePacking.BinarySearch.candidate` and proves `wrong_bit`.
It is a binary variant of the local comparison in
[Zhao, Yuan and Liu, arXiv:2612.37329, Appendix A.2 and Lemma B.2](https://arxiv.org/pdf/2612.37329).
The published IDLS decoder also handles Pauli labels and uses iterative
deepening, certification, and sparse updates. The comparison here tests
weight only at leaves. It needs no special case for small components.

Fix orders on sites and checks. Prefer lower weight and break ties
by preferring a zero at the largest differing site. Start on $U=\{i\}$
with assignments $A=\varnothing$, $B=\{i\}$. More generally $A,B$ are
complements inside $U$, so $H1_A+H1_B=H1_U$.

1. At depth limit or if $H1_U=0$, return the preferred assignment.
2. Otherwise take the first odd row $x$ of $H1_U$. Its unvisited
   support $J$ has at most $a$ sites. For each $j\in J$ compare
   $(A,B\cup\{j\})$ and, in a separate recursive call,
   $(A\cup\{j\},B)$ on $U\cup\{j\}$.
3. Let $F$ be the sites where the first comparison rejected the left
   assignment and $G$ the sites where the second accepted it. Return
   the left assignment precisely if $F\subseteq G$ and either $F\ne G$
   or $A\cup F$ agrees with the measured parity at $x$.

Indeed, the possible additional ones of the left side lie between $F$
and $G$. A free site toggles the parity at will. If the reference
assignment is on the left, the inductive guarantee on the calls using
its true bit gives $F\subseteq J\cap E\subseteq G$. If on the right,
$G\subseteq J\cap E\subseteq F$. In the second case passing the subset
test forces equality, and the left parity is wrong. These implications
only require the true row parity at internal nodes and strict preference
for the reference at the leaves (`Safe.wins_both`).

The pivot depends only on $H,U$. Thus the two recursive calls at a
fresh site share their entire query set. At one bit the number of
comparison nodes is at most $\sum_{j=0}^t(2a)^j$ (`calls_le`), and
the output depends only on the $\sum_{j<t}a^j$ or fewer check bits
specified in advance (`queries_le`, `candidate_congr`). For fixed row
weight and logarithmic depth these counts are polynomial in the block
length. With bounded column weight one can find the pivot from the
incident rows of $U$. The Lean counts concern comparisons and syndrome
queries. The reference code uses finite matrices and sets and is not
a sparse RAM implementation or a proof of its wall-clock time.

## Why the bound has no geometric-series loss

If the predictor disagrees with $1_E(i)$, a leaf $D$ is at least half
occupied by $E$. A leaf is either a kernel word containing $i$ or has
size $t+1$. Thus $|D|\ge\min(d,t+1)$. Its probability of being half
occupied is at most $(2\sqrt{p(1-p)})^{|D|}$. This is the local
stochastic moment estimate `Toric.prob_half_le`, with the noiseless
case handled separately. A node on $U$ has at most $a$ new supports,
each one site larger. Induction gives the Kraft inequality

$$
  \sum_{\text{distinct leaves }D}a^{-|D|}\le 1/a.
$$

Multiplying by the largest possible $B(a,p)^{|D|}$ and summing proves
the claim (`dense_leaf`, `leaf_sum`, `leaf_tail`).

## Comparing the whole correction to minimum weight

Use as reference the preferred minimum-weight correction $C$ instead
of $E$. Every kernel leaf compares two assignments of equal syndrome.
The reference wins since exchanging the assignments outside their common
part respects the preference order. In particular the full-depth
executable decoder is exactly minimum weight on every valid syndrome
(`decoder_minWeight`). At depth $t$, a disagreement with $C$ requires
a full-depth, half-occupied non-kernel leaf (`Best.dense_leaf`).

If $C$ itself is local stochastic at rate $q\le 1/2$ and $B(a,q)\le1$,
the probability of **any** disagreement on $N$ sites is at most
$N B(a,q)^{t+1}/a$ (`truncated_register`). This holds on an arbitrary
finite sample space. For physical local stochastic faults with
$B(a,p)\le1$, the [correction bound](qldpc_syndrome_packing.md#concentration-of-the-correction-itself)
supplies $q=p+2ap/(1+\sqrt{1-B(a,p)^2})$.

For a binary detector with logical distance at least $d\ge1$, count
both inconsistent syndrome and nontrivial residual observable as
failure. Under the stated conditions `truncated_fail` gives

$$
   \Pr[\mathrm{failure}]\le
   \frac{N}{ad}B(a,p)^d + \frac{N}{a}B(a,q)^{t+1}.
$$

One numerical test suffices. If $4a^2(2a+1)p\le r^2$ with
$0\le r\le1$, replace both bases by $r$ (`truncated_fail_of_rate`).
For fixed $r<1$ the bound vanishes polynomially when distance and
depth exceed suitable multiples of $\log N$. This sufficient physical
rate scales as $a^{-3}$. The sharper $a^{-2}$ scale for an individual
protected bit uses its bit distance directly. Neither statement is a
claim about a device-specific noise model or noisy syndrome extraction.

## The exact reliability exponent for fixed queries

Let $a,c\ge 2$, $0\le p\le1/2$, and let $D$ be **any** function from
natural numbers to natural numbers. Require row weight at most $a+1$,
column weight at most $c$, and minimum classical distance at least
$t+D(t)$. Consider the claim that for every such matrix, every target
bit, and every local stochastic law of rate $p$, there is a choice of
at most $A a^t$ fixed syndrome queries and a decision rule with error
at most $C r^t$. The finite constants $A,C$ must be uniform, and the
claim need only hold for all sufficiently large $t$. For $r\ge0$ the
claim holds **if and only if**

$$
                r \ge \min\{1,B(a,p)\}.
$$

This is `SyndromePacking.BranchCode.Blocks.probeBound_iff` in
[`SyndromeQueries.lean`](../../FTQCLean/FT/Decoding/SyndromeQueries.lean).
The upper bound uses the same fixed probes and predictor for all laws.
The converse permits complete knowledge of the law, arbitrary nonlocal
reads, and unlimited computation. Its one law for each hard matrix also
covers random mixtures of deterministic rules with the same query cap
by linearity. Here a probe returns one of the specified syndrome bits,
without access to a preprocessed summary. Compare
[Zhao, Yuan and Liu, Appendix C, Lemma C.1](https://arxiv.org/pdf/2612.37329)
on the total reads of a deterministic decoder required to produce a
consistent full correction for every valid syndrome.

Use the [branching tree and paired masks](qldpc_syndrome_packing.md#the-sharp-uniform-exponential-base)
for $L=2mk$ levels. Continue the code with an arbitrary number of clean
unary levels, so that every nonempty kernel word spans at least the
requested distance. Under the law `prefixNoise`, with probability
$\theta=K\min(1,a^{2m}K)^k$ draw a random path with a uniformly random
$m$-subset of each block of $2m$ levels occupied. Here
$K=\binom{2m}{m}(p(1-p))^m$. Otherwise introduce no faults.

Complementing all the masks flips the root and changes the syndrome
only at the random endpoint of the prefix. A fixed set $Q$ can hit
this endpoint on at most a fraction $|Q|/a^{L-1}$ of the path words.
Complementation preserves the measure on every remaining pair. Thus
`fixed_miss` gives

$$
   \Pr[\text{root error}]
   \ge \frac{\theta}{2}\left(1-\frac{|Q|}{a^{L-1}}\right).
$$

Choose $t=L-s-1$ for a fixed $s$ with $a^s\ge2A$. The right-hand
side is at least $\theta/4$. As $m$ grows, $K^{1/(2m)}$ approaches
$2\sqrt{p(1-p)}$. For any strictly smaller target base than the one
in the theorem, first fix $m$ large enough and then take $k$ large
to overcome every prefactor (`share_offset`). The number of sites
grows exponentially in the hidden depth. The statement is uniform
over dimensions and does not impose a rate condition.

## Verification

```sh
lake build FTQCLean.FT.Decoding.BinarySearch FTQCLean.FT.Decoding.SyndromeQueries
```

The Lean development is by OpenAI Codex (GPT-6). No priority claim
is intended.
