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

[`BinarySearch.lean`](../../../FTQCLean/FT/Decoding/SyndromePacking/BinarySearch.lean)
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
[`SyndromeQueries.lean`](../../../FTQCLean/FT/Decoding/SyndromePacking/SyndromeQueries.lean).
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

## Adaptive probing on an all-zero input

An adaptive decoder follows a particular branch if every reply is
zero. For a fixed random seed, let $Q$ consist of the distinct checks
read on that branch. Equivalently the decision function must give the
same answer as on the zero syndrome whenever all the entries in $Q$
vanish (`Quiet.OnZero`). This is an exact cost model for that branch.
One may first read $Q$, then read everything else after any alert.
The cost on alerted inputs is unrestricted.

Let $a\ge1$, $M_t=\sum_{j<t}a^j$, and let the budget on the all-zero
input be $M_t+s$, for $0\le s\le a^t$ integral. Define

$$
  V_t(s)=p^{t+1}\bigl(a^t-s(1-ap)\bigr).
$$

* With bit distance at least $t+2$, one can make the joint probability
  of a target fault and **all** replies in $Q$ vanishing at most
  $V_t(s)$ (`Search.upper`). When $s=0$ distance $t+1$ suffices.
* For $0\le p<1/a$, this is sharp even for arbitrarily large code
  distance and column weight at most two. For $p\le1/2$, it also
  lower bounds the **total** risk of every adaptive rule on one hard
  law (`Tree.randomized`). A budget in expectation over the random
  seed suffices. The bound is uniform over all rules knowing the law.
* For $0\le p\le1/2$ and $B(a,p)<1$, the sharp uniform large-distance
  risk is exactly $V_t(s)$ (`achievable_iff`). At distance $d\ge t+2$
  the algorithm above followed by full minimum weight after an alert
  achieves total risk at most $V_t(s)+B(a,p)^d/a$ (`Search.recovery`).
  As $d$ increases, this gap vanishes. At a complete level the quiet
  cost gives $p(ap)^t$.

All names here are relative to `SyndromePacking.Quiet` in
[`QuietQueries.lean`](../../../FTQCLean/FT/Decoding/SyndromePacking/QuietQueries.lean).
The quiet probability is joint, with no conditioning on the replies.

**Upper bound.** If $i\in E$ and all probes are quiet, begin with
$U=\{i\}$. Each pivot odd on $U\subseteq E$ forces at least one
fresh fault in its row. Thus some leaf is fully occupied. Take the
depth-$t$ probes and add the next pivot for any $s$ leaves, or all
of them if there are fewer. Each ordinary leaf of size $t+1$ costs
at most $p^{t+1}$ by local stochasticity. An extended leaf costs at
most $ap^{t+2}$, giving the claimed interpolation.

**Lower bound.** Start a path at the root with probability $p$. At
each step choose each child with probability $p$ and stop with the
remaining probability $1-ap$. Stop forcibly at level $T+1$ and add
an arbitrarily long clean tail to the matrix. A fixed node at level
$j$ is reached with probability $p^{j+1}$. Any nonempty prescribed
set either lies on a single such root path or has probability zero.
Reaching its deepest vertex costs at most $p$ to the power of its size.

The only possible alert is at the stopping vertex. At each individual
vertex of level $j\le T$ its mass is $p^{j+1}(1-ap)$. Choose $T\ge t$
large enough that $p^{T+2}\le p^{t+1}(1-ap)=\lambda$. If
$(a+1)p\le1$, take $T=t$. Clip every endpoint mass at $\lambda$.
Only the first $t$ levels can lose weight, and the total clipped
mass is $M_t\lambda+p(ap)^t$. Each query removes at most $\lambda$,
so the missed mass is at least $V_t(|Q|-M_t)$. This affine inequality
averages directly under randomization. Guessing one after zero replies
costs at least $1-p$ from the clean input. The same law supports all
earlier levels by `Tree.Fits.earlier`.

These models resolve one specified bit from raw syndrome entries.
[Grover and Sahai, Theorem 1](https://users.ece.cmu.edu/~pgrover/papers/ComplexityITPaper.pdf)
bound average bit error from message-passing neighborhood size over a
binary symmetric channel at a given coding rate.
[Wang and Coveney](https://arxiv.org/pdf/2609.37629) use decoder
disagreement to allocate postprocessing to selected syndromes.
[Midha, Gopalakrishnan and Abanin](https://arxiv.org/pdf/2612.17305)
give decoding time guarantees with confinement assumptions. The
all-zero budget alone gives neither a bound on work after an alert
nor a whole-register latency estimate.

## Local access to a logical frame

The single-bit distance of a site on a stabilizer may be very small.
To estimate signs of logical operators, it suffices to preserve
distance against errors that actually change their signs.

Let $L$ be a binary matrix, with nonzero columns contained in $I$.
The desired output is the whole vector $L1_E$. Suppose
$Hf=0,\ Lf\ne0$ implies $|f|\ge d$. For each $i\in I$ choose any
depth $t_i$. Take the union $Q$ of the comparison queries from these
sites. The following results are in
[`ObservableQueries.lean`](../../../FTQCLean/FT/Decoding/SyndromePacking/ObservableQueries.lean),
relative to `SyndromePacking.Observable`. They use the same $a,M_t,B$
as above.

1. `probes_le` gives $|Q|\le\sum_{i\in I} M_{t_i}$. For a common depth
   $t$, discarding all checks outside $Q$ preserves logical distance
   through $\min(d,t+1)$ (`distance`).
2. `predict` computes a minimum-weight solution for the retained checks
   by the executable binary decoder, and applies $L$. Under
   $0\le p\le1/2$ and $B(a,p)\le1$, the probability of **any** wrong
   output is at most
   $$
   \frac{1}{a}\sum_{i\in I} B(a,p)^{\min(d,t_i+1)}.
   $$
   This is `fixed`. There is no assumption on column weight or output
   dimension. This algorithm has an access bound and can require
   exponential computation.
3. Under $ap\le1$, accepting a completely quiet response on $Q$ as
   evidence for $L1_E=0$ has joint miss probability at most
   $\sum_{i\in I}(ap)^{\min(d,t_i+1)}/a$ (`quiet`).
4. For a computation cap, `capped` instead estimates each site in $I$
   directly by the depth-$t_i$ comparison, then combines the answers
   linearly. It uses the same $Q$. With the correction-rate hypothesis
   above, `capped_error` gives
   $$
   \Pr[\text{any output error}]
   \le \frac{|I|}{a} B(a,p)^d+
       \frac{1}{a}\sum_{i\in I} B(a,q)^{t_i+1}.
   $$
   Evaluating the needed bits separately costs at most
   $\sum_{i\in I}\sum_{j=0}^{t_i}(2a)^j$ comparisons by `calls_le`.
   For fixed $a$ and sufficiently small $p$, logarithmic depth in
   $|I|$ thus permits polynomial computation in that support size.
   The Lean version computes a matrix-vector product after defining
   a function on the full site type. The restriction to $I$ uses
   `Supported.congr`.

**Why the distance survives.** Decompose any undetected word of the
restricted matrix which changes $L$ into disjoint minimal kernel
supports, or circuits. Some circuit $C$ must change $L$. Pick
$i\in C\cap I$. Since its queried syndrome vanishes, starting at $i$
finds a fully occupied leaf inside $C$. If $|C|\le t_i$, the search
must have stopped at an actual kernel word of $H$. By minimality for
the queried checks this leaf is $C$ itself, so $|C|\ge d$. Thus
$|C|\ge\min(d,t_i+1)$. Apply the
[rooted circuit bound](qldpc_syndrome_packing.md) once per starting
site. For the quiet case the circuit is contained in the physical
faults. For the restricted minimum-weight rule it is contained in the
residual, which admits the half-occupation estimate. The proof also
allows unequal depths.

**CSS interpretation.** Let $H$ generate the $X$ checks, and take as
rows of $L$ any chosen $X$ operators commuting with the $Z$ checks.
For $Z$ faults, $L1_E$ records the signs to update in the Pauli frame.
The code's $Z$ distance suffices (`css_distance`). If only a known
subset of sites can be faulty, delete the other columns of both
matrices before counting support and row weight. This preserves the
distance guarantee and exactly preserves the risk (`sites_distance`,
`sites_error`). The single logical Pauli version is `sign_upper`.
The output is a set of frame signs. A procedure for measuring the
logical operators, or a consistent physical correction, may require
additional operations.

## Why a logical sign can cost a factor of its weight

For $a\ge1$, width $M\ge1$, and a branching matrix on $N$ levels,
take $L=2mk\le N$ branching levels followed by unary tails. Delete
redundant rows and take the hypergraph product with an open repetition
code of length $M$. The following facts are checked in
[`ProductQueries.lean`](../../../FTQCLean/FT/Decoding/ProductQueries.lean)
under `ProductSlice.Queries`. The distance and logical operators
use [Tillich and Zémor, Theorem 15 and Lemma 17](https://arxiv.org/pdf/0903.0566).

* `build_tree` gives $d_X=M$ and $d_Z\ge N-L$. The $X$ checks
  have row weight at most $a+3$ and column weight at most two.
  The $Z$ checks have row weight at most four and column weight at
  most $a+1$. A logical $X$ has support on exactly the $M$ copies of
  the root, with a conjugate logical $Z$ on one full path.
* Allow $Z$ faults on the entire first qubit block. This set is
  known, while the fault pattern and the column are unknown. There
  are at most $a+1$ potentially faulty sites per $X$ check. Thus
  `Test.upper` gives risk at most
  $M B(a,p)^{\min(N-L,t+1)}/a$ on at most $M M_t$ fixed queries
  under the earlier rate conditions.
* Let $\theta$ be the balanced prefix mass from the fixed-query
  converse. `fixed` gives **one** local stochastic law such that
  every predictor reading a fixed set $Q$ of product syndrome bits
  has risk at least
  $$
     \frac{\min(1,M\theta)}{2}
       \left(1-\frac{|Q|}{M a^{L-1}}\right).
  $$
  In particular when $M\theta\ge1$, fewer than half the indicated
  probes cannot reduce the error to one quarter. Both distances can
  grow. This example has exponential size in the hidden depth.

For the lower bound, use the paired prefix experiment with mass
$\min(\theta,1/M)$ in each possible column and put the rest of the
probability on the empty set. Only one column is active in a trial.
A prescribed nonempty subset can be contained in faults in at most
one column, so the full local stochastic allowance is available there
(`Part.localStochastic`). Each physical query concerns at most one
possible source column. Removing redundant rows requires only a
reindexing, and the logical sign on a single active column is exactly
the source root error. Thus the linear lower bounds add over columns
(`risk_eq`, `fixed_lower`). The same lower bound applies if additional
sites are allowed to fail because this law still qualifies. The upper
bound with $a$ counts **active row width** and would use $a+2$ in
place of $a$ for faults on both qubit blocks.

## Exact thresholds for growing logical weight

Take $a\ge2$, $0\le p\le 1/2$, $g>1$, and any function
$f:\mathbb N\to\mathbb N$. At scale $n$, allow any minimum-weight
logical $X$ of weight $2n\le M\le g^n$, in any CSS code with
$d_X=M$ and $d_Z\ge M+f(M)$. A known set of possible $Z$ fault
locations meets any $X$ check in at most $a+1$ sites. Each raw
syndrome bit accessed costs one query.

Is error at most $\epsilon$ achievable for each $\epsilon>0$, uniformly
for all sufficiently large $n$, with at most $A_\epsilon M a^n$
queries? The algorithm may know the entire local stochastic law.
In [`FrameThreshold.lean`](../../../FTQCLean/FT/Decoding/SyndromePacking/FrameThreshold.lean),
`SyndromePacking.Frame.Uniform` formalizes this question. The answer
depends on how the probes are charged.

| Query model | Regime | Necessary and sufficient |
|---|---|---|
| One fixed set of probes | All stated parameters | $g B(a,p)\le 1$ (`fixed_iff`) |
| Only probes on all-zero input count | $B(a,p)<1$ | $g a p\le 1$ (`quiet_iff`) |

The positive results include equality in the growth condition. Increase
the query depth to $n+s$, where $s$ is a constant depending on the
target error. The upper bounds above give an error of order
$M R^{n+s}$ for the corresponding base $R$. For the second model,
perform a full minimum-weight recovery on any alert. Its additional
error is at most $M B(a,p)^{M+f(M)}/a$, vanishing below the transition.
This procedure can be costly on nonzero inputs. Neither entry in the
table is a bound on the total computation or the parallel depth.

For the negative results, choose $M=\lfloor g^n\rfloor$ and apply the
product test with a sufficiently long unary tail. For fixed probes,
choose a balanced prefix with $a^{L-1}\ge 2 A_\epsilon a^n$ whose mass
exceeds $4g^{-n}$ (`share_offset`). This is possible at arbitrarily
large $n$ if $g B(a,p)>1$. For the all-zero input use the clipped
geometric experiment in each column. At depth $t$ write
$$
 Z=p^{t+1}\big(a^t+M_t(1-ap)\big),\qquad D=p^{t+1}(1-ap).
$$
Here $M_t$ counts the full earlier levels as above. The law puts
mass $\alpha Z$ on each column, keeping total mass
$M\alpha Z=\min(1/2,MZ)$. The loss is at least
$\alpha(MZ-D|Q|)$ for every all-zero query set $Q$, regardless of
further work on an alert (`ProductSlice.Queries.quiet`). If $g a p>1$
and $ap<1$, take $t=n+s$ with $a^s\ge 2 A_\epsilon$. Then
$MZ\ge M p(ap)^t$ eventually exceeds $1/2$, while
$D |Q|\le MZ/2$. Both constructions force error at least $1/4$.
For $B(a,p)>1$, the untruncated ambiguous-mask example already gives
an error floor with unrestricted probes (`Uniform.base_le`).

## Verification

```sh
lake build FTQCLean.FT.Decoding.SyndromePacking.FrameThreshold
```

The Lean development is by OpenAI Codex (GPT-6). No priority claim
is intended.
