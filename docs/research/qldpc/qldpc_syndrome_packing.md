# What can local stochastic noise do to a fixed syndrome?

Consider a binary parity-check matrix $H$ with no rank restriction. A random fault
set $F$ has local stochastic rates $p_i\ge 0$ if
$\Pr[R\subseteq F]\le p(R):=\prod_{i\in R} p_i$ for every set $R$.
There is no independence hypothesis. Write $\mathcal M_s$ for the *inclusion*-minimal
solutions of $H1_D=s$. They can have different sizes.

## An exact worst case

If each row of $H$ has total site rate at most one, then

$$
  \max_F \Pr[H1_F=s]=\sum_{D\in\mathcal M_s}p(D).
$$

This is `SyndromePacking.fiber_optimal` in
[`FT/Decoding/SyndromePacking/MinimalSupports.lean`](../../../FTQCLean/FT/Decoding/SyndromePacking/MinimalSupports.lean).
The right side always upper bounds the probability, even above this regime.
The maximizer is for **one prescribed syndrome**. Simultaneous extremality for
several syndromes is a different problem.

To see the tightness, fix a partial support $T$. Consider all inclusion-minimal
solutions *among supersets of $T$*. The sum of their prices is at most $p(T)$.
If $T$ solves the system, the only minimal extension is $T$. Otherwise choose a
violated row $C$. Every solution extending $T$ adds some $i\in C\setminus T$.
For that $i$ it is still minimal over $T\cup\{i\}$. By induction on the number of
remaining sites, the sum is at most

$$
  \sum_{i\in C\setminus T}p(T\cup\{i\})\le p(T).
$$

Counting some extensions more than once causes no problem. This proof works for
any constraint with a set of possible next sites of total rate at most one
(`Branches.bound`). For a zero target a violated check already contains a
selected site, so a bound on the remaining row width saves one (`kernel_branches`).

Now put mass $p(D)$ on each $D\in\mathcal M_s$ and any leftover on $\varnothing$.
The preceding extension bound controls all superset probabilities, including
ones for sites shared by many minimal solutions. For $s\ne 0$ we can also scale
every nonempty mass by a common factor in $[0,1]$, obtaining every smaller
probability with just two possible syndromes (`Branches.attain`). For $s=0$ the
optimum is one, and for unattainable $s$ it is zero.

## Uniform bounds and comparison

For row weight at most $a\ge 1$, uniform rate $p\le 1/a$ and minimum solution
weight at least $d$, the bound is $(ap)^d$ (`equivalent_class_le`).
Evaluate the preceding sum at $1/a$, then each term is multiplied by at most $(ap)^d$. Equality is possible at every $d$ with $d$ disjoint
weight-$a$ checks and the all-ones target. There are $a^d$ minimal solutions,
all of weight $d$. A related construction for arbitrary laws of replicated
checks is `SyndromeTransfer.Columns.width_iff` in
[`RepetitionTransfer.lean`](../../../FTQCLean/FT/Decoding/SyndromeTransfer/RepetitionTransfer.lean).

[Xu et al., *Batched high-rate logical operations for quantum LDPC codes*,
arXiv:2510.06159v1](https://arxiv.org/pdf/2510.06159v1), Supplementary Information
S1 C, Lemma 17, Eqs. (26) and (30), bound this same probability by
$O((p/p_z)^d)$ with $1/p_z=(1+z)ze^2$ for $z=(a-1)c$ and column weight at
most $c$. The extension argument removes the column dependence and the
unspecified prefactor. It is based on violated checks in a partial pattern.
It does not enumerate connected components in a graph of co-occurring sites.
The extremal formula is a finite sum, which in general can have exponentially
many terms. No efficient algorithm to evaluate that sum is assumed or proved.

## Minimum-weight residuals

Let $R$ be the symmetric difference of the fault set and the support of a
minimum-weight correction for $H$. For $0\le p\le 1/2$ set $q=2\sqrt{p(1-p)}$.
If $H$ has row weight at most $a+1$ and $a q\le 1$, then

$$
  \Pr[T\subseteq R]\le q^{|T|}\qquad\text{for every }T.
$$

See `SyndromePacking.minWeight_residual` in
[`ResidualPacking.lean`](../../../FTQCLean/FT/Decoding/SyndromePacking/ResidualPacking.lean).
This also holds with arbitrary ties. For a fixed *kernel* subset $D$ of the
residual, comparing the correction with its translate by $D$ forces at least
half of $D$ to lie on faults. The local stochastic moment bound gives
$q^{|D|}$ for that event without any row restriction. It suffices to sum over
minimal kernel extensions of $T$, using `kernel_branches`. This avoids both
a connected-set count and any degree bound on the columns. The same argument
allows integer decision costs $c_i$ with site-dependent prices
$(1-p_i)b^{-c_i}+p_i b^{c_i}$ for $b\ge1$, whenever the remaining prices
in a violated row sum to at most one (`minCost_law`, `KernelLaw.subset_le`).

The row restriction matters. For a single all-ones check on $n$ sites,
every fixed minimum-weight decoder picks some site $i$ on odd parity. The
worst possible residual marginal at $i$ is $\min(1,(n-1)p)$
(`Parity.optimal`), which exceeds $2\sqrt p$ already at
$p=1/(n-1)$ for every $n\ge6$ (`Parity.counterexample`).
The [source note](../../paper-gaps/xu25_batched_residual.tex) details the
distinction between a point probability and the superset inequalities in
Xu et al., Lemma 18, Eqs. (19) and (31). The counterexample concerns the
lemma in isolation. It does not refute their batched extraction theorem.

## Concentration of the correction itself

Write $E$ for the faults and $C$ for the reported minimum-weight
correction. In the same noise range $4a^2p(1-p)\le 1$, with $a\ge1$,
the correction obeys a **linear** rate

$$
  \Pr[T\subseteq C]\le (p+v)^{|T|},\qquad
  v=\frac{2ap}{1+\sqrt{1-4a^2p(1-p)}}.
$$

In particular $p+v\le (2a+1)p$, and its leading coefficient as $p$
tends to zero at fixed width is $a+1$. This coefficient cannot
decrease. A single parity check on $a+1$ sites has a correction
marginal as high as $\min(1,(a+1)p)$ for every fixed minimum-weight
tie rule. These statements are `minWeight_correction`,
`minWeight_correction_linear` and `Parity.correction_optimal` in
[`ResidualPacking.lean`](../../../FTQCLean/FT/Decoding/SyndromePacking/ResidualPacking.lean).
The finite-noise optimum across all check matrices remains open here.

For the proof split $T$ into $K=T\cap E$ and $S=T\setminus E$. On
success of the event $T\subseteq C$, the residual $E\triangle C$
misses $K$ and covers $S$. Select a minimal kernel completion $D$ of
$S$ in the residual. For $0<v\le1$, weight a fault inside $D$ by
$v^{-1}$ and a clean site there by $v$. The product is at least one
because at least half of $D$ is faulty. Requiring the whole of $K$
to be faulty and all of $S$ to be clean, the probability for fixed
$K,S,D$ is therefore at most

$$
    p^{|K|}v^{|S|}\big((1-p)v+p/v\big)^{|D\setminus S|}.
$$

Expand each remaining factor as $v+(v^{-1}-v)1_{\{i\in E\}}$ and
apply local stochasticity including the required sites $K$. This
step does not condition on them. Summing over $D$ costs no additional
factor when $a((1-p)v+p/v)\le1$. Summing over $K\subseteq T$ gives
the result. The displayed $v$ is the smaller root for $p>0$.

The same calculation allows site-dependent input rates $p_i$ and
decision costs $\log b_i$ for any $b_i\ge1$. If the prices
$(1-p_i)/b_i+p_i b_i$ sum to at most one on the unselected sites of
an available violated check at every branching step, the correction
has site rates $p_i+1/b_i$ (`pinned_moment`, `pinned_residual`,
`pinned_correction` and `minCost_correction`).

## From local tests to logical failure

For a binary detection problem let $L$ be any linear observable on residual
words, $d>0$ a lower bound on the weight of a kernel word changing $L$, and
$a\ge1$. Under the same hypotheses as above, on $n$ locations,

$$
  \Pr[L1_R\ne0]\le\frac{n}{ad}(a q)^d.
$$

For a specified location $i$ and minimum weight $d_i$ of a kernel word
containing it, the corresponding bound is

$$
  \Pr[i\in R]\le\frac{1}{a}(a q)^{d_i}.
$$

See `minWeight_logical` and `minWeight_site` in
[`CircuitPacking.lean`](../../../FTQCLean/FT/Decoding/SyndromePacking/CircuitPacking.lean).
A *circuit* here means a binary matroid circuit, an inclusion-minimal nonempty
kernel support. Every kernel word splits into disjoint circuits. If its
observable changes, some circuit changes it. At each site the sum of $a^{-|C|}$
over circuits $C$ through the site is at most $1/a$, by the extension bound.
After scaling, assign weight $1/d$ to each site of each dangerous circuit.
This counts each circuit at least once. More generally any nonnegative
site weights $g_i$ summing to at least one on every dangerous circuit replace
$n/d$ by $\sum_i g_i$ (`KernelLaw.logical`). In a CSS code these are
single-sector bounds. Separate sectors can be combined by a union bound.

[Dumer, Kovalev and Pryadko, arXiv:1412.6172](https://arxiv.org/pdf/1412.6172),
Lemma 4 and Eqs. (8)–(12), already use the decomposition and violated-check
branching for irreducible undetectable operators. See also their
[distance verification algorithm](https://arxiv.org/pdf/1611.07164), Sec. V.
The factor $a q$ agrees with their Theorem 2, Eq. (5), in one CSS sector
without erasures. We use the full local stochastic model for that sector.
Packing all lengths at once avoids a geometric-series penalty, and counting
through each possible root saves a factor $d$ for a block. The finite bound
also holds at $a q=1$, where it can be uninformative. The stated estimates
concern a minimum-weight decision, with no assumption of efficient search.

## A family for testing the single-bit bound

[`BranchCode.lean`](../../../FTQCLean/FT/Decoding/SyndromePacking/BranchCode.lean) gives a tree
with $n$ levels, branching $b$ times at each level before $h$, then continuing
along unary chains. Here $n$ denotes **depth**, and the number of sites can
be exponential in $h$. Every nonterminal bit must equal the parity of its
children. Each row has weight at most $b+1$ and each column at most two.

Each root-to-leaf path is a kernel word. Every kernel word that contains the
root must visit all $n$ levels, so the root has distance exactly $n$.
Even a nonzero word avoiding the root has weight at least $n-h$.
A fault pattern on a path and its complement on the same path have identical
syndromes and opposite root bits (`BranchCode.ambiguous`). Any strict
majority of faults on a path forces every minimum-weight decoder to miss
the root (`BranchCode.majority`). These are statements about a binary
observable and do not assume a quantum code with two protected sectors.

## An explicit law against every predictor

Use depth $n=2mk$ and branch on the first $h=2mt$ levels, with $0\le t\le k$.
Choose a uniform path and select exactly $m$ of the $2m$ levels in each
block uniformly, independently between blocks. Put

$$
 K=\binom{2m}{m}(p(1-p))^m,\quad
 A=b^{2m}K,\quad
 \theta=K\min(1,A^t K^{k-t}).
$$

With probability $\theta$ use the selected sites as faults. Otherwise use
no faults. [`BranchNoise.lean`](../../../FTQCLean/FT/Decoding/SyndromePacking/BranchNoise.lean)
proves that this law is local stochastic at rate $p$, and that every
syndrome-only prediction of the root bit misses with probability at least
$\theta/2$ (`BranchCode.Blocks.noise_ls` and `BranchCode.Blocks.miss`).
The law is fixed before choosing the predictor. Hence the same bound applies
to mixtures with independent random seeds, by averaging.

To check the rate, any nonempty required set with deepest level $j$
fixes a path prefix of length $\min(j,h)$. The sites must also occupy
distinct levels. Within each block the mask is independent Bernoulli
noise conditioned on a weight of $m$, an event of probability $K$.
For each block up to and including the last required block we can pay
a factor $1/K$. The choice of $\theta$ covers the cost remaining after
the prefix probability $b^{-\min(j,h)}$. Only one prefix inequality per
block is needed. Finally, the mask distribution is invariant under
complementation on the path, which gives the factor $1/2$. The path here
is latent. The observer sees only the syndrome.

## The sharp uniform exponential base

For integers $b\ge1,c\ge2$ and $0\le p\le1/2$, put

$$
 B=2b\sqrt{p(1-p)}.
$$

Fix a nonnegative candidate base $r$. Consider **every** finite binary
check matrix of row width at most $b+1$ and column width at most $c$,
and any specified coordinate $i$ such that every kernel word containing
$i$ has weight at least $d$. For every local stochastic law of rate $p$,
can the bit at $i$ be inferred from the syndrome with error at most
$C r^d$, for uniform constants $C$ and $d\ge d_0$?
We even let the predictor depend on the entire fault law.

**Yes if and only if $r\ge\min(1,B)$.** See
`SyndromePacking.BranchCode.Blocks.siteBound_iff` in
[`BranchThreshold.lean`](../../../FTQCLean/FT/Decoding/SyndromePacking/BranchThreshold.lean).
When $B\le1$ a single minimum-weight rule for every law suffices and
the prefactor is $1/b$. The converse already works with column weight two.

For the converse, choosing large $m$ makes the block gain satisfy
$A>r^{2m}$ whenever $0\le r<B$. Indeed $B^{2m}\le mA$ for $m\ge4$
by the central binomial coefficient bound. Take $t=k$. Then

$$
 \theta/2=(K/2)\min(1,A)^k.
$$

For $r<1$ this beats any prescribed $C r^{2mk}$ at sufficiently large
$k$ (`share_beats`). At $B=1$ this excludes a uniform exponential decay.
A separate [critical decoder](qldpc_critical_decoding.md) gives
stretched-exponential decay at equality for $b\ge2$.

If $B>1$, choose $m$ with $A>1$ and then $s$ with $A^s K\ge1$.
For every $D>0$, the choices $t=sD$, $k=(s+1)D$ keep $\theta=K$,
while the root distance is $2m(s+1)D$ and the weight of **every**
nonzero kernel word is at least $2mD$. This gives a constant error floor
$K/2$ while even the classical minimum distance grows
(`exists_shape`, `constant_share`, `error_floor`).

There is substantial prior art for the numerical factor. In addition to
the independent CSS estimate above,
[Richardson, Shokrollahi and Urbanke, *Design of Capacity-Approaching Irregular
Low-Density Parity-Check Codes* (2001)](https://www.josephboutros.org/ldpc_vs_turbo/ldpc_Richardson_Urbanke_Shokrollahi_ITfeb01.pdf),
Theorem 5 and Example 11, identify this same stability expression for
density evolution on the binary symmetric channel at variable degree two
and check degree $b+1$. The result here concerns arbitrary finite matrices,
all local stochastic correlations and the error of one specified bit.
The converse uses a concrete correlated distribution. No conclusion about
a universal threshold for full quantum recovery or about the failure of
a particular experimental noise process follows from this bit estimate.

The [fixed-depth binary search](qldpc_local_search.md) attains the
same exponential base using at most $\sum_{j<d-1}b^j$ syndrome bits
chosen in advance. Its comparison to the preferred correction also
covers detectors with low-weight stabilizers.

## A classical decoding problem inside a hypergraph product

Let $A,B$ be arbitrary binary check matrices, $By=0$ and $y_j=1$.
In the first block of their hypergraph product put phase errors on
column $j$ alone. Then

* the syndrome is exactly the corresponding placement of $Af$;
* projection of a correction by multiplying its first block by $y$
  preserves the syndrome equation and cannot increase weight;
* every phase stabilizer projects to zero.

The last point uses the full span of the checks, allowing arbitrary
degeneracy. In the other direction one can place any classical
correction back on the column at unchanged weight. Consequently the
minimum syndrome costs agree and **every** minimum-weight phase decoder
induces a classical minimum-weight decoder. For any distribution on
the column, the optimal probability of failing modulo stabilizers equals
the optimal probability of failing to infer the entire classical word.
Here the decoder takes the ideal syndrome and returns a phase correction.
A coordinate embedding preserves a local stochastic bound pointwise.

See `ProductSlice.minWeight_eq`, `induced_minWeight`, `recoverable_iff`
and `push_ls` in [`ProductSlice.lean`](../../../FTQCLean/FT/Decoding/ProductSlice.lean).
The single-column placement and pairing with a kernel word occur in
[Tillich and Zémor, *Quantum LDPC codes with positive rate and minimum
distance proportional to the square root of the blocklength*](https://arxiv.org/pdf/0903.0566),
proof of Lemma 17. Here the pairing gives a pointwise decoder reduction
and a probability comparison. Neither matrix needs full row rank.

## Verification

```sh
lake build FTQCLean.FT.Decoding.SyndromePacking.BranchThreshold FTQCLean.FT.Decoding.ProductSlice
```

The results above are available via `import FTQCLean`. They were developed
and checked by OpenAI Codex (GPT-6). No novelty or priority claim is intended.
