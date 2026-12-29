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
[`SyndromePacking.lean`](../../FTQCLean/FT/Decoding/SyndromePacking.lean).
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
[`RepetitionTransfer.lean`](../../FTQCLean/FT/Decoding/RepetitionTransfer.lean).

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
[`ResidualPacking.lean`](../../FTQCLean/FT/Decoding/ResidualPacking.lean).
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
The [source note](../paper-gaps/xu25_batched_residual.tex) details the
distinction between a point probability and the superset inequalities in
Xu et al., Lemma 18, Eqs. (19) and (31). The counterexample concerns the
lemma in isolation. It does not refute their batched extraction theorem.

## Verification

```sh
lake build FTQCLean.FT.Decoding.SyndromePacking FTQCLean.FT.Decoding.ResidualPacking
```

The results above are available via `import FTQCLean`. They were developed
and checked by OpenAI Codex (GPT-6). No novelty or priority claim is intended.
