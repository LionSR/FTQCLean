# A sparse CSS code on a sliding window

The [tree construction](qldpc_syndrome_packing.md) separates a fixed
bit from its syndrome by a large number of possible error paths. Its
size grows exponentially with the depth. Can paths branch at every
step while using a bounded number of sites per layer? Reusing a label
creates short cycles in the kernel. The following CSS code makes
those cycles stabilizers.

## The strip and its checks

Take $n,M,b\ge1$ and set $W=b^M$. A qubit is a layer $0\le t<n$
and a register of $M$ letters in $\mathbb Z/b$. Think of the layers as
overlapping windows on a longer string. In layer $t$ the entries are
the letters at absolute positions $t,\ldots,t+M-1$, indexed by their
positions modulo $M$. A path chooses a register value at each layer
and may change only entry $t\bmod M$ in the transition to $t+1$.

* At the boundary after layer $t$, fix all entries other than $t\bmod M$.
  The $X$ check compares the two parities over the $b$ possible values
  of that entry. It touches $2b$ qubits. A qubit participates in at most
  two such checks.
* Choose one absolute position $z$ and a register value $s$. In each
  layer whose window contains $z$, the $Z$ check flips the phase at $s$
  and at $s$ with entry $z\bmod M$ incremented by one. Each row and
  column has weight at most $2M$. The two paths agree outside these
  layers, so their difference has zero syndrome.

There are $nW$ qubits, one logical qubit and exact distances
$d_X=W$, $d_Z=n$. The following argument also identifies the logical
actions directly.

1. A path of phase flips has odd overlap with a full transverse layer
   of bit flips. Both have zero syndrome.
2. Suppose a bit operator commutes with the phase checks. At its last
   occupied layer $t>0$ use the phase checks whose interval starts
   there, with $z=t-1+M$. The bit pattern is constant along the entry
   $(t-1)\bmod M$. Subtract sums of the bit checks between $t-1$ and $t$
   to remove layer $t$. In layer zero, all entries can be tested this
   way. The remaining pattern is constant. This proves completeness.
3. A nontrivial bit operator must meet all $W$ disjoint constant paths.
   A nontrivial phase operator must meet all $n$ transverse layers.
   Thus the operators in step 1 are minimum representatives.

See [`WindowCode.lean`](../../FTQCLean/Stabilizer/WindowCode.lean),
in particular `Route.kernel`, `bit_trivial`, `phase_trivial`,
`numLogical`, `xDistance` and `zDistance`. Unused row labels give zero
checks. At fixed $b,M$ this strip by itself has bounded bit distance.

## Hiding a logical phase

Write $n=kL$, $M=2L$. Choose an independent uniform word of length $L$
for each block $i=0,\ldots,k-1$ of layers, placing it at absolute
positions $(i+1)L,\ldots,(i+2)L-1$ in a common string. Choose a path
by taking the overlapping windows of the string. Every layer of block
$i$ sees the whole word assigned to that block.

Independently select a mask in each block, with a common law $\mu$.
Put a phase error on the path only at selected layers. A sufficient
one-block condition for the local stochastic rate $p$ is

$$
  \Pr_\mu[U\subseteq A]\le b^L p^{|U|}\quad
  \text{for every nonempty set of layers }U\text{ in the block}.
$$

Indeed, any prescribed set of physical sites that can occur uses
distinct layers. It fixes the entire uniform word in each touched block,
providing a factor $b^{-L}$ per such block. An untouched block requires
no bound beyond normalization. See `WindowCode.read`, `determined`,
`Budget.localStochastic` and `Budget.law` in
[`WindowNoise.lean`](../../FTQCLean/FT/Decoding/WindowNoise.lean).

Take $L=2m$ and a uniform $m$-element mask. Two useful tests are

* $b^{2m}\binom{2m}{m}[p(1-p)]^m\ge1$ suffices. For $0<p<1$ and
  $2b\sqrt{p(1-p)}>1$ this holds at some finite $m$ independent of $k$,
  by `budget_of_gain` and `BranchCode.Blocks.exists_block`.
* At $0<2mp\le1$ the one-block condition is equivalent to
  $b^{2m}\binom{2m}{m}p^m\ge1$ (`budget_sparse_iff`). A full marked
  set gives necessity. If $j$ more sites are needed to complete a set
  of prescribed layers there are at most $(2m)^j$ completions. In
  particular $m=1$ works at $p=1/(2b^2)$. This equivalence concerns
  the sufficient one-block test alone.

Complementing all masks preserves probability and adds a full path.
Every full path represents the same nontrivial logical phase, because
it has odd overlap with a transverse section. Thus the law on phase
cosets is invariant under translation by a fixed logical phase
(`WindowCode.hides`, `balanced_attack`). In particular every predictor
of the conjugate logical sign from the ideal syndrome has error exactly
$1/2$, and every phase correction fails modulo stabilizers with
probability at least $1/2$. This allows the decoder to know the law.
See `CSSCode.HidesPhase.predict` and `failure` in
[`PhaseSymmetry.lean`](../../FTQCLean/FT/Decoding/PhaseSymmetry.lean).

The masks and path produce deliberately correlated faults. There is
no claim of independent noise or of a specific device realizing the law.

## Verification

```sh
lake build FTQCLean.FT.Decoding.WindowNoise
```

The Lean development is by OpenAI Codex (GPT-6). No claim of priority
is intended.
