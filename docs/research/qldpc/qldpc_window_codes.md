# How check width limits a uniform CSS threshold

With perfect syndrome and correlated local stochastic phase faults, the
rate allowing reliable minimum-weight recovery across all width-$w$
CSS codes of square-root distance scales as $1/w^2$. A family built
from sliding windows gives an obstruction at that order even for
a decoder with unlimited computation and full knowledge of the law.
The constants leave a factor of four. Here the width bounds every row
and column of each check matrix separately.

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

See [`WindowCode.lean`](../../../FTQCLean/Stabilizer/Convolutional/WindowCode.lean),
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
[`FT/Decoding/Window/Noise.lean`](../../../FTQCLean/FT/Decoding/Window/Noise.lean).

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
[`PhaseSymmetry.lean`](../../../FTQCLean/FT/Decoding/PhaseSymmetry.lean).

For a code with $k$ pairs of logical operators, suppose the **same**
law hides every basis phase. For any syndrome event $T$ and any
syndrome-dependent guess $g$, `HidesPhase.register` gives

$$
  \Pr[T,\ g(\text{syndrome})=(e\cdot X_i)_{i=1}^k]=2^{-k}\Pr[T].
$$

This follows by averaging over the $2^k$ phase translations. Each
syndrome stays fixed and precisely one translation makes the guess
correct. In particular every phase decoder succeeds with probability
at most $2^{-k}$, with equality for every consistent correction using
a full syndrome (`success_le` and `success`).

For the corresponding phase channel, the
[Pauli recovery comparison](qldpc_pauli_recovery.md) also relates
this success probability to unrestricted quantum recovery.

The masks and path produce deliberately correlated faults. There is
no claim of independent noise or of a specific device realizing the law.

## Distance balancing with selectable phase checks

The library already formalizes distance balancing for a based chain
complex in [`DistanceBalancing.lean`](../../../FTQCLean/Stabilizer/ProductCodes/Homological/DistanceBalancing.lean)
and [`DistanceBalancingCount.lean`](../../../FTQCLean/Stabilizer/ProductCodes/Homological/DistanceBalancingCount.lean).
The presentation in
[`Thickening.lean`](../../../FTQCLean/Stabilizer/ProductCodes/Homological/Thickening.lean) works
directly with CSS operators and returns the same code on based inputs
(`CSSCode.Thickening.eq_distanceBalancing`). Its purpose is to track
decoding risks, logical classes and the freedom to move checks.

Let $C$ have bit and phase check matrices $A,D$, respectively.
Let $B$ be a classical check matrix. The product has two blocks with
$n_C n_B$ and $r_A r_B$ sites, where $r$ counts check rows. Use the
usual hypergraph product bit checks for $A,B$. Use its phase checks
as well, together with copies of each row $a$ of $D$ in the first
block at columns $J_a$.

Assume $\ker A^T=0$ **or** $\ker B^T=0$. Each $J_a$ can be any
information set of $\ker B$, independently for each row. In particular,
for a repetition factor one can select any single column per row.
If $k_B>0$ then

$$
  k'=k_C k_B,\qquad d_X'=d_X(C)d_B,\qquad d_Z'=d_Z(C).
$$

See `generated`, `ofCheck_eq`, `numLogical`, `xDistance` and `zDistance`.
When $k_B=0$ the dimension formula gives no logical qubits, where
the library assigns infinite logical distance. The nonzero condition
makes explicit the use of a nonzero classical word to represent a
phase logical. These distance and dimension formulas come from
[Evra, Kaufman and Zémor, Definition 4.1 and Theorem 4.2](https://arxiv.org/pdf/2004.07935)
in the library's orientation. Compare
[Hastings, Section II and Lemma 2](https://arxiv.org/pdf/2102.10030)
for heights with a repetition factor.

The selected copies contribute exactly
$\#\{a:D_{av}\ne0,\ j\in J_a\}$ to the phase degree at $(v,j)$.
The other phase checks contribute the weight of column $j$ of $B$.
The auxiliary sites have phase degree equal to the corresponding
row weight of $A$ (`col_phase`, `col_aux`, `sparsity`).

The proof uses the following characterization. A zero-syndrome phase
operator $e$ is a stabilizer precisely when its first block, contracted
against each $y\in\ker B$, gives a phase stabilizer of $C$. Testing
the canonical words of a single information set suffices (`mem_z_iff`).
The paired logical bit operators are products $x\otimes y$, and
the logical phases occupy information columns (`basis`). The weight
lower bound follows because pairing each column with a fixed phase
logical produces a classical word. Every nonzero symbol in that word
requires a nontrivial bit operator of $C$ in its column.

For an error confined to a column $j$ with some $y_j=1$, $By=0$,
contraction against $y$ transfers any successful correction back
to $C$. Conversely, placement lifts any successful correction of $C$.
Thus the two optimal phase decoding risks agree (`recoverable_iff`),
and any logical translation symmetry lifts intact (`hides`).
The [single-column argument](qldpc_syndrome_packing.md) uses the same
maps before phase checks of $C$ are added.

## A full register of phases

Now put an independent copy of a base error law on every information
column. The columns may have different laws but must obey a common
local stochastic rate $p$. They jointly obey the **same** rate $p$.
A prescribed set of sites splits into disjoint column slices, so its
probability is bounded by the product of the individual powers of $p$.

If each law hides every base logical phase, the product law hides
all $k_C k_B$ logical phases of the thickened code. Indeed, fix the
other columns and integrate the shift in the remaining column.
That placement carries stabilizers to stabilizers, and the other
columns add a fixed word on both sides of the comparison. This gives
a symmetry of the joint law modulo the product stabilizers. The
argument works for non-identical, highly correlated laws within
individual columns.

[`ParallelPhase.lean`](../../../FTQCLean/FT/Decoding/ParallelPhase.lean)
proves these assertions in `parallel_ls`, `parallel_hides` and
`parallel_basis`. For any isometric encoder onto the code space,
`HidesPhase.quantum` and `parallel_optimum` give the exact optima
over all trace-preserving quantum decoders

$$
 \max_D F_e(D)=2^{-k_C k_B},\qquad
 \min_D \tfrac12\|\Phi_D-\mathrm{id}\|_\diamond=1-2^{-k_C k_B}.
$$

A single decoder attains both. Here $\Phi_D$ includes encoding,
the sampled Pauli channel and recovery, and $F_e$ uses a maximally
entangled input with its reference.

## Threshold as a function of width

Set $L=2m$, $M=2L$, $W=b^M$. For any integer $t\ge 1$ take
$d=tLW$ layers and balance with an open repetition code of length $tL$.
Take the first column for the extra phase checks and for the fault law.
The resulting code has

$$
  N=dW(2tL-1)\le 2d^2,\qquad k=1,\qquad d_X=d_Z=d.
$$

Its bit checks have row weight at most $2b+2$ and column weight at
most $2$. The corresponding phase bounds are $\max(4,8m)$ and
$\max(2+8m,2b)$. These are `Balanced.parameters`, `size` and `degree`
in [`FT/Decoding/Window/Threshold.lean`](../../../FTQCLean/FT/Decoding/Window/Threshold.lean).
The one-column law hides a nontrivial phase at every $t$ under the
same one-block condition (`Balanced.attack`, `Balanced.failure`).

The precise comparison uses `WindowCode.Uniform w p`. For all sufficiently
large $d$, every width-$w$ CSS code with $N\le 2d^2$ and both distances
at least $d$, and every local stochastic phase law of rate $p$, must
admit a phase-syndrome decoder with failure probability below $1/2$.

* **Sufficiency.** For $w\ge2$ and $0\le p\le1/2$ write
  $r=2(w-1)\sqrt{p(1-p)}$. At $r<1$ the minimum-weight failure bound
  $Nr^d/((w-1)d)$ vanishes uniformly. In particular $4w^2p\le1$
  suffices (`uniform_of_lt`, `uniform`). See
  [circuit counting](qldpc_syndrome_packing.md) for the proof and
  comparison with [Dumer, Kovalev and Pryadko, Theorem 2](https://arxiv.org/pdf/1412.6172).
* **Obstruction.** For each $c>1$, at all sufficiently large integer
  widths $w$, `Uniform w p` fails whenever $w^2p\ge c$
  (`eventually_not_uniform`). Choose $1<r<c$ and fix $m$ so
  $r^m\binom{2m}{m}\ge4^m$. For $b=\lfloor(w-2)/2\rfloor$ and
  $p_0=c/w^2$, eventually $(2b)^2p_0\ge r$ and $2mp_0\le 1$.
  Thus the sparse one-block test holds at $p_0$, independently of $t$.
  For a small finite choice, $m=1$ works at $p=1/(2b^2)$
  with width $2b+2$ for every $b\ge4$ (`not_uniform_small`).

The order of quantifiers matters. First fix $w$, then let $d$ grow.
Constants in the required size can depend strongly on $w$. The bounds
do not determine a sharp leading constant, a threshold for a particular
family under independent noise, or a runtime guarantee for the
minimum-weight optimization.

## Linking strips at the checks of an outer CSS code

There is a different way to combine a strip with a code. Give each
site of an arbitrary outer CSS code $C$ its own strip. For each outer
bit check $x$, choose a layer $t_x$. At this layer repeat the outer
check separately for **each** register value $s$. Keep all internal bit
checks. Call a word $e$ with zero combined bit syndrome a phase
stabilizer precisely when the list of wire parities is in $C_Z$.

The code parameters are exact for every choice of layers, with no
independence assumption on the rows. For an outer code on $N$ sites
with $k$ logical qubits, the result has

$$
    N'=n b^M N,\qquad k'=k,\qquad
    d'_X=b^M d_X,\qquad d'_Z=n d_Z.
$$

The combined bit checks have row weight at most $\max(2b,r)$ and
column weight at most $2+c$ for outer row and column weights $r,c$.
See [`LinkedWindows.lean`](../../../FTQCLean/Stabilizer/Convolutional/LinkedWindows.lean),
`numLogical`, `basis`, `xDistance`, `zDistance` and `checks_rows`. This
description alone does not bound the phase-check weights.

* Inside the bit kernel, parity in a wire is the same at each layer.
  Summing the checks at $t_x$ over $s$ proves that the list of parities
  has zero outer syndrome. Conversely one may use any fixed state for
  a longitudinal path in each active wire. More generally one can take
  any collection of paths synchronized at each check, meaning they have
  a common state at $t_x$ on wires incident to $x$ (`path_kernel`).
  Reading and lifting are inverses modulo stabilizers (`reduce`).
* Each occupied outer phase bit requires a phase error in every layer.
  For bit distance, sum an operator along the constant path of state
  $s$ in each wire. A nontrivial bit operator gives a nontrivial outer
  bit operator for **every** $s$. These paths are disjoint. The two
  lower bounds are attained by the longitudinal paths and transverse
  sections applied to minimum outer logical representatives.

### Sparse phase checks for linked strips

Suppose the intervals $[t_x,t_x+M)$ of checks on the same wire are
disjoint. If the outer phase matrix has row and column weights at most
$a$ and $h$, respectively, [`WindowChecks.lean`](../../../FTQCLean/Stabilizer/Convolutional/WindowChecks.lean)
gives explicit phase generators of weights at most

$$
   w_Z' \le \max(8M,na), \qquad q_Z' \le 2M(1+2r+4M)+h .
$$

Here $r$ bounds the original bit row weight. In particular the phase
weights have no factor $b^M$. Use the straight lift of each phase row
and three kinds of combinations of strip moves.

1. Keep a move if no check on its wire sees its absolute position.
2. Otherwise pair the move with the same move on another wire of the
   unique check that sees it.
3. At any one check on one wire, take the four moves around a square
   of the state register, using any two positions in the check interval.

Each strip move occurs in at most $1+2r+4M$ combinations. For a
specified corner of a square, the second register digit determines the
whole square. Each site occurs in at most $2M$ strip moves. The row
index types contain inactive zero rows so that the matrix definitions
require no preprocessing. Dropping zero rows gives at most $N' q_Z'$
phase checks by counting incidences.

For completeness take the dot products of a bit word with every
strip move. At an active position they are independent of the wire
by the pair condition. For each coordinate $d$ they have the form
$\Delta_d F_d(s)=F_d(s)+F_d(s+e_d)$, where $F_d$ is a sum over
layers seeing that position. The squares assert equality of the mixed
differences. This alone would miss periods on a torus. The separate
primitives $F_d$ ensure that all periods vanish. The lemma `integrate`
combines the primitives one coordinate at a time. Subtracting the
resulting linear combination of linked bit rows makes the word
orthogonal to **every** strip move. By duality the mixed rows span
exactly the strip moves in the kernel of the link matrix (`mix`,
`inner_span`). Lifting the readout accounts for the remaining outer
phase stabilizers (`generated`). The bounds are `generators_rows` and
`generators_cols`.

The use of separate layers for incident checks is related to
[Hastings, Lemma 2 and Choosing Heights](https://arxiv.org/pdf/2102.10030)
and [Sabo et al., equations (12)–(17) and Figure 3](https://arxiv.org/pdf/2402.05228).
Those constructions retain checks at selected heights of a repetition
product. Here every selected layer carries checks separately at all
register states, and the paired and square moves repair commutation
with these additional constraints. This application seeks controlled
sparsity while multiplying both distances. The formulas can increase
check weight and the overhead can be very large.

### Synchronizing paths while keeping labels private

Suppose each bit check is assigned one of $q$ colors with each color
class supported on disjoint sets. Assign distinct ports $a=0,\ldots,r-1$
to its incident wires. Greedy coloring works for $q=r(c-1)+1$
([`FT/Decoding/Window/Schedule.lean`](../../../FTQCLean/FT/Decoding/Window/Schedule.lean),
`Layout.exists_layout`).

Write $b=2^\kappa h$, where $\kappa,h\ge 1$. Use blocks of $L$ layers,
$T=\kappa L$, $M=(2r+2)L$, $B=2rT+2$, $n=qBL$. At color $i$ put the
checks at layer $t_i=(iB+1)L$. Each wire in each block gets its own
label with $T-1$ bits and $L-1$ symbols of size $h$. Thus a label has
exactly $b^L/(2h)$ possibilities (`label_card`).

Here is the packing argument. A position of the infinite string
contains $\kappa$ consecutive bit slots. Identify corresponding slots
on wires of the same check throughout its window. Relative to the
anchor $\kappa t_i$, assign each block $0\le j<B$ a string of $T-1$
slots, starting at

$$
 \begin{cases}
   T+(2a+j)T & j<2,\\
   \kappa M+(j-2)(T-1) & j\ge 2.
 \end{cases}
$$

The first two blocks fit by the distinct ports. The remaining blocks
are private, ending just at the next anchor since
$\kappa M+(B-2)(T-1)=BT$. No two requests coincide after the
identifications (`key_injective`). Each layer in the block sees the
whole string (`slot_visible`). To store each of the $L-1$ extra
symbols, use one of the disjoint runs of $\kappa$ slots in the
string. Exactly one slot in a run starts an alphabet symbol. Put the
extra symbol there. Thus the resulting paths obey the strip checks,
agree at the links, and a state observed anywhere in a block determines
the full label on that wire and block (`route`, `synced`,
`determined`). The paths may use other blocks' data as well.

### A single phase channel on all the logical qubits

Choose $L=2m$ and give each block of each wire an independent uniform
label. Independently select a uniform $m$-subset of its $2m$ layers.
Place faults at the selected states along the synchronized paths.
[`FT/Decoding/Window/Channel.lean`](../../../FTQCLean/FT/Decoding/Window/Channel.lean),
`Layout.attack`, proves the following finite criterion. If

$$
  0 < 2mp \le 1, \qquad
  \binom{2m}{m} (b^2p)^m \ge 2h,
$$

then the law is local stochastic at rate $p$. For every encoder onto
the code space the **maximum** entanglement fidelity of an unrestricted
quantum recovery is $2^{-k}$ and the **minimum** half diamond distance
from the identity is $1-2^{-k}$. One recovery attains both. Here $k$
counts logical qubits, while $\kappa$ counts bits per alphabet symbol.

To see the local stochastic property, any achievable prescribed set
of sites has at most one site per wire and layer. Each touched block
fixes its label, costing a factor $2h/b^L$. It also requires a known
subset of its mask. Multiply those bounds over blocks. The second
inequality is the exact balanced-mask budget at this label size
(`MaskBudget.sparse_iff`, `Layout.budget`). The local stochastic
conclusion is sufficient, since prescribing a site can constrain other
blocks too (`MaskBudget.assigned`).

Complementing the masks of every block of every wire in an outer
logical phase preserves the weight and adds the corresponding path.
The path is equivalent to the straight lift modulo stabilizers. Every
phase in a full basis is thus hidden simultaneously (`Layout.hides`,
`Layout.register`). The quantum claim follows by
[optimal recovery of Pauli channels](qldpc_pauli_recovery.md).
The channel is a correlated mixture of physical phase errors. We make
no independent-noise claim.

### A transformation for all large check widths

Fix a common bound $u>0$ on both row and column weights in both
bases of an arbitrary CSS code. Fix $c>1$. Then there are constants
$M,K$ such that for every sufficiently large $w$ one can choose
$2b\le w$ and $1\le n\le K\log_2 w$, uniformly over all outer codes
of width $u$, so that the linked code has

* all four row and column bounds at most $w$,
* length $N n b^M$, the original $k$ logical qubits, and distances
  $b^M d_X,n d_Z$,
* one local stochastic phase law at rate $c/w^2$ with all phases
  hidden and exact optimal quantum recovery fidelity $2^{-k}$.

See [`FT/Decoding/Window/Compiler.lean`](../../../FTQCLean/FT/Decoding/Window/Compiler.lean),
`WindowCode.Linked.eventually_transfer`, `Transfer`, `wire_card` and
`Hidden.attained`. At fixed $w$ the size multiplier is independent of
length. Thus, for example, an asymptotically good outer CSS family
would retain positive rate and linear distance, with new constants
depending on $w$. This implication takes the outer family as input.

Choose an integer $D$ and a real $a>1$ such that $a(D+1)^2\le cD^2$.
Choose $m\ge4$ so $a^m\ge4Dm$. For every large $w$ take
$\kappa=\lfloor\log_2(w/(2D))\rfloor$ and
$h=\lfloor w/2^{\kappa+1}\rfloor$. Then $D\le h<2D$ and
$2b/w\ge D/(D+1)$. At $p=c/w^2$ this gives $(2b)^2p\ge a$, so
$\binom{2m}{m}\ge4^m/m$ suffices for the budget above. Here
$L=2m$, $r=u$ and $q=u(u-1)+1$ are fixed. The only phase bound
that grows with $w$ is the lifted row weight $un=O(\log w)$.
The overhead is polynomial in $w$, but both the degree and the
minimum width for the guarantee can be very large.

### Unconditional positive rate and a prescribed distance prefactor

For every integer $g\ge 1$ and real $c>1$ there are constants $K,M$
such that, for all sufficiently large fixed $w$ and every $w^2p\ge c$,
there are arbitrarily large width-$w$ CSS codes with

$$
    \frac{k}{N}\ge\frac{1}{K\lfloor\log_2 w\rfloor w^M},\qquad
    d_X,d_Z\ge d,\qquad d^2\ge gN,
$$

and a local stochastic phase law of rate $p$ with the **same** optimal
fidelity $2^{-k}$ and half diamond error $1-2^{-k}$. In particular the
optimal fidelity vanishes exponentially in length at each fixed width.
See `Obstruction` and `positive_rate` in
[`FT/Decoding/Window/Families.lean`](../../../FTQCLean/FT/Decoding/Window/Families.lean).
The lower bound on rate deteriorates with width. Choosing $g$ changes
the required width and the constants. This does not prove growth
faster than $\sqrt N$ at one fixed width.

1. Extract independent check rows from two classical codes supplied
   by `LinearCode.exists_good_config`, of lengths $400x$ and $400y$.
   They have rate at least $1/2$, relative distance at least $1/200$,
   row weight at most $16$ and column weight at most $8$. Their
   [Tillich–Zémor product, Theorem 15 and Lemmas 16–17](https://arxiv.org/pdf/0903.0566)
   has width at most $24$, length at most $200000xy$, at least
   $40000xy$ logical qubits and distances at least $2y,2x$ in the
   two sectors (`classical_block`, `rectangular`).
2. The finite CSS Gilbert–Varshamov bound gives a
   $[[32s,16s,\ge s]]$ inner code. Use
   $\sum_{j<s}\binom{32s}{j}\le 17^{32s}/16^{31s}\le 2^{7s}$.
   See `volume`, `inner_block` and
   [Calderbank–Shor, Section IV](https://arxiv.org/pdf/quant-ph/9512032)
   for the counting principle.
3. Interleave $16s$ copies of the product, one qubit per copy per
   inner block. Compare [Yamasaki–Koashi, Appendix B and Theorem 3](https://arxiv.org/pdf/2207.08826v3).
   We use lower bounds on the distances. Each outer check is lifted
   separately through each logical vector. A site participates in
   at most $24\cdot 16s$ lifted checks and at most $32s$ inner checks
   per basis. Lifted row weights are bounded by $24\cdot 32s$.
   The resulting width is at most $768s$ (`Sparse.interleave`, `outer`).
4. Fix $s=1600000g+1$ and apply the transformation above at input
   width $768s$. Once $w,b,M,n$ are fixed, take $x=b^Mt$, $y=nt$
   for an arbitrary positive integer $t$. Write $F=nb^M$. After
   linking, $N\le 6400000F^2t^2s$, $k\ge640000Ft^2s$, and both
   distances are at least $2Fts$. These yield the claimed bounds
   (`obstruct`).

Both counting steps are existence arguments. The construction of
checks and noise from the chosen codes is specified, but no efficient
selection algorithm for the codes is required or proved here.

## Verification

```sh
lake build FTQCLean.FT.Decoding.Window.Threshold FTQCLean.FT.Decoding.ParallelPhase
lake build FTQCLean.FT.Decoding.Window.Families
```

The Lean development is by OpenAI Codex (GPT-6). No claim of priority
is intended.
