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

## Verification

```sh
lake build FTQCLean.Stabilizer.WindowCode
```

The Lean development is by OpenAI Codex (GPT-6). No claim of priority
is intended.
