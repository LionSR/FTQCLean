# The cost of local stabilizers at every correction radius

A binary stabilizer of rank $r=n-k$ has $2^r$ possible syndromes. Write
$V_t(m)=\sum_{i=0}^t 3^i\binom mi$. Suppose the distance is at least
$2t+1$, and some nonidentity stabilizer has weight at most $2t$. Then

$$2\,V_t(n-2t)\le 2^r.$$

Negative arguments of $V_t$ are truncated to zero. The statement
includes $k=0$ and has **no minimum length**.
`StabCode.degenerate_hamming` and `StabCode.degenerate_hamming_rank`
prove both forms.

[Nemec and Tansuwannont](https://arxiv.org/abs/2306.00048),
Corollary 1, equation (18), give this result for $n\ge N(t)$ and ask
about all lengths at $t>1$. An independent [packing argument](../../FTQCLean/Stabilizer/Bounds/DegenerateHammingAll.lean)
covers all lengths at $t=1,2$ and sufficiently large lengths at every
fixed radius. It uses shadow certificates through $n=59$ at $t=2$.
The general proof below avoids that enumeration.

## What makes the bound stronger

For any patch $W$ of $s$ sites, let $b$ be the dimension of the space
of checks supported entirely on $W$. If $n-s\ge6t-1$ then

$$2^b\,V_t(n-s)\le 2^r.$$

`StabCode.local_hamming_bound` uses the actual union of supports.
The patch need not be connected. The check count is a rank, so adding
redundant generators leaves the estimate unchanged.

For example, the usual sphere bound at $n=1000$, $t=1$ requires
12 checks. One weight-one or weight-two check raises that to 13.
Twenty independent checks on at most 120 sites raise it to 32.
Conversely, any $[[1000,988,\ge3]]$ stabilizer has **every nonidentity
check of weight at least 318**. These are Lean tests in
[DegenerateHamming.lean](../../tests/DegenerateHamming.lean).
The [power-check construction](power-checks.md) makes the
twelve-check regime attainable. Check support is a structural cost.
A circuit still needs its own scheduling and fault-propagation analysis.

## Proof

1. Puncture the check space $U$ on $W$. Rank-nullity gives rank $r-b$.
   If a word commutes with all the punctured checks, extending it by
   zero gives a word of the same weight commuting with the original
   checks. Below distance it belongs to $U$ and hence projects into
   the punctured space. See `Symp.mem_map_puncture_of_weight_lt`.
2. Commutation between checks can fail after deletion. For an arbitrary
   binary symplectic subspace it suffices that the weight counts obey
   $B_j\le A_j$ for $j<2t+1$, where $B$ counts the dual and $A$ the
   original checks. `Symp.liXing` uses this inequality in the
   MacWilliams transform. The squared Lloyd polynomial and the binary
   inequalities used for [Zhang and Chen, Theorem 1](https://arxiv.org/abs/2606.15558)
   give `Symp.hamming_bound_binary` at lengths $m\ge6t-1$. This also proves
   `EAQECC.hamming_bound_of_six_mul_sub_one_le` for degenerate binary
   entanglement-assisted codes, $2^k V_t(m)\le2^{m+c}$ with $c$ ebits.
3. Taking the support of one small check proves (18) for $n\ge8t-1$.
   For $k>0$, Rains' length bound leaves only $6t-1\le n<8t-1$.
   At $t\ge3$ put $m=n-2t$. The successive shells at length $m$
   grow by at least nine, and $4m\le3n$. Thus
   $V_t(m)\le(9/8)3^t\binom mt\le(9/8)(3/4)^t V_t(n)$.
   The last factor is at most one half. At $t=2$, $V_2(11)>512$
   forces at least ten checks, enough through $n=14$. At $t=1$
   the only delicate equality is $n=5$, where the exact transform
   rules out a low-weight check. Zero logical qubits admit the
   elementary estimate $V_t(m)\le3^t2^m$ and small endpoint checks.

The all-length result concerns ordinary stabilizer codes. The
entanglement-assisted conclusion retains the length hypothesis, and
the argument for the local penalty retains it on the complement.
The inequality does not guarantee a code at every feasible point.
