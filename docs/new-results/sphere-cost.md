# Support lower bounds at growing correction radius

These new finite estimates count the total support $W$ of a generating
list for a binary stabilizer on $n$ sites with rank $r>0$ and $k=n-r$
logical qubits. They allow degeneracy, redundant checks and joint
decoding. Write $V=3^t\binom kt$ for the number of weight-$t$
Pauli words on $k$ sites. Use natural logarithms.

## From whole-run reliability to sphere packing

For a [reliable memory](memory-direct-sum.md) with $m>0$ stages, put
$A=A(k,t,p)$, the sharp local-stochastic count bound. If
$0\le\epsilon<1$, `Reliable.layer_packing` in
[FT/Memory/CheckBudget/Sphere.lean](../../FTQCLean/FT/Memory/CheckBudget/Sphere.lean) gives

$$m A (V-2^r)\le\epsilon V.$$

Even when $mA>1$ the **full** multiplier remains. Indeed the one-stage
budget is $\epsilon/m$. The single-stage law placing mass $A$ uniformly
on the $t$-subsets of $k$ free sites then forces a fraction of at
least $1-\epsilon/(mA)$ of supports to succeed with *all* their
$3^t$ labelings. Those words have distinct syndromes. This proves
`Reliable.readsLayer`. At $t\le kp$ one has $A=1$.

## A test for check weight

Assume $1\le t\le k$ and $0\le\eta<1$. Use $\eta=0$ for guaranteed
correction of $t$ errors, or $\eta=\epsilon/(mA)$ in the memory test
when $mA>\epsilon$. For any $C>0$ with $L=3k-(3+C)t>0$, set

$$B=C^{-t}+\eta+\sqrt{2\left(\log 2-\frac{\log((1-\eta)V)}r\right)}.$$

[CheckSphere.lean](../../FTQCLean/Stabilizer/CheckCost/Incidence/CheckSphere.lean)
proves `StabCode.ReadsLayer.cost`,

$$4W\ \ge\ r L \left(1-B^{1/t}\right).$$

The bound is informative for $B<1$. For example $C=2$ gives
$L=3k-5t$. The companion `ReadsLayer.deviation` controls even the
sum of the absolute deviations from $3n/4$. The [one-error
law](check-density.md) uses a tighter count for $t=1$.

## Why the cost grows

Restrict to the free sites and let $b$ be the weight there of one
check. Its signed bias on the uniform sphere is $K_t(b)/V$ for the
quaternary Krawtchouk polynomial. The [normalized
recurrence](../../FTQCLean/Quantum/Code/Enumerators/KrawtchoukBias.lean) implies
that for $0<q\le1$, $Cq\ge1$,

$$3k q+t(1-q)(3+C)\le|3k-4b|
\quad\Longrightarrow\quad |K_t(b)|/V\ge q^t.$$

This works on both sides of the central band. Jensen's inequality
combines the row estimates. A [partial injection into the binary
cube](../../FTQCLean/Binary/Boltzmann/SyndromeEntropy.lean) bounds the average
absolute bias by $B-C^{-t}$. The loss of at most an $\eta$ fraction
of the words costs at most $\eta$ per coordinate in the unnormalized
sign sums. [SphereReadout.lean](../../FTQCLean/Stabilizer/CheckCost/Incidence/SphereReadout.lean)
combines these steps without assuming commuting rows on the
restriction. Lifting to the original list can only increase its cost.
