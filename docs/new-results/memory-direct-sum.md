# An exact reduction to one block-round

Consider the [perfect-syndrome memory model](memory-sizing.md). Fix
the code and its measured checks. Use $m>0$ block-rounds, in any
order and assigned to any blocks, with $0\le p\le 1$ and $\epsilon<1$.
The decoder may process all syndrome increments together. Success is
required only on the final logical Paulis.

[FT/Memory/CheckBudget/DirectSum.lean](../../FTQCLean/FT/Memory/CheckBudget/DirectSum.lean) proves
`StabCode.Memory.reliable_iff_singleStage`,

$$\text{whole-run risk at most }\epsilon
\quad\Longleftrightarrow\quad
\text{single-stage risk at most }\epsilon/m.$$

Both guarantees must hold against **every** local-stochastic law
and labeling, with a fixed deterministic decoder. This is a new
calculation in Lean. It allows arbitrarily correlated marks.
It makes no assertion about the optimum decoder under a fixed
distribution such as independent depolarizing noise.

## Why a joint decoder cannot improve the guarantee

For a given decoder a mark set is bad if *some* supported assignment
of Paulis defeats it. The quantifier over labelings lets the adversary
choose a separate witness on each bad mark set.

[DisjointRisk.lean](../../FTQCLean/FT/Noise/Risk/DisjointRisk.lean) proves
`IsLocalStochastic.EventBudget.unnormalized`. Testing a risk bound below
one only requires nonnegative measures satisfying the superset
constraints on **nonempty** sets. Restrict a test measure to the event.
If the remaining mass exceeds one, normalize down to a law whose event
has probability one. Otherwise put the unused mass at the empty set.

Restrict the joint decoder to one active stage and take its correction
on that stage's block. A bad set for this restricted decoder is a bad
set for the joint decoder. Superpose one test measure per stage. A
nonempty set of locations can receive superset mass from at most one
stage. The sum of these separate risks must therefore be at most
$\epsilon$. Some restricted decoder has risk at most $\epsilon/m$
against all single-stage laws. Conversely reuse that decoder on each
increment, add the corrections on each block and apply the union bound.
The proof gives the actual transformation in both directions.

## Exact distance test in a low-noise window

A single bad set of size $t$ can carry mass $p^t$ at one stage.
Hence $\epsilon<mp^t$ forces correction of every error of weight
at most $t$, removing the previous factor two in this test.
With $A(n,t,p)$ the [optimal factorial-moment bound](memory-sizing.md)
and $0\le t<n$, `reliable_iff_distance` gives

$$m A(n,t+1,p)\le\epsilon<mp^t
\quad\Longrightarrow\quad
(\text{reliable}\ \Longleftrightarrow\ d\ge 2t+1).$$

For example the [1,000-qubit joint optimum](light1000.md)
now holds throughout the enlarged interval. The same argument
[prices individual checks](sphere-cost.md) when only a fraction
of a weight layer must be decoded.
