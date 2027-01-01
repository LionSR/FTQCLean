# The check fraction of a reliable quantum memory

Consider the [perfect-syndrome memory model](memory-sizing.md) with $m\ge1$ block-rounds, $n$ physical qubits per block, $r$ independent checks and $k=n-r\ge1$ logical qubits. A single decoder has to attain whole-run failure probability at most $\varepsilon$ for **every** local-stochastic mark law of rate $p$ and every Pauli labeling of the marks. It may process all syndrome increments together. The order and assignment of the stages to blocks are arbitrary.

## The optimum to additive order $p$

Let $f_*$ be the infimum of $r/n$ over all feasible binary stabilizer blocks, allowing the length to vary. Set $b=\lfloor\log_2(1/p)\rfloor$. For $b\ge16$, $p>0$, $0<\varepsilon<1/2$ and $2\varepsilon<mp$,

$$p(b-5)\ \le\ f_*\ \le\ p(b+11).$$

The width of the interval is $16p$. Consequently

$$\frac{f_*}{p\log_2(1/p)}\longrightarrow 1\qquad(p\downarrow0).$$

[FT/Memory/CheckBudget/Fraction.lean](../../FTQCLean/FT/Memory/CheckBudget/Fraction.lean) proves `fraction_bounds` and `fraction_limit`, including varying stage sets, assignments and budgets. The condition $2\varepsilon<mp$ excludes the case where one could use a short unencoded block. The upper bound alone works at any $0<\varepsilon<1$. The proof gives an explicit feasible length, `fractionPlan`. Existence of the code uses averaging.

## A test that works even with degeneracy

Write $A(k,t,p)=\min_{0\le j\le t}\binom{k}{j}p^j/\binom{t}{j}$. Then `Reliable.pauli_layer` gives, for $0\le p\le1$, $\varepsilon<1/2$ and $t\le k$,

$$3^t\binom{k}{t}\ge 2^{r+1}
\quad\Longrightarrow\quad m A(k,t,p)\le2\varepsilon.$$

[FreeSites.lean](../../FTQCLean/Stabilizer/CheckCost/Priority/FreeSites.lean) removes the qubits meeting an information set of the stabilizer and keeps $k$ of the remaining qubits. No two Pauli words there are equivalent modulo the stabilizer. At fixed background, successful words in one round must have different syndromes. Thus a weight-$t$ support on which **every** labeling succeeds consumes $3^t$ of the $2^r$ syndromes. At least half the supports in the layer admit an adversarial labeling. [FT/Memory/CheckBudget/PauliLayer.lean](../../FTQCLean/FT/Memory/CheckBudget/PauliLayer.lean) and [UniformLayer.lean](../../FTQCLean/FT/Noise/Models/UniformLayer.lean) turn this into an attack on one random block-round, with the exact factorial-moment mass before saturation. [FT/Memory/CheckBudget/Layer.lean](../../FTQCLean/FT/Memory/CheckBudget/Layer.lean) also proves the version with just fixed $X$ errors when $\binom{k}{t}\ge2^{r+1}$.

## How to use a limited check budget

Let $a$ be the number of sites per check allowed by the rate target $1-1/a$ and $w=\lfloor\log_2 a\rfloor\ge4$. Use natural logs unless a base is shown. Set

$$b_-=w+\lfloor\log_2 w\rfloor-2,\quad b_+=w+\lceil\log_2 w\rceil+9,
\quad g_-=(a-1)b_-,\quad g_+=ab_+.$$

Write $Z=\log(m/\varepsilon)$ and $D_g=gD(1/g\|p)$, using binary relative entropy in nats.

* **Necessary.** Under the hypotheses for the optimum above, with $8\varepsilon<m$, any feasible block must have $g_-p<1$ and
  $$n\ \ge\ ab_-\frac{Z+2\log(g_-p)-\log8}{D_{g_-}}.$$
  [FT/Memory/BlockSize/RateLower.lean](../../FTQCLean/FT/Memory/BlockSize/RateLower.lean), `AtDensity.threshold` and `AtDensity.entropy_cost`, use the layer at $\lfloor r/b_-\rfloor+1$ and [CountStep.lean](../../FTQCLean/FT/Noise/TailBounds/CountStep.lean). These conclusions also hold without the restriction $b\ge16$, for $0<p\le1$.
* **Sufficient.** For $0<p<1/g_+$ and $0<\varepsilon<1$, [FT/Memory/BlockSize/RateUpper.lean](../../FTQCLean/FT/Memory/BlockSize/RateUpper.lean), `collision_plan_works`, certifies
  $$n=g_+\left\lceil\frac{Z+\log2}{\min(D_{g_+},\log(3/\sqrt p))}\right\rceil.$$

The sufficient rule controls the total mass of errors that can actually fail. [WeightedCollisions.lean](../../FTQCLean/Stabilizer/ErrorStructure/Erasure/WeightedCollisions.lean) counts pairs of Pauli words with a nontrivial logical difference. A tilted weight enumerator bounds the number of small errors with a competing word of equal or smaller weight. [FT/Memory/BlockSize/Collisions.lean](../../FTQCLean/FT/Memory/BlockSize/Collisions.lean) combines that estimate with the exact count tail above a cutoff. In particular, `collision_code` gives one code on $gs$ qubits with $Ls$ checks when $67g\le2^L$, $1<g$, $L<g$ and $s\ge1$. It works simultaneously at every $0\le p\le1$, with risk at most

$$m\left(A(gs,s+1,p)+\max\{\sqrt p/3,gp\}^{s}\right).$$

For finite sizing one can frequently do better. [FT/Memory/CheckBudget/Truncated.lean](../../FTQCLean/FT/Memory/CheckBudget/Truncated.lean), `stores_of_partialBall`, gives a code at the required budget if $k\le n$, $s<n$ and

$$m\left[A(n,s+1,p)+\frac1{2^{n-k+1}}
     \left(\sum_{j=0}^s\binom nj(3\sqrt p)^j\right)^2\right]\le\varepsilon.$$

The extra factor of two in the denominator comes from charging both orientations of a pair. The chosen minimum-weight correction succeeds on itself, so the reversed pair cannot be charged a second time.

## A 99% rate example

[MemoryRate.lean](../../tests/Memory/Rate.lean) uses $m=10^{12}$, $p=10^{-4}$, $\varepsilon=2^{-40}$ and requires $k/n\ge0.99$.

| Result | Physical qubits per block | What the number means |
| --- | ---: | --- |
| `necessary` | $\ge57{,}200$ | Any stabilizer code with any joint decoder |
| `truncated` | $79{,}600$ | Suffices for at least $78{,}804$ logical qubits |
| `fits` | $98{,}600$ | Simpler uniform certificate with $97{,}614$ logical qubits |
| `gv_requires` | $\ge218{,}400$ | Any solution to the two inequalities in `stores_of_volume` |

Thus the true minimum is in $[57{,}200,79{,}600]$ (`interval`). The sufficient length is **63.6% smaller** than the lower bound on the Gilbert–Varshamov distance-and-tail design rule. That comparison fixes a minimum rate and whole-run risk, allowing the payload to change. It is a reduction in the required block granularity. It gives no reduction of 63.6% at fixed payload. None of these storage estimates accounts for check measurement circuits, classical runtime or ancillas.
