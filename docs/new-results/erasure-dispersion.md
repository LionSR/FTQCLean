# Fixed-error dispersion for the unassisted quantum erasure channel

Consider independent flagged qubit loss at a fixed probability $0<p<1/2$. Use the [channel and fidelity conventions of the exponential converse](erasure-strong.md). The capacity formula of Bennett, DiVincenzo and Smolin gives the leading rate $q=1-2p$. The [growing precision argument](erasure-width.md) requires the target infidelity to decrease. Here **the target stays fixed**, anywhere strictly between zero and one. The following results describe the Lean development and make no claim of priority.

## Results

Let $v=p(1-p)$, $Q(x)=\Pr[Z>x]$ for a standard normal $Z$, and $z=Q^{-1}(\varepsilon)$ for $0<\varepsilon<1$. Use entanglement infidelity for a maximally mixed input. All optimizations allow arbitrary trace-preserving quantum encoders and decoders, without feedback or preshared entanglement.

* **Transition.** For $n\to\infty$ and $0\le k\le n$, if $(nq-k)/(2\sqrt{nv})\to x$ then the infimum error tends to $Q(x)$. See `Capacity.Erasure.error_limit` in [Quantum/Channel/Erasure/CDF.lean](../../FTQCLean/Quantum/Channel/Erasure/CDF.lean).
* **Maximum logical payload** at error at most $\varepsilon$, by `Capacity.Erasure.payload_limit` in [Quantum/Channel/Erasure/Dispersion.lean](../../FTQCLean/Quantum/Channel/Erasure/Dispersion.lean),

  $$k_*(n)=nq-2\sqrt{nv}\,z+o(\sqrt n).$$

* **Minimum physical width** at the same target, by `Capacity.Erasure.width_limit` in [Quantum/Channel/Erasure/FixedWidth.lean](../../FTQCLean/Quantum/Channel/Erasure/FixedWidth.lean),

  $$n_*(k)=\frac kq+2\sqrt{\frac{kv}{q^3}}\,z+o(\sqrt k).$$

For example, moving from loss $1/3$ to $1/4$ changes the capacity term from $3k$ to $2k$ and the fluctuation coefficient from $2\sqrt{6k}$ to $\sqrt{6k}$. The saving is $k+\sqrt{6k}\,z+o(\sqrt k)$. See the [Lean test](../../tests/ErasureDispersion.lean). A positive quantile corresponds to an error target below one half.

## Finite comparison

Write $T(t)=\Pr[J>t]$ for $J\sim{\rm Bin}(n,p)$, $m=(n-k)/2$, and $e_*$ for the optimal error. Define

$$r=\frac p{1-p},\qquad A=\frac{16e n}{r},\qquad
u=2+\left(\frac{\log A}{-\log r}+2\right)\log A,\qquad h=\frac{u}{2\log 2}.$$

For every $n\ge1$ and $k\le n$, `Capacity.Erasure.binomial_bounds` proves

$$T(m+h)-\sqrt{3/A}\ \le\ e_*\ \le\ T(m-h)+1/A.$$

The upper bound is witnessed by a code. The lower bound holds for each code even without $k\le n$. Both use the full weight of the binomial tail. This matters at fixed error, where the quarter factor of the elementary finite converse would change the answer. For the upper bound, average $\min(1,4^{J-m})$ over erasures as in the weighted stabilizer proof. The summand is at most $1/A$ below $m-h$.

## Why the lower bound pays the full tail

1. Use the common-space recovery vectors $v_S$ of the [strong converse](erasure-strong.md) for each lost set $S$. Preserve only patterns with $|S|>m+h$ and set the other vectors to zero. Call the result $w_S$. If $M=2^k$, the contribution of the retained patterns to fidelity is at most $\|\mathbb E w_S\|/M^{3/2}$. We have $\|w_S\|^2\le M^3$.
2. For two retained patterns the common seen dimension is $2^{n-|S|-|H|+|S\cap H|}$. Consequently

   $$|\langle w_S,w_H\rangle|\le M^3 e^{-u}2^{|S\cap H|}.$$

   This prices only the common **lost** sites. The inequality holds automatically if either vector is zero. See [Quantum/Channel/Erasure/Trim.lean](../../FTQCLean/Quantum/Channel/Erasure/Trim.lean).
3. Form the Gram polynomial from the earlier proof using the diagonal coupling, in which the paired letters agree. Its value at zero is the squared norm of the mean. The circle bound remains $M^3$. On the real interval $[-r,-r+r/(n+1)]$, the interpolation is a probability law. At $t=-r$ it has disjoint erasures, and at $t=-r+x$ the probability of two erasures on one coordinate is $p(1-p)x$. Thus the expected value of $2^{|S\cap H|}$ there is at most $e^2$, independently of $n$. See [Quantum/Channel/Erasure/Window.lean](../../FTQCLean/Quantum/Channel/Erasure/Window.lean). The negative argument lies **inside** the unit disk because $p<1/2$.
4. Sample this interval at resolution $j=\lfloor\log A/(-\log r)\rfloor+1$. The interpolation inequality bounds the square of the retained fidelity by

   $$r^j + 2 A^j e^{2-u}\ \le\ 3/A.$$

   The remaining patterns contribute at most their probability. This proves the finite converse. [Quantum/Channel/Erasure/Slack.lean](../../FTQCLean/Quantum/Channel/Erasure/Slack.lean) proves both the cost bound and $h/\sqrt n\to0$.

## Taking the limit and inverting it

[FiniteCLT.lean](../../FTQCLean/ForMathlib/Analysis/FiniteCLT.lean) turns a finite weight table into an atomic probability law. The characteristic function on words factors into a power of the one-letter characteristic function. Mathlib's [characteristic-function limit](https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/Mathlib/Probability/CentralLimitTheorem.lean#L65-L88) and the continuity theorem give convergence to the standard normal for centered, normalized variables. [NormalTail.lean](../../FTQCLean/ForMathlib/Analysis/NormalTail.lean) proves convergence on upper intervals by the null boundary criterion, continuity and strict decrease of the Gaussian tail, and the squeeze for moving thresholds. [Quantum/Channel/Erasure/Normal.lean](../../FTQCLean/Quantum/Channel/Erasure/Normal.lean) applies these lemmas to the actual erasure weights.

The finite comparison now gives the transition. For inversion the proof uses the stronger uniform statements `feasible_above` and `feasible_of_above`. At any position strictly below the target quantile every sufficiently large block fails, and at any position strictly above it a code exists. Squeeze the attained payload against its infeasible successor, or the attained minimum length against its infeasible predecessor. This accounts for rounding and does not require the infimum of error at each fixed size to be attained.

The comparison has a logarithmic-squared shift in the binomial count. No bound on the optimal third-order coefficient or on the cost of implementing recovery follows. The Gaussian formulas are limits. For small blocks use the finite integer tests.
