# Minimum width of a quantum memory with independent erasure

Use the [unassisted qubit erasure model](erasure-strong.md). A memory has $n$ physical qubits and $k$ logical qubits. Each physical qubit is lost independently with probability $p$, with a visible flag. The entire block must have entanglement infidelity at most $2^{-l}$. All logarithms in the formulas below are natural. The width counts the physical data qubits.

The prior capacity result gives a leading rate at fixed $p$, asymptotically vanishing error. It does not price a prescribed growing precision. Here we optimize over **all** trace-preserving quantum encoders and decoders. The upper bounds come from a random stabilizer existence proof. These are mathematical sizing laws with no assumption of an efficient implementation.

## A finite sizing formula

For $0<p<1/2$ put

$$q=1-2p,\quad x=(l+1)\log 2,\quad b=\sqrt{2p(1-p)x},\quad c=k+x+l+1.$$

The following whole number of physical qubits is sufficient,

$$N_{\rm up}=\left\lceil\left(\frac{b+\sqrt{b^2+qc}}{q}\right)^2\right\rceil.$$

This is the first integer satisfying the sufficient margin in [Quantum/Channel/Erasure/Margin.lean](../../FTQCLean/Quantum/Channel/Erasure/Margin.lean). The equivalence follows by solving a quadratic in $\sqrt n$, including the sign condition after squaring. The Lean declarations `Capacity.Erasure.provision_le`, `provision_valid` and `minimum_valid` in [Quantum/Channel/Erasure/Block.lean](../../FTQCLean/Quantum/Channel/Erasure/Block.lean) give the guarantee and attainment of the optimum $N_*$. For a single finite job the layer-sensitive integer test in [Quantum/Channel/Erasure/Sizing.lean](../../FTQCLean/Quantum/Channel/Erasure/Sizing.lean) can be much tighter. The [example](../../tests/ErasureSizing.lean) proves $1080\le N_*(1000,40,1/100)\le1086$.

## Sharp leading corrections

Here $\sim$ means the ratio tends to one. Along any sequence with $0<p\le p_0<1/2$, $l\to\infty$ and $l=o(kp(1-p))$, both $N=N_*$ and $N=N_{\rm up}$ satisfy

$$N-\frac{k}{q}\ \sim\ 2\sqrt{\frac{2 k p(1-p)l\log 2}{q^3}}.$$

The result includes noise rates tending to zero. It proves asymptotic optimality of the **additional** qubits beyond $k/q$. In the dual problem with $n$ specified and $l=o(np(1-p))$, the minimum redundancy $R_*$ satisfies

$$R_* - 2np\ \sim\ 2\sqrt{2np(1-p)l\log 2}.$$

The Lean results are `Capacity.Erasure.physical_scaling` in [Quantum/Channel/Erasure/Scaling.lean](../../FTQCLean/Quantum/Channel/Erasure/Scaling.lean) and `Capacity.Erasure.Moderate.optimal` in [Quantum/Channel/Erasure/Fluctuation.lean](../../FTQCLean/Quantum/Channel/Erasure/Fluctuation.lean).

## Near half erasure

Allow $p\to1/2$ from below, $l\to\infty$, and any $k\ge1$, even one logical qubit. If $kq/l\to u$ is finite, then for **both** widths

$$\frac{q^2N}{l}\ \longrightarrow\
\left(\sqrt{\frac{\log 2}2}+\sqrt{\frac{\log 2}2+u}\right)^2.$$

In particular $N\sim 2(\log 2)l/q^2$ when $kq=o(l)$. The proof in [Quantum/Channel/Erasure/Half.lean](../../FTQCLean/Quantum/Channel/Erasure/Half.lean) uses the exact positive quadratic root and `Capacity.Erasure.half_moderate`. Near this threshold, growing precision forces $l=o(N_*)$ even at fixed payload. To see why, the fair erasure law assigns probability at least $1/2$ to the excess-loss event $2J+k>n$ by complementation. At rate $p$, each pattern has at least $(2p)^n$ times its fair weight. The finite converse gives $2^{-l}\ge (2p)^n/8$.

The excess ratio of the two prescriptions tends to one even without a limit for $kq/l$, provided $l=o(N_*p(1-p))$ and $l\to\infty$. This is `Capacity.Erasure.minimum_excess_ratio` in [Quantum/Channel/Erasure/Width.lean](../../FTQCLean/Quantum/Channel/Erasure/Width.lean).

## Proof of the lower correction

Let $V=np(1-p)$, $y=(l-3)\log 2$, $B=\sqrt{2Vy}$, $a=2\sqrt{V+B}$. At $k\ge1$, $n\ge1$, $l\ge4$, $0<p<1$, every code meeting the target satisfies

$$n-k\ge 2np+2B-4a-2py.$$

Here is the change-of-measure argument in [BernoulliShift.lean](../../FTQCLean/ForMathlib/Analysis/BernoulliShift.lean) and [Quantum/Channel/Erasure/Tilt.lean](../../FTQCLean/Quantum/Channel/Erasure/Tilt.lean).

1. Increase the expected count by $z=(B-a-py)_+$ and write $r=p+z/n$. Then $r<1$ and $nr(1-r)\le V+B$. Under rate $r$ a band of radius $a$ around $nr$ has mass at least $1/2$ by Chebyshev.
2. At a count $j$, the log likelihood ratio of rate $r$ to rate $p$ is $nD(r\Vert p)+(j-nr)\lambda$, where $\lambda=\log(r(1-p)/(p(1-r)))$. The elementary logarithm inequality gives $\lambda\le(r-p)/(p(1-r))$. Differentiating the relative entropy in $r$ gives the same log odds, so $D(r\Vert p)\le(r-p)^2/(2p(1-r))$.
3. On the entire band the log likelihood ratio is bounded above by $(z^2/2+az)/(np(1-r))<y$. For $z>0$ the strict inequality follows by expanding $(z+a+py)^2=B^2$. This pays for the full band without losing a factor polynomial in $n$.
4. If $n-k<2(nr-a)$, that band lies in the excess-loss event. The finite converse would give infidelity strictly larger than $e^{-y}/8=2^{-l}$. Substituting the shift gives the claimed bound.

For minimum width, the sufficient rule must fail at $N_*-1$. This bounds the redundancy at $N_*$ from above with less than one extra qubit of slack. Normalizing the two inequalities by $\sqrt{Vl}$ gives the same limit $2\sqrt{2\log 2}$. The same proof works at $N_{\rm up}$. To compare the excesses uniformly let $E(N)=N-k/q$ and $g(N)=qE(N)/\sqrt{Np(1-p)l}$. Eventually both excesses are positive and

$$\left(\frac{g(N_*)}{g(N_{\rm up})}\right)^2\le
\frac{E(N_*)}{E(N_{\rm up})}\le 1.$$

This finishes the comparison even when $q$ tends to zero. The large-precision limits do not assert a normal approximation for fixed $l$, and none of the width laws assigns a cost to implementing the selected code or recovery.

## Exponentially small error at a fixed rate

The case of log precision proportional to the block length has a different formula. Fix $0<p\le1/2$. Take any $1\le k\le n$ along a sequence with $n\to\infty$ and $k/n\to R$. Put $r=(1-R)/2$ and let $e_*(n,k,p)$ be the infimum of the entanglement infidelity over all quantum codes. For

$$p\le r\le\frac{4p}{1+3p},$$

the exact reliability exponent is

$$\lim\frac{-\log e_*(n,k,p)}n=D(r\Vert p)
=r\log\frac rp+(1-r)\log\frac{1-r}{1-p}.$$

For $1/5\le p\le1/2$, this covers all $0\le R\le1-2p$. At rate zero we still require at least one logical qubit. There is no exact-exponent assertion here for $r>4p/(1+3p)$.

The proof is in [Quantum/Channel/Erasure/Error.lean](../../FTQCLean/Quantum/Channel/Erasure/Error.lean), [Quantum/Channel/Erasure/Exponent.lean](../../FTQCLean/Quantum/Channel/Erasure/Exponent.lean) and [Quantum/Channel/Erasure/Reliability.lean](../../FTQCLean/Quantum/Channel/Erasure/Reliability.lean). Write $s=(n-k)/(2n)$. The stabilizer error bound averages $\min(1,4^{J-ns})$. This is bounded by $\exp((J-ns)\lambda)$ with $\lambda$ the log odds shift from $p$ to $r$, exactly when the slope is in $[0,\log 4]$ for all real offsets. Changing measure to $r$ cancels this exponential. The resulting upper bound on error is $\exp(-n[D(r\Vert p)+(s-r)\lambda])$, with no extra power of $n$. Conversely, tilt to $\max(p,s+2/\sqrt n)$. A band of width $\sqrt n$ on each side of its mean lies beyond the cutoff. Half its mass under the new law, the quarter bound for every decoder, and the exact likelihood ratio give the matching limiting exponent. See `Capacity.Erasure.reliability_rate` and `Capacity.Erasure.reliability_full`.
