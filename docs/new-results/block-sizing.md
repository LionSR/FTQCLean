# Logarithmic blocks, exponential depth and the last partial block

[LogBlockSizing.lean](../../FTQCLean/FT/ConstantOverhead/Protocol/LogBlockSizing.lean) gives finite bounds for any `GoodLDPCFamily` with distance at least $\delta n$ in every block. [FT/ConstantOverhead/QuantumTanner/Scaling.lean](../../FTQCLean/FT/ConstantOverhead/QuantumTanner/Scaling.lean) instantiates them on the [unconditional quantum Tanner family](tanner-ratio.md), including both noisy syndrome circuits, and proves the corresponding total variation guarantee for protocols correct off the bad events.

## A block-size rule with an additive rounding cost

Let $W$ be the logical width, $D$ the depth, $\varepsilon>0$ the total error budget, $R$ the guaranteed rate, $\gamma$ the block length jump bound and $\kappa$ the ancilla multiplier. For the spacetime family let $g$ be its adjacency degree, $C_v n$ its bound on the number of fault locations and $p$ its **effective** local-stochastic noise rate after accounting for the circuit spread. Write

$$r=2 e g\sqrt{p}<1,\qquad C=\frac{C_v}{e g(1-r)},\qquad a=\delta\log(1/r).$$

Use $a=\delta$ at zero noise. A block of size $n$ gives total failure bound at most $(W/R+n)DC\exp(-an)$. The extra block in this expression pays for rounding the number of blocks up. Set

$$P=W/R+2/a,\qquad
L=\frac{\log(P(D+1)C/\varepsilon)}{a-1/P}.$$

Take the **first available block with $n\ge L$**. Then

$$n\le\max(n_0,\gamma L),\qquad N_{\rm phys}\le \kappa(W/R+n),\qquad
\text{total failure bound}\le\varepsilon.$$

This holds for every width and depth. The key inequality is $W/R+n\le P\exp(n/P)$. No monotonicity of successive lengths or logical capacities is needed. See `GoodLDPCFamily.log_blocks` and `RatioFamily.sizing`.

For fixed parameters, $W\to\infty$, arbitrary $D=D(W)$ and $0<\varepsilon(W)\le1$,

$$\frac{L}{\log(W(D+1)/\varepsilon)}\longrightarrow 1/a.$$

The corresponding Tanner cap has coefficient $512/a$ including the jump guarantee. The bound gives an additive $O(\log W)$ penalty at polynomial depth and inverse-polynomial error. For positive noise and positive depth any block meeting the **same Peierls certificate** must satisfy $d\log(1/r)\ge\log(WDC/\varepsilon)$, by `GoodLDPCFamily.log_cost_le`. This concerns the certificate. Actual error probabilities can be smaller.

## Spending a fixed amount of spare space

For any $t>0$ and $b+u<at$, take the first $n\ge tW$. At sufficiently large width this one block choice gives

$$N_{\rm phys}\le\kappa(1/R+\gamma t)W,\quad
D\le\exp(bW),\quad \text{error}\le\exp(-uW).$$

For Tanner codes choose $1/R=1+\eta/2$, $t=\eta/1024$ and $b=u=at/3$. Theorem `QuantumTanner.RatioFamily.exponential_depth` gives **space at most $(1+\eta)\kappa W$**, depth up to $\exp(bW)$ and TV error at most $\exp(-bW)$ simultaneously, for every fixed $0<\eta\le1$ below the resulting positive threshold. The exponent depends on the rate, code and noise level. It can be extremely small.

The TV result uses `CSSLDPCFamily.TVGuarantee`. This quantifies over both extraction schedules and allows arbitrary conditional Pauli labels under a local-stochastic location law. It assumes the supplied protocol gives the ideal output law if every stage avoids its specified bad event. It does not construct all logical gates or ancillary factories.
