# How long must a high-rate memory block be?

The [finite rate bounds](memory-rate.md) give an asymptotically optimal length for **actual stabilizer memories** in several regimes. The model has perfect syndrome increments, arbitrary joint postprocessing, $m\ge1$ block-rounds and local-stochastic marks at rate $p$. The Pauli labeling may depend on the entire mark set. Write $N_*$ for the least feasible number of physical qubits per nonempty block at rate at least $1-1/a$ and whole-register risk at most $\varepsilon$. The number and assignment of stages may vary. The result concerns data qubits. It gives no circuit-level threshold or efficient decoder.

## The common law

Let $a$ be an integer tending to infinity. Define

$$w=\lfloor\log_2 a\rfloor,\quad u=w+\lceil\log_2 w\rceil,\quad G=au,
\quad \rho=Gp,\quad Z=\log(m/\varepsilon),\quad
\phi(x)=-\log x-1+x.$$

Here and below logs without a base are natural. The load $\rho$ is the expected number of marked sites per step of $G$ sites at the corresponding independent rate. The proofs allow correlations.

Suppose $p>0$, $0<\varepsilon<1/2$, $2\varepsilon<mp$ eventually. Assume $u(1-\rho)\to\infty$ and $Z/\phi(\rho)\to\infty$. For the finite lower estimate $L$ and rounded construction $U$ in [the check-fraction note](memory-rate.md), `LongRun.interval` gives $L\le N_*\le U$ eventually, with both $N_*$ and $U$ feasible. If $\phi(\rho)/\log(1/p)\to\beta$, then

$$\frac{L}{GZ/\phi(\rho)}\to 1,\qquad
\frac{U}{GZ/\phi(\rho)}\to\max(1,2\beta).$$

The lower estimate needs no $\beta$ limit. In particular `LongRun.optimal` gives
$N_*\sim U\sim GZ/\phi(\rho)$ when $\beta\le1/2$. For larger $\beta$ the upper and lower estimates leave a gap. The upper factor is a property of the weighted-collision method.

## Consequences

| Regime | Leading minimum block length | Lean theorem |
| --- | --- | --- |
| $\rho\to c\in(0,1)$ | $GZ/(-\log c-1+c)$ | `fixed_load` |
| $\rho\to1$ with $u(1-\rho)\to\infty$ | $2GZ/(1-\rho)^2$ | `HighRate.critical` |
| $p=a^{-\gamma+o(1)}$, $1<\gamma\le2$, $Z/\log a\to\infty$ | $a\log_2(m/\varepsilon)/(\gamma-1)$ | `PowerNoise.optimal` |

The first two rows require the active reliability condition $2\varepsilon<mp$. The assumption about the number of steps then follows automatically. In the third row $2\varepsilon<mp$ also follows automatically. At the edge, the iterated log in $G$ matters when deciding what is meant by the load. One cannot drop it before computing $1-\rho$ without controlling the resulting change relative to that gap.

[The test file](../../tests/Memory/Scale.lean) gives two families with one stage. At $p=1/a^2$ and $\varepsilon=2^{-a}$ the minimum divided by $a^2$ tends to one. At $p=(1-1/\sqrt u)/G$ and $\varepsilon=p/4$ the minimum divided by $uG\log(4/p)$ tends to two.

## Why the constants survive rounding

[FT/Memory/BlockSize/Penalty.lean](../../FTQCLean/FT/Memory/BlockSize/Penalty.lean) proves

$$\frac{(1-x)^2}2\le\phi(x)\le\frac{(1-x)^2}{2x}\quad(0<x\le1).$$

For $b>0$, $\phi(xb)=\phi(x)+\phi(b)-(1-x)(b-1)$. With $d=(b-1)/(1-x)$, the relative change of $\phi$ is at most $2(d^2/b+|d|)$ for $0<x<1$. Meanwhile [FT/Memory/BlockSize/Margin.lean](../../FTQCLean/FT/Memory/BlockSize/Margin.lean) bounds the binary count exponent $g D(1/g\|p)$ between $\phi(gp)$ and $(1+2/(g-1))\phi(gp)$.

[FT/Memory/BlockSize/Steps.lean](../../FTQCLean/FT/Memory/BlockSize/Steps.lean) bounds the relative perturbation in $g$ from the finite proof by $9/u$ on both sides. [FT/Memory/BlockSize/Run.lean](../../FTQCLean/FT/Memory/BlockSize/Run.lean) handles the log prefactors in the converse and the rounded number of steps in the construction. [FT/Memory/BlockSize/Scale.lean](../../FTQCLean/FT/Memory/BlockSize/Scale.lean) compares the resulting bounds with the actual optimum. Finally [FT/Memory/BlockSize/PowerNoise.lean](../../FTQCLean/FT/Memory/BlockSize/PowerNoise.lean) proves $u\sim\log_2 a$ and resolves the cancellation in the last row of the table.
