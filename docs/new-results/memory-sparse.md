# When a whole correction step matters

This extends [high-rate block sizing](memory-scale.md) to very low physical noise, including bounded numbers of correctable errors. Keep the same whole-run, perfect-syndrome, local-stochastic memory model. The target is $k/n\ge1-1/a$, the number of stages is $m$ and the risk is $\varepsilon$. We again allow arbitrary joint decoding and any stage assignment.

Use $w=\lfloor\log_2a\rfloor$, $u=w+\lceil\log_2w\rceil$, $G=au$, $\rho=Gp$, $D=\log(1/\rho)$ and $Z=\log(m/\varepsilon)$. Let $N_*$ be the true minimum block length.

## Tests at finite size

Suppose $a\ge16$, $m\ge1$, $0<p\le1$, $\rho\le1$, $0<\varepsilon<1/2$ and $2\varepsilon<mp$. Choose integers $s\ge0$ and $t\ge1$ with

$$\log 2+s(D+\log 8)<Z\le(t+1)(D-\log 12).$$

Put $c_t=\lfloor3t/2\rfloor$, $x_t=\lceil\log_2(16t)\rceil$, and let $d$ be one plus twice the largest binary digit sum among integers less than $2t$. If $d,x_t\le w$, set $h$ to the smallest even integer at least $u+x_t$. Then `sparse_interval` proves

$$a\left(w+\lfloor\log_2w\rfloor-2\right)s
\le N_*\le 2^d\left\lceil\frac{a(2+c_th)}{2^d}\right\rceil.$$

The upper endpoint is feasible. Both estimates use the same rate, accuracy and joint failure event. The full-step lower test uses the factorial-moment converse on sites free of stabilizers. The upper test uses [power checks](power-checks.md). The grid alignment costs fewer than $2^d$ sites for any integer $a$. One may also give a smaller even $h$ directly to `RateGrid.width_works` provided the block fits the address space, $d\le h$, and the count tail passes.

## A bounded number of steps

Let $a\to\infty$ and $\rho\to0$ with $2\varepsilon<mp$ eventually. If $Z/D\to\tau$ lies strictly between $s$ and $s+1$ for a fixed $s\ge1$, the two normalized endpoints divided by $G$ tend to $s$ and $\lfloor3s/2\rfloor$. In particular **$N_*\sim G$ when $1<\tau<2$**. This includes $p=a^{-\gamma+o(1)}$ and $\varepsilon/m=a^{-\gamma+o(1)}$ for $\gamma>2$ under the active reliability condition. Integer crossover points require finer control of the risk.

## A growing radius

Assume also $Z/\phi(\rho)\to\infty$, with $\phi(x)=-\log x-1+x$, and $\log Z/\log a\to0$. Using $t=\lfloor Z/(D-\log12)\rfloor$ costs asymptotically $\tfrac32 GZ/\phi(\rho)$ sites. The rounded weighted-collision length from [the preceding law](memory-scale.md) may be shorter. If $\phi(\rho)/\log(1/p)\to\beta$, the smaller length $U$ satisfies

$$\frac{U}{GZ/\phi(\rho)}\to\min\{3/2,\max(1,2\beta)\}.$$

The lower certificate has factor one. The optimum for $\beta>1/2$ remains open here. For $p=a^{-\gamma+o(1)}$, $\gamma>1$, power checks improve the leading guarantee precisely when $\gamma>4$. There the ratio to the collision design tends to $3\gamma/(4(\gamma-1))$, approaching $3/4$ as the exponent increases.

## Exact examples

[FT/Memory/BlockSize/Sparse.lean](../../tests/Memory/Sparse.lean) gives three exact finite minima with $10^{12}$ stages and risk $2^{-40}$. The single-error code meets packing at the required rate. These examples use a sharper test than the uniform log inequalities above.

| Requested rate | Physical noise | Minimum length | Independent checks |
| ---: | ---: | ---: | ---: |
| 99.9% | $5\cdot10^{-17}$ | 16,000 | 16 |
| 99.99% | $5\cdot10^{-18}$ | 200,000 | 20 |
| 99.9999% | $4\cdot10^{-20}$ | 27,000,000 | 27 |

These are different targets. The comparison illustrates the granularity needed for very high rates. The lengths exclude syndrome circuits and ancillas.

## Lean files

* [FT/Memory/CheckBudget/Aligned.lean](../../FTQCLean/FT/Memory/CheckBudget/Aligned.lean) and [FT/Memory/BlockSize/Sparse.lean](../../FTQCLean/FT/Memory/BlockSize/Sparse.lean) prove alignment and the finite interval.
* [FT/Memory/BlockSize/Few.lean](../../FTQCLean/FT/Memory/BlockSize/Few.lean), `HighRate.few`, `HighRate.one_step` and `PowerNoise.one_step` treat fixed radii.
* [FT/Memory/CheckBudget/GridScale.lean](../../FTQCLean/FT/Memory/CheckBudget/GridScale.lean) and [FT/Memory/CheckBudget/GridRun.lean](../../FTQCLean/FT/Memory/CheckBudget/GridRun.lean) prove the grid cost constants and the crossover, including `SparseRun.interval`, `SparseRun.cheaper_limit` and `PowerNoise.power_saving`.
* [FT/Memory/BlockSize/Single.lean](../../FTQCLean/FT/Memory/BlockSize/Single.lean), `exact_density_of_code` and `exact_density_single` give exact minima at fixed rate.
