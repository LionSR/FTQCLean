# How wide is the coding transition for burst losses?

Suppose a pulse at any of $n+1-w$ valid starts can erase $w$ consecutive
atoms, independently with probability $p$. The receiver sees the final
union of the erasures. The pulses can have arbitrarily overlapping
footprints. This is a static, perfectly flagged channel. See the
[capacity results](overlapping-erasure-capacity.md) for the physical
scope and the distinction between the two thresholds.

Write $d\ge2$ for the local dimension, $M$ for the logical dimension,
$K=\log_d M$ and $F$ for entanglement fidelity. All converses below
allow arbitrary trace-preserving quantum encoders and decoders.
The direct codes are qubit stabilizer codes with unrestricted check weight.

## A uniform upper bound on success

Set $R(s)=2(1-s)^w-1$, $u=1/(2w)$, $v=(p-u)/(1-u)$.
For $m=1-(w+1)p>0$, define the [renewal bound](renewal-covering-transition.md)
$B(m)=1008\exp[-\max\{1/(24\sqrt m),1/(12288m)\}]$.
The [upper bound on the rate](../../../FTQCLean/FT/Erasure/Line/Layers.lean) is

$$
C=\begin{cases}
R(p) & 2wp\le1,\\
0 & (w+1)p\ge1,\\
\min\big\{2[(1-p)^w-(w/(w+1))^w]_+,\,R(u)R(v),\,B(m)\big\}&\text{otherwise}.
\end{cases}
$$

At $w=1,p=1/2$ the two applicable formulas agree. The intermediate
bound combines a comparison to the covering threshold, a
[two-layer construction](../../../FTQCLean/FT/Erasure/Pattern/SurvivorProfile.lean)
and the renewal bound.
Superimposing independent layers multiplies their sitewise bounds on
common survivors. For instance, $w=2,p=7/25$ gives $C=527/5000$,
below both the pairing-endpoint plateau $1/8$ and the covering
comparison. Near covering, $B(m)$ decays faster than every power of
$m$. Equality with capacity in the intermediate regime is open.

[Theorem `fidelity_le_excess`](../../../FTQCLean/FT/Erasure/Line/Exponent.lean)
holds for every $n,w\ge1$, $0\le p\le1$ and $0\le\delta\le1$.

$$
K\ge(C+\delta)n\quad\Longrightarrow\quad
F\le 2\exp[-\delta^2 n/(360w)].
$$

Grouping $w+5$ consecutive **starts** lets each input affect at most
$2w+4$ sites. It includes windows crossing any proposed partition of
the atoms. Dropping these windows would cost a boundary correction per
block. Here only the two physical ends of the array incur such a cost.

## Both tails have the same exponential scale

Take $0<p$, $2wp\le1$ and $R=R(p)>0$. This includes the pairing
threshold at every $w>1$. Put $x=\delta^2 n/w$. For qubit codes with
$k$ logical qubits the following finite inequalities follow by setting
$\varepsilon=\delta$ in [LineDeviation](../../../FTQCLean/FT/Erasure/Line/Deviation.lean).

| Assumption | Result |
| --- | --- |
| $k\le(R-\delta)n$ | Some stabilizer has $1-F\le e^{-4x/9}$. |
| $K\ge(R-\delta)n$, $4\delta\le R$ | Every code has $1-F\ge [1-2e^{-x/360}]_+^2 e^{-4x(1-p)/(wpR^2)}$. |
| $k\le(R+\delta)n$, $2\delta\le wp$ | Some stabilizer has $F\ge (1-e^{-4x/9})^2 e^{-4x/(wp(1-p))}$. |
| $K\ge(R+\delta)n$ | Every code has $F\le2e^{-x/360}$. |

In the table $\delta\in[0,1]$. The lower bounds are existence
statements about success and universal statements about failure.
Keeping $wp$ and $R$ bounded away from zero, the best error below
capacity and best success above capacity thus decay as $e^{-\Theta(x)}$
when $x\to\infty$ and $\delta\to0$. This asymptotic reading uses the
displayed finite theorems, taking integer code sizes at the corresponding
rates or adjusting the gap by at most $1/n$. It does not specify an exact
exponent or a Gaussian limit.

The free comparison margin $\varepsilon$ in Lean also handles
$\delta=0$. Take $\varepsilon^2 n/w$ equal to a sufficiently large
constant. If $w=o(n)$ and $wp,R$ stay positive uniformly, the finite
bounds then keep optimal fidelity away from both endpoints at capacity.
The proof changes the fault probability by $O((\delta+\varepsilon)/w)$.
A [product likelihood-ratio calculation](../../../FTQCLean/FT/Noise/Risk/FaultChange.lean)
bounds the cost of this change for [success and failure](../../../FTQCLean/FT/Erasure/Pattern/ChangeOfLaw.lean)
of the **same code**. To force failure even at $2wp=1$, add a second
independent loss layer with rate $(\delta+\varepsilon)/(wR)$. This uses
the product bound on survivors and only requires a disjoint pairing
within each layer.

## The general principle

Let $X$ be any erasure rule on $m$ independent samples of a common
finite law. One can encode different Bernoulli parameters and arbitrary
groups of triggers in such samples by [selecting flags](../../../FTQCLean/FT/Erasure/Hazard/Product.lean).
Write $C(E,H)=|(E\cup H)^c|$. A dual budget $b$ means that
$\mathbb E f(X)\le b$ for every real test satisfying
$f(E)+f(H)\le2C(E,H)$. A coupling with mean common survivors at most
$b$ suffices. The proofs work directly with this test inequality.

Suppose changing sample $i$ adds at most $c_i$ losses. Let $V$ bound
$\|c\|_2$, $S_t$ bound the sum of the $t$ largest costs, and
$\xi=\exp[-(t+1)^2/(2(m+t+1))]$. For each $0\le t\le m$,
[`CommonBound.fidelity_sq_le`](../../../FTQCLean/FT/Erasure/Pattern/Product.lean)
gives

$$
F^2\le 2\cdot24^{2t}d^{b+V+2S_t}/M + 4\xi^2 F.
$$

In particular, for $c_i=A$ and $0\le\rho<1$, the same file proves

$$
K\ge b+A\sqrt m+2\rho(A+6)m\quad\Longrightarrow\quad
F\le(9/2)e^{-\rho^2m/2}.
$$

The loss rule need not be monotone. No independence between **sites**
or concentration of an optimal coupling is assumed.

1. [Normalized quantum tests](../../../FTQCLean/FT/Erasure/Pattern/Cube.lean)
   give vectors $u_E$ and a unit vector $v$ with
   $\|u_E\|^2\le F_E=\langle v,u_E\rangle$ and
   $|\langle u_E,u_H\rangle|\le \min(1,d^{C(E,H)}/M)(F_E+F_H)/2$.
   The [overlap proof](../../../FTQCLean/Quantum/Channel/Recovery/ErasedTests.lean)
   contracts Kraus amplitudes across the common surviving register.
2. A [discrete endpoint projection](../../../FTQCLean/ForMathlib/Combinatorics/EndpointApproximation.lean)
   and [Fourier variation estimate](../../../FTQCLean/ForMathlib/Combinatorics/BooleanCube/EndpointVariation.lean)
   give total signed weight at most $8^t$ on the binary cube.
   Replacing flips by reflections about coordinate averages gives a
   [kernel on the product space](../../../FTQCLean/ForMathlib/Combinatorics/ProductApprox.lean)
   of Hamming radius $t$, absolute row sum at most $24^t$, and squared
   approximation error at most $\xi^2$ times the second moment.
3. Write $\mu=\mathbb E u_X$ and $a(x)$ for the local signed average.
   On a set of mass at least half, $\|a(x)-\mu\|^2\le2\xi^2 F$.
   [Pair extraction](../../../FTQCLean/FT/Erasure/Pattern/SurvivorDistance.lean)
   finds two points there with at most $b+V$ common survivors. The
   minimum cost on the set is a constant dual test there. Its extension
   has variance at most $V^2$ by Efron–Stein, so it exceeds its mean by
   at most $V$ on at least one point of the set.
4. Every pair of neighbours used by the two local averages adds at
   most $2S_t$ to that cost. Finally $F^2\le\|\mu\|^2$ and
   $\|\mu\|^2\le2\langle a(x),a(y)\rangle+
   \|a(x)-\mu\|^2+\|a(y)-\mu\|^2$ by a
   [sum of squares](../../../FTQCLean/ForMathlib/Combinatorics/ProductOverlap.lean).

The overlap and signed averaging ideas build on
[Kondra et al., Eqs. 25–28 and supplementary Lemmas S1–S4](https://arxiv.org/pdf/2608.01308).
For memoryless channels see also [Beigi and Tomamichel](https://arxiv.org/abs/2609.11771)
and [Wilde's second-order erasure theorem](https://arxiv.org/abs/2611.32395).
The proposed advances here concern arbitrary product-driven loss rules,
a mean common-survivor budget and uniform bounds for overlapping windows.
The literature comparison establishes no priority claim.

Build all the displayed line results and their dependencies with

```sh
lake build FTQCLean.FT.Erasure.Line.Deviation
```
