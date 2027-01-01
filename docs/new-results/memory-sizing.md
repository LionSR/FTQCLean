# How much redundancy does a reliable stabilizer memory need?

The unit of time and space here is one block-round. In [FT/Memory/BlockSize/Cost.lean](../../FTQCLean/FT/Memory/BlockSize/Cost.lean), a finite set of $m$ stages is assigned to blocks by any function. Each block uses the same $[[n,k,d]]$ binary stabilizer, $k\ge1$, with $r=n-k$ independent checks. The decoder sees **perfect syndromes of the increments** at all stages, may postprocess them jointly, and has to correct only the accumulated error on each block modulo the stabilizer.

A law of marked sites among the $mn$ sites is local stochastic at rate $p$ if every specified set of $j$ sites is marked with probability at most $p^j$. The Pauli on marked sites can depend on the entire mark set. `StabCode.Memory.Reliable` asks for one deterministic decoder with failure at most $\varepsilon$ on the whole register for every such law and labeling. This permits correlations across blocks and time. Probabilistic label choices also obey the bound by averaging. The results concern storage. They do not pay for the circuitry or running time of syndrome extraction and decoding.

## A fixed code

For $t=\lceil d/2\rceil$, $m\ge1$, $0\le p\le1$ and $\varepsilon<1/2$, define

$$A(N,t,p)=\min_{0\le j\le t}\frac{\binom Nj}{\binom tj}p^j.$$

Then `certificate` gives

$$m A(n,t,p)\le\varepsilon
\quad\Longrightarrow\quad \text{reliable}
\quad\Longrightarrow\quad m A(d,t,p)\le 2\varepsilon.$$

The first implication uses a minimum-weight decoder. For the second, split one minimum logical operator uniformly into two complementary pieces. The two error patterns have identical syndromes but cannot both be corrected. [SharpAlternatives.lean](../../FTQCLean/FT/Noise/Risk/SharpAlternatives.lean) places such a pair on a single random stage with total mass $\min(1,m A(d,t,p))$. The smaller layer in the odd case meets all the factorial moment tests of the larger one. The same law works for **every** joint decoder.

When $p(N-t+1)<1$, $A(N,t,p)=\binom Nt p^t$. Thus for a fixed code the two bounds agree in the low-noise power, including odd distance. Under independent flips along a fixed logical operator `independent_lower` gives the separate lower bound $(1-(1-B)^m)/2$, where $B$ is the overlap of a binary repetition block with its complement. This independent channel uses fixed site-dependent Pauli labels.

## Finding the relevant radius

[CountEntropy.lean](../../FTQCLean/FT/Noise/TailBounds/CountEntropy.lean) proves, for $0<p\le u=t/N<1$,

$$\frac{p}{u}\exp[-N D(u\|p)]\ \le\ A(N,t,p)\ \le\ \exp[-N D(u\|p)].$$

Here $D$ is binary relative entropy in nats. The lower bound telescopes supporting lines for $D$ after removing one success at a time. There is no factor polynomial in $N$. As $u/p\to1$ the bounds have ratio tending to one. Each estimate concerns the largest tail possible under the local-stochastic constraint.

If $m p^s>2\varepsilon$ then any reliable code has $d\ge2s+1$. By [FT/Memory/BlockSize/Redundancy.lean](../../FTQCLean/FT/Memory/BlockSize/Redundancy.lean) this implies

$$r\ge4s,\qquad n+1\ge6s,\qquad\sum_{i=0}^s3^i\binom ni\le2^r.$$

The last bound includes degenerate codes. If $r2^w\le n$, applying it twice gives $r\ge sP_w$ with $P_w=w+\lceil\log_2 w\rceil$ for $w\ge1$. In particular, for $0<p<1$ and $0<\varepsilon<1/2$,

$$r\ \ge\ \max(4,P_w)\left(\frac{\log(m/(2\varepsilon))}{\log(1/p)}-1\right).$$

## Two finite constructions

* [FT/Memory/BlockSize/Provision.lean](../../FTQCLean/FT/Memory/BlockSize/Provision.lean), `plan_works`. Take $w\ge4$, $g=2^{w+1}(P_w+5)$, $0<p<1/g$, $0<\varepsilon<1$ and $m\ge1$. Set $s=\lceil\log(m/\varepsilon)/(g D(1/g\|p))\rceil$. Then $n=gs$ sites suffice with check fraction at most $2^{-w}$. This uses the quantum Gilbert–Varshamov bound and corrects all $s$-site errors.
* [FT/Memory/CheckBudget/Grid.lean](../../FTQCLean/FT/Memory/CheckBudget/Grid.lean), `grid_plan_works`. Use the same rule for $s$ with $g=2^w(2+3w)$, $w\ge1$. Require $2+3sw\le 2^w$ and $2D+1\le w$, with $D$ the maximum binary digit sum below $2s$. Round $\log_2(2^w(2+3sw))$ up to the next even integer $h$, including equality. A sufficient length is $2^w(2+\lfloor3s/2\rfloor h)$. [PowerChecks.lean](../../FTQCLean/Stabilizer/CodeFamilies/PowerChecks.lean) gives actual Pauli stabilizers on the binary grids from [the power-check construction](power-checks.md).

## Exact minima and a nine-site interval

[MemorySizing.lean](../../tests/Memory/Sizing.lean) proves the following intervals for the minimum $n$ that can store at least the indicated payload in each block. They hold for every assignment of the stages.

| Logical qubits | Block-rounds | Physical rate | Whole-run budget | Minimum physical qubits per block |
| ---: | ---: | ---: | ---: | ---: |
| 87 | 1 | $1/12500$ | $2^{-15}$ | **96** |
| 988 | $10^{12}$ | $10^{-16}$ | $2^{-40}$ | **1,000** |
| 982 | $10^{25}$ | $10^{-12}$ | $2^{-40}$ | **1,015 to 1,024** |

The first two use `exact_single`. The budget forces single-error correction, a binary grid corrects one error, and packing excludes all shorter blocks. In the third row the budget forces correction of all triples. The 42-check upper bound uses a degree-ten extension field. The exact minimum in this last row is open here.
