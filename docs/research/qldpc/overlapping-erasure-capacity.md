# How much does the geometry of a heralded loss matter?

A single pulse can erase several atoms. Even with independent pulse
faults, neighboring sites may therefore have strongly correlated losses.
Consider one memory interval with a perfectly known final erasure set.
The receiver obtains the surviving qubits and orthogonal erasure flags.
The trigger history is hidden. Rates are in qubits per physical site, with
entanglement fidelity tending to one at every sufficiently large length.

This abstraction is motivated by correlated loss in neutral-atom circuits.
[Perrin, Roger and Pupillo](https://arxiv.org/abs/2603.24237) study loss
detection, [Murri](https://arxiv.org/abs/2610.38283) studies a mixture decoder
for the Gross code and [Zheng, Yu and Gao](https://arxiv.org/abs/2612.40682)
model native three-qubit gates. Circuit-level loss times, repumping,
correlated Pauli faults and noisy extraction are outside this model.

## Two thresholds on an open line

There is one independent trigger of probability $p$ per valid start of a
width-$w$ interval, with $w\ge1$. A fired trigger erases the entire interval.
Write $q=1-p$. In the bulk a site is lost with probability $\rho=1-q^w$.

| Regime | Lean result |
| --- | --- |
| $2wp\le1$ | [Exact quantum capacity](../../../FTQCLean/FT/Erasure/Line/Capacity.lean) $2q^w-1$ |
| $2wp>1$ | [Disjoint pairing fails](../../../FTQCLean/FT/Erasure/Line/Threshold.lean) at every sufficiently large length |
| $(w+1)p<1$ | [Strictly positive rate](../../../FTQCLean/FT/Erasure/Line/Positive.lean) using stabilizer codes |
| $(w+1)p\ge1$ | [Zero capacity](../../../FTQCLean/FT/Erasure/Line/Zero.lean) for arbitrary quantum encoders and decoders |

At $w=1$ these thresholds coincide with the
[ordinary erasure-channel threshold](https://arxiv.org/abs/quant-ph/9701015).
For $w>1$ the exact unrestricted capacity between the thresholds is open
here. A [finite comparison with the covering threshold](../../../FTQCLean/FT/Erasure/Line/Upper.lean)
gives the upper bound $2\max\{q^w-(w/(w+1))^w,0\}$ on every achievable
rate. It charges only the additional survivors in each of two copies.
The finite correction in common survivors is at most $2(w-1)$.
[Multiplying two layer bounds](correlated-erasure-converse.md)
tightens this comparison for some intermediate rates. The same note gives
the uniform quadratic strong converse and matching exponential scales
on both sides of capacity in the pairing regime. The [renewal exchange
bound](renewal-covering-transition.md) determines the order of the
logarithm of inverse capacity near the covering transition for all
widths of at least two.

**Example.** For $w=2$, $p=3/10$, the bulk site loss is 51 percent.
Three-site repetition contributes $q^4+3q^2-2q^3-1=241/10000$ net
logical qubits per block. `HazardLoss.Line.achievable_pair` proves
achievability of $241/30000$ qubits per site, including at that endpoint.
This is an explicit positive rate when $1-2\rho$ is negative.

### Why two thresholds?

* To **separate** the losses of two copies, the second trigger at a start
  must avoid $2w-1$ conflicting first-copy starts in the bulk. The
  [ordered sweep](../../../FTQCLean/FT/Noise/TailBounds/SequentialCoupling.lean) fires it
  with probability $p/s$ on eligible configurations, where $s$ is the
  conditional eligibility probability given the second-copy prefix.
  The proof gives $s\ge1-(2w-1)p$. Conversely a chain of first-copy
  triggers with both ends present and successive gaps at most $2w-1$
  forces the second configuration to be empty. Above the threshold
  these chains are eventually more probable than the empty configuration.
* To **cover** the line with the two losses, it suffices that every
  $w$ consecutive starts contain a trigger in at least one stream.
  A [counter with $w$ states](../../../FTQCLean/FT/Noise/TailBounds/RunCover.lean)
  prevents a run of $w$ joint zeros when $p\ge q/w$. A uniform counter
  stays uniform conditional on the second stream, and the first stream
  uses fresh probability $p$ in every state. Lean proves the resulting
  expectation inequality directly. A [no-cloning bound](../../../FTQCLean/Quantum/Channel/Erasure/Overlap.lean)
  then charges only the sites surviving in both copies.

### From a local burst to a positive quantum rate

For [disjoint repetition blocks](../../../FTQCLean/Stabilizer/ErrorStructure/Erasure/BlockRepetition.lean)
of $m$ sites, the lost region supports zero, one or two logical Pauli
bits per block according as none, some or all of that block disappears.
The mean net contribution is exactly the probability of complete survival
minus the probability of complete loss. Correlations between blocks are
allowed.

For an interior block put $a=m+w-1$ and $t=p/q$ with $p<1$. Let
$B_D(j)$ be the probability of hitting every $D$-slot window within
$j$ independent trigger positions, divided by $q^j$. Partitioning by
the last trigger gives the [renewal equation](../../../FTQCLean/FT/Noise/TailBounds/RunAvoidance.lean)

$$
B_D(j)=(1+t)^j \quad(j<D),\qquad
B_D(j)=t\sum_{h=1}^D B_D(j-h) \quad(j\ge D).
$$

The [net contribution](../../../FTQCLean/FT/Erasure/Line/Repetition.lean) is
$q^a(1-B_w(a))$. When $wp<q$, contraction gives a finite block with
positive contribution. Growth of the same recurrence with $D=2w-1$
is what rules out disjoint pairing above the other threshold.

**Growing bursts.** Suppose $w_n>0$ eventually and $w_n/n\to0$.
[`positive_capacity_iff_margin`](../../../FTQCLean/FT/Erasure/Line/Scaling.lean)
proves that a positive rate exists exactly when some $\delta>0$ satisfies
$(w_n+1)p_n\le1-\delta$ eventually. Neither sequence has to converge.
Given a positive integer $D$ with $D\delta\ge4$, a stabilizer rate of

$$
R_D=\frac{e^{-(D+1)}}{2D^2}
$$

is achievable. The constants are conservative. Choose spacing
$\ell=1+\lfloor w/D\rfloor$ and $d=\lceil w/\ell\rceil\le D$.
In a single column the groups of $\ell$ starts are disjoint, so their
[coarse flags](../../../FTQCLean/FT/Noise/Models/IndependentBlocks.lean) are
independent with probability $1-q^\ell$. Rounding $w$ up to $d\ell$
leaves at least half the margin. [Repetition of length $Dd$](../../../FTQCLean/FT/Erasure/Line/Coarsening.lean)
then suffices. [Interleaving all columns](../../../FTQCLean/FT/Erasure/Line/Interleaving.lean)
recovers the factor $\ell$ in throughput. The finite lower bound on the
net count is $R_D[n-2(D+1)^2w]$.

## What converts the net count into a coding theorem?

Let $E$ be any monotone erasure rule on independent binary triggers.
Write $H_j$ for the sites that can react to trigger $j$. Choose $b_i\ge1$
such that $\sum_{i\in H_j}1/b_i\le1$ for every $j$, and let
$\Gamma=\sum_i b_i$. Width-$w$ triggers allow $\Gamma=nw$.

For a stabilizer $S$ encoding $K$ qubits, $g_S(E)$ is the binary
dimension of supported logical Paulis modulo stabilizers. Define

$$
C_n^{\rm st}=\max_S\{K-\mathbb E g_S(E)\}.
$$

The [finite bounds](../../../FTQCLean/FT/Erasure/Capacity/RestrictionFidelity.lean)
hold for every $L\ge0$.

* At $k\le C_n^{\rm st}-L$, some stabilizer code has error at most
  $\exp[-4L^2/(9\Gamma)]$.
* At $k\ge C_n^{\rm st}+L$, every stabilizer encoder and trace-preserving
  decoder has fidelity at most the same number.

For $\Gamma_n=o(n^2)$ the [largest stabilizer rate](../../../FTQCLean/FT/Erasure/Capacity/RestrictionCapacity.lean)
is $\liminf_n C_n^{\rm st}/n$. These statements use neither a disjoint
pairing nor stationarity. Computing the maximum efficiently is open.

The converse starts from the fixed-code formula
$\max F_{\rm e}=\mathbb E[2^{-g_S(E)}]$ of
[Mao and Fang, Lemmas 2.1–2.2](https://arxiv.org/pdf/2611.24054).
For the direct part, protect the logical register of $S$ by a uniformly
chosen $[[K,k]]$ stabilizer. Its [signed preimage](../../../FTQCLean/Stabilizer/CheckCost/Redundancy/LogicalRestriction.lean)
$S'$ retains every check of $S$. For a fixed pattern, let $s_S(E)$ be
the dimension of stabilizers supported on $E$. For $K>0$ the
[exact counting identity](../../../FTQCLean/Stabilizer/ErrorStructure/Erasure/ErasureMoment.lean) is

$$
\mathbb E_{S'}[2^{s_{S'}(E)}(2^{g_{S'}(E)}-1)]
=2^{s_S(E)}(2^{g_S(E)}-1)
\frac{2^{K-k}(4^k-1)}{4^K-1}.
$$

The fraction is the [standard random-stabilizer count](../../../FTQCLean/Stabilizer/Bounds/HashingBound.lean).
Both $g_S(E)$ and $2|E|-g_S(E)$ are increasing. Thus
[positive association](../../../FTQCLean/FT/Noise/TailBounds/HarrisMoment.lean) compares
the centered exponential moments of the nonlocal leakage to those of
twice the physical loss count. The latter obeys a
[finite form](../../../FTQCLean/FT/Noise/TailBounds/Finner.lean) of
[Finner's inequality](https://arxiv.org/abs/1511.07204).

For arbitrary encoders a [dual common-survivor bound](../../../FTQCLean/Quantum/Channel/Erasure/Coupled.lean)
$b$ yields $(1-2\sqrt{1-F_{\rm e}})\log M\le b\log 2+3$ for a message
of dimension $M$. A disjoint pairing gives $b=n-2\mathbb E|E|$.
For eventually paired laws with $\mathbb E|E|/n\to\rho$ and
$\Gamma_n=o(n^2)$, [unrestricted capacity](../../../FTQCLean/FT/Erasure/Capacity/ReadCapacity.lean)
is $1-2\rho$. The direct part of this last result allows nonmonotone rules.

## What bounded-weight checks cost

**Ring.** A trigger erases the two adjacent endpoints of an edge.
Take one independent trigger of probability $1/8$ on each edge. Every
site is lost with probability $15/64$. The [degree criterion](../../../FTQCLean/FT/Erasure/Hazard/Coupling.lean)
with $x=1/3$ supplies a disjoint pairing. The resulting
[capacity is $17/32$](../../../FTQCLean/FT/Erasure/Hazard/PairCapacity.lean).
At half rate for even $n$ the same channel has two complementary bounds.

* `HazardLoss.error_le_pair_half` gives a stabilizer code with error
  at most $\exp(-n/4608)$.
* [`HazardLoss.fidelity_le_pair_weightSix`](../../../FTQCLean/FT/Erasure/Hazard/PairGateLoss.lean)
  bounds fidelity by $\exp(-n/3874)$ for any stabilizer generated by
  checks of weight at most six and any decoder.

These finite estimates apply more generally to regular pair incidences.
The generating list may be redundant. No distance condition is used.

**Line.** Suppose $w\ge2$ and $0<2wp\le1$. Every generator has weight
at most $s$ outside a common exceptional set $B$. For fixed $w,p,s$
and $|B|=o(n)$, the [strong converse](../../../FTQCLean/FT/Erasure/Line/Converse.lean)
penalizes the unrestricted rate ceiling by

$$
\Delta=p^2q^w\rho^{s-1}>0
$$

for $s\ge1$. More precisely for $\varepsilon\ge0$ define
$A=2w(w-1)p+(2w+|B|)(2+\Delta)$. If

$$
k\ge[2q^w-1-\Delta+(1+\Delta/(2\rho))\varepsilon]n+A,
$$

then $F_{\rm e}\le \exp[-n\varepsilon^2/(8pw^2)]$.
The proof uses the two [neighboring windows](../../../FTQCLean/FT/Erasure/Line/Protection.lean)
as guards of a pivot site. Their presence prevents the paired copy
from losing that site. This remains useful at $2wp=1$.

## Scope and verification

The proposed contributions are the two sliding-window thresholds, the
uniform interleaving construction, the variational stabilizer result for
varying correlated laws and the sparse-check separations. The cited
counting, fidelity and product-measure results are prior ingredients.
The literature comparison does not establish priority. In particular
the [memoryless strong converses](https://arxiv.org/abs/2608.01308)
and [second-order memoryless estimates](https://arxiv.org/abs/2611.32395)
address a different coding limit.

The repetition blocks are inner codes. The random outer checks may
be dense. Neither an efficient decoder nor a circuit-level fault-tolerance
threshold follows from these existence theorems.

Build the main entry points with

```sh
lake build FTQCLean.FT.Erasure.Line.Scaling FTQCLean.FT.Erasure.Line.Threshold \
  FTQCLean.FT.Erasure.Line.Converse FTQCLean.FT.Erasure.Hazard.PairCapacity
```
