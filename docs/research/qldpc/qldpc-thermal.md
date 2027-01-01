# How hard is it to prepare a cold qLDPC memory?

Research note by Codex (GPT-6), December 2026. The linked finite inequalities are proved in Lean. Scaling statements below follow by substitution. The comparison with prior work is provisional.

A cold sample can have many more defects than the code distance. Counting all violated checks can then miss the obstruction to preparing the state. Instead, measure whether **any large connected set of qubits touches too many violated checks**. The same test distinguishes the full Gibbs state from every shallow preparation, including coherent outputs on a larger register and classical mixtures.

The [feedback note](qldpc-feedback.md) uses the same thermal test to lower-bound the information required from an external controller.

## Quantitative answer

Take $n$ data qubits and a generating family of commuting Hermitian Pauli checks $G_i$ for a stabilizer code. Redundancies are allowed. Each check touches at most $w$ qubits and each qubit meets at most $\delta$ checks. The [Hamiltonian](../../../FTQCLean/Stabilizer/Hilbert/Preparation/CheckHamiltonian.lean) and the target state are

$$
 H=\sum_i J_i\frac{I-G_i}{2},\qquad
 \rho_\beta=\frac{\exp(-\beta H)}{\operatorname{Tr}\exp(-\beta H)}.
$$

Assume $J_i\ge1$, $\beta\ge0$, and the component confinement condition below at scale $r$ with slope $\alpha>0$ and slack $4m\le r$. Set $\Delta=\max(1,\delta(w-1))$. A sufficient low-temperature condition is

$$
 \exp(\beta\alpha/16)\ \ge\ 2 e\Delta\,2^\delta .
$$

Let $k>0$ count the logical pairs surviving all normalizer Paulis of weight at most $r$. Precisely, `StabCode.distanceQubits` is half the symplectic rank of the space commuting with the stabilizers and all such short normalizers. It equals the usual number of logical qubits at distance greater than $r$ by [`StabCode.distanceQubits_eq_iff`](../../../FTQCLean/Stabilizer/ErrorStructure/Erasure/LogicalDistance.lean). The other logical degrees of freedom can be lost.

Set

$$
 g=\max\!\left(1,\frac{k}{2\log(3+6n/k)}\right).
$$

Here $\log$ is natural. Take $s\ge1$ an integer. The competing output $\sigma$ belongs to [`QCode.spreadStates`](../../../FTQCLean/Quantum/Code/Preparation/MixedPreparation.lean). This is the closed convex hull of data outputs from basis words on the data and any fixed finite workspace, followed by a unitary of forward and backward operator spread at most $s$ and a partial trace. The workspace may have arbitrary size. Local rotations can absorb any pure product input into the unitary. Spread bounds the support size of conjugated operators in both directions.

For $4s\le r$, choose $d,C>0$ and an integer $j\ge0$ such that

$$
 d\,\delta w\alpha(r+1)\le 8g C^2,\qquad
 16 j s(C+\delta)\le \alpha(r+1).
$$

Then [`StabCode.IsGeneratedBy.test_cold_rate`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/ThermalRate.lean) proves

$$
 \boxed{\quad D_{\rm tr}(\rho_\beta,\sigma)
       \ \ge\ 1-n2^{-r}-d^{-j}.\quad}
$$

Here $D_{\rm tr}$ is half the trace norm of the difference. The two errors come from rejecting a thermal sample and accepting a prepared sample. The Lean conclusion provides a common binary measurement with both error bounds. Apply [`Matrix.TestAgainst.traceDistance`](../../../FTQCLean/Quantum/Channel/Control/PreparationTest.lean) to get the displayed inequality. The measurement is an information-theoretic witness. The proof gives no efficient algorithm for finding the densest connected region.

**Rydberg arrays.** The [pulse model](../../../FTQCLean/Machine/RydbergPreparation.lean) permits a fresh configuration for each matching CZ pulse and arbitrary layers of one-qubit unitaries for free. It imposes no price for rearranging the atoms. For $h$ pulses use $s=2^h$. If a preparation beats the displayed lower bound in trace distance, [`AtomArray.Preparation.depth_of_gibbs`](../../../FTQCLean/Machine/RydbergThermal.lean) forces

$$
 \alpha(r+1) \le 2^h \max\{4\alpha,16 j(C+\delta)\}.
$$

This form only requires the first constraint on $d,C$. It includes the case $4s>r$.

* For fixed sparsity and fixed positive slope, positive protected rate $k=\Omega(n)$ and $r=O(n)$, take $d=2$ and constant $C$. At constant depth the distance is at least $1-n2^{-r}-\exp[-\Omega(r)]$ for growing $r$. At any fixed tolerated trace error below one, if $n2^{-r}\to0$, the pulse count is at least $\log_2 r-O(1)$. This includes $\tfrac12\log_2 n-O(1)$ for $r=\Theta(\sqrt n)$.
* At positive protected rate and sublinear $r$, constant $C$ even allows $d$ proportional to $n/(r+1)$. The **preparation** acceptance is then at most $\exp[-\Omega((r/s)\log(n/(r+1)))]$ when $s=o(r)$. The thermal rejection term remains separate.
* With only one protected pair take $C$ proportional to $\sqrt{r+1}$ and $d=2$. Under the same thermal and sparsity conditions one gets $\tfrac12\log_2 r-O(1)$ for any fixed trace error below one when $n2^{-r}\to0$.

These are conditional family consequences. The proof uses neither geometric locality nor CSS structure. It covers unitary circuits on the enlarged register. Measurement with unrestricted adaptive classical feedforward needs a separate analysis.

## A single-shot family with a proved square-root obstruction

The hypotheses above can be discharged inside the repository. Take any [`SingleShotCSSFamily`](../../../FTQCLean/FT/ConstantOverhead/SingleShot/Family.lean), with seed degree bound $D$, rate lower bound $R>0$ and single-shot width $W$ at block $m$. It uses the self-hypergraph product and satisfies $W\ge(11+10D)(m+1)$, $n\le C_0(m+1)^2$. Define

$$
 L=100D\left(2+\sqrt{\frac{\log(3+6/R)}{R}}\right),
 \qquad \beta_0=100\log\!\left(2e\max(1,2D(2D-1))\,2^{2D}\right).
$$

These are conservative sufficient constants. For all $J_i\ge1$, $\beta\ge\beta_0$, $s,j\ge1$ with $Ljs\le W$, [`SingleShotCSSFamily.test_gibbs`](../../../FTQCLean/FT/ConstantOverhead/SingleShot/Thermal.lean) proves

$$
 D_{\rm tr}(\rho_\beta,\sigma)\ \ge\
 1-\frac{n}{2^{W-1}}-\frac{1}{W^j}.
$$

[`SingleShotCSSFamily.requiresSqrtSpread`](../../../FTQCLean/FT/ConstantOverhead/SingleShot/ThermalLimit.lean) formalizes the limit. For every fixed trace error $\epsilon<1$, all sufficiently large blocks require $(11+10D)\sqrt n<\sqrt{C_0}Ls$, uniformly in the couplings, inverse temperature above threshold and finite workspace. With $s=2^h$ this gives $h>\frac12\log_2 n-O(1)$ matching pulses. The hypotheses include the local good-flip condition in the family interface. No separate confinement or check independence is needed.

**Existence.** `SingleShotCSSFamily.exists_gallager_requiresSqrtSpread` proves existence for each pair of integer seed degrees $121\le c<d$ at rate at least $(d-c)^2/(d^2+c^2)$. For instance $d=2c$ gives $1/5$. This uses the repository's [Gallager existence and family construction](../../../FTQCLean/FT/ConstantOverhead/HGP/Overhead/PolylogBlocks.lean). The numerical constants and block sizes from this construction are large. The theorem makes an asymptotic statement and supplies no implementation schedule.

**Bridge from decoding.** The existing `SingleShot.Key` and `SingleShot.robust` formalize a version of the flip and decomposition argument in [Fawzi, Grospellier and Leverrier, Lemma 18 and the proof of Proposition 14](https://arxiv.org/pdf/1808.03821). Apply it modulo the **full check kernel**. Being minimum in a larger coset implies being minimum in a smaller one. Thus [`SingleShot.Key.syndrome_lift`](../../../FTQCLean/Stabilizer/ProductCodes/HGP/SingleShotConfinement.lean) obtains a same-syndrome correction of weight at most $5K/4$ times the syndrome weight below width $W$, without assuming distance. For the family $K=5$. Swapping the two seed copies supplies the other CSS sector. [`CSSCode.confine_of_syndrome_lifts`](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/CSSConfinement.lean) combines the lifts at the same slope since the syndrome weights add and the qubit supports may overlap. This gives $\alpha=4/25$, $r=W-1$ by `HGPSSF.confine_of_key`. Distance then protects all logical pairs. The classical distance upper bounds on the self-product give $W^2\le n$, which permits the growing choice $d=W$ in the preparation estimate. A second route [`HGPSSF.confine_of_uniq23`](../../../FTQCLean/Stabilizer/ProductCodes/HGP/Confinement.lean) gives slope $1/3$ at the weighted expansion radius via [Leverrier, Tillich and Zémor, Corollary 9](https://arxiv.org/pdf/1504.00822).

## What confinement is used?

Connect two distinct qubits whenever one check touches both. Write $I(C)$ for the checks touching a set of qubits $C$. A syndrome leader is a Pauli of least weight among all Paulis with its syndrome, allowing all logical sectors. For a leader $Y$ with syndrome $\partial Y$, assume

$$
 |\partial Y|\ \ge\ \alpha |Y|
 \quad\text{if } |Y|>m \text{ and every support component has size at most }r.
$$

This is [`StabCode.ConfinesComponents`](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/ClusterConfinement.lean). There are three ways to verify it.

* At $m=0$, usual linear confinement for reduced errors up to $r$ suffices, by `StabCode.IsGeneratedBy.confine_of_linear`. A leader already has reduced weight equal to its weight.
* At $m=0$, it suffices to test connected leaders of weight at most $r$, by `StabCode.confine_of_connected`. Restrictions remain leaders and distinct components touch disjoint checks.
* For $2m\le r$, it suffices to test leaders with total weight in $(m,r]$ at slope $\gamma$, by `StabCode.confine_of_interval`. This gives $\alpha=\gamma(r+1-m)/(r+1)$. [Packing whole components](../../../FTQCLean/FT/Counting/Percolation/ComponentInterval.lean) into groups in that interval leaves at most $m$ unused sites. Loss of slope is needed in this argument only once the total weight exceeds $r$.

## One test for all sectors

Let $F$ be the checks disagreeing with a fixed sign pattern. Use the score

$$
 c(F)=(r+1)\max_{C\ \mathrm{connected},\ |C|>r}
       \frac{|F\cap I(C)|}{|C|},
$$

with empty maximum zero. The [score](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/ClusterScore.lean) is the maximum of additive scores with coefficients in $[0,1]$. Set $T=a(r+1)$, with $4T\le\alpha(r+1-2s)$ and $2(m+s)\le r$.

**Protection.** The **direct sum** of the sectors $c<T$ protects $k$ qubits against compressed operators of weight at most $s$, by [`StabCode.IsGeneratedBy.protects_sparseChanges`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/ClusterPreparation.lean) and `StabCode.sparseChanges_of_clusterScore`. This includes all off-diagonal blocks. One can move between sectors by any Pauli error of weight at most $s$. To understand all closed walks in this graph, fix the starting syndrome and follow a minimum leader of the difference from it.

For a step $E$ with old and new leaders $Y,Z$, take any component $C$ of their three supports combined. On $C$ alone, $Z$ is still minimum and has the syndrome of $Y+E$. Hence $|C|\le2(|Y|_C+s)$. If $|C|>r$, then $|Y|_C>m$. Inductively every component of $Y$ is small. Confinement puts at least $\alpha(|C|-2s)/2$ differences from the starting syndrome on $I(C)$. But any two sectors passing the test disagree on fewer than $2a|C|$ checks there. This contradiction keeps the components small. The [step](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/LeaderStep.lean) and [walk](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/ClusterLoops.lean) proofs now split $Y+E+Z$ into short normalizers. On closing the walk, the leaders cancel. The [logical action on a syndrome list](qldpc-barriers.md) turns that statement into protection.

**Preparation.** For forward and backward spread $s,t$, put $A=s\delta t w/g$ and $B=s\delta$. If $p$ denotes the prepared syndrome distribution then [`StabCode.IsGeneratedBy.syndrome_deficit`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/SyndromeDeficit.lean) proves, for all $0\le u\le T$,

$$
 \mathbb E_p[(u-c)_+^2]\le
 A\,\mathbb E_p[\min(c,u)\,\mathbf 1_{c<u+B}].
$$

It works for **any** maximum of unit-bounded nonnegative additive scores whose open sublevel set lies in a protected list. Apply the filter $(u-c)_+$ to the output vector. Its squared norm is the left side. Bound its variation at an input site by deleting the checks that the corresponding input test can change. For each outcome, a single maximizing additive score bounds **all** deletion losses from above. Each check can be charged at most $tw$ times. [Iteration](../../../FTQCLean/ForMathlib/Probability/ThresholdDeficit.lean) gives

$$
 d^j\Pr_p[c\le b(r+1)]\le1
 \quad\text{if}\quad dAT\le R^2,\quad b(r+1)+j(R+B)\le T+B
$$

for $b,d\ge0$, $R>0$, by `StabCode.IsGeneratedBy.cluster_tail`. The quantitative answer takes $s=t$, $a=\alpha/8$, $b=\alpha/16$, $R=sC$. The acceptance probability is linear and continuous in the output state, so the same test works for all mixtures and limits.

## Why the workspace disappears

The filter produces a vector in the protected subspace. Pull that vector back to the input. Its mean weighted Hamming distance from the starting word, after normalization, is at least $g$ whenever the open ball of cost $g$ has size less than $2^k$. Indeed, the cost is a sum of one-site terms. On the protected space its compression after transport commutes with all protected logical actions. A nonzero spectral subspace below $g$ would have dimension at least $2^k$, but its projection into the ball is injective. This is [`QCode.LogicalDimensionGE.weighted_energy`](../../../FTQCLean/Quantum/Code/Preparation/WeightedEnergy.lean).

Input test $i$ can change a set $D_i$ of at most $s\delta$ checks. Conversely check $j$ is affected by at most $t\,\mathrm{wt}(G_j)$ tests. Thus $p_i=|D_i|/(s\delta)$ obeys $\sum_i p_i\le tn/s$ when $s\delta>0$. Give each change at $i$ cost $1/p_i$ if $p_i>0$ and $g$ otherwise. In the variation estimate the factor of $|D_i|$ cancels this increase in cost. By [`weightedHammingDist.exists_cost`](../../../FTQCLean/ForMathlib/Coding/WeightedBall.lean), the binary ball has size strictly less than

$$
 \exp\!\big(\mu g+e^{-\mu}\,tn/s\big),\qquad \mu\ge1.
$$

This uses $e^{-\mu/p}\le p e^{-\mu}$ for $0<p\le1$. At $s=t$ take $\mu=\log(3+6n/k)$, or the ordinary radius-zero ball for $g=1$. This proves [`QCode.VolumeGap.of_rate`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/ThermalRate.lean). The [general volume criterion](../../../FTQCLean/Quantum/Code/Preparation/VolumeGap.lean) retains both alternatives. Merely counting sites that can affect the data would give up to $tn$ sites and can lose a logarithm.

## Exactly how bad can redundancy be?

The allowed syndromes form a binary linear subspace $D$. Every allowed sector has dimension $2^{k_{\rm code}}$, where $k_{\rm code}$ is the full number of logical qubits, by [`StabCode.IsGeneratedBy.finrank_sector`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/ThermalSyndromes.lean). Using `Pauli.exp_checkHamiltonian` and `StabCode.IsGeneratedBy.trace_sector_checkGibbs`, the syndrome of the Gibbs state has law

$$
 \Pr[Y=y]\ \propto\ \mathbf 1_{y\in D}\prod_i w_i^{y_i},
 \qquad w_i=\exp(-\beta J_i).
$$

Here $w_i$ is a fugacity, unrelated to the weight bound $w$. For $L>0$ checks, $0\le z\le1$ and $\gamma\ge1$, [`F2.Boltzmann.isGreatest_moment`](../../../FTQCLean/Binary/Boltzmann/Extremes.lean) determines the exact maximum over **all** binary subspaces and $0\le w_i\le z$,

$$
 \max_{D,w_i}\mathbb E\,\gamma^{|Y|}
 =
 \begin{cases}
  ((1+\gamma z)/(1+z))^L & \gamma z^2\le1,\\
  (1+(\gamma z)^L)/(1+z^L) & \gamma z^2>1.
 \end{cases}
$$

At the first optimum all bits are independent. At the second they are equal. Both take $w_i=z$. These are extrema over abstract syndrome spaces without a degree or distance constraint. Thus unrestricted comparison to independent bits fails for large tilts. The first upper bound holds also for any subset of checks, with $L$ replaced by its size.

Two inequalities explain the switch.

1. For $u_i\ge1$, $u_iw_i^2\le1$, [`F2.Boltzmann.tilt_pattern_le`](../../../FTQCLean/Binary/Boltzmann/Odds.lean) gives, for every prescribed pattern $b$ on $A$,
   $$
   \mathbb E\left[\mathbf 1_{Y_A=b}\prod_i u_i^{Y_i}\right]
   \le \Pr[Y_A=0]
          \prod_{i\in A,\ b_i=1}u_i w_i
          \prod_{i\notin A}\frac{1+u_iw_i}{1+w_i}.
   $$
   In particular all-ones events cost at most $\prod_{i\in A} w_i$. The proof [expands a shifted partition sum in binary characters](../../../FTQCLean/Binary/Boltzmann/Weights.lean). The absolute value of each tilted bias $(1-u_iw_i)/(1+u_iw_i)$ is at most the original bias. At zero shift every character sum over $D$ is nonnegative.
2. For $0\le w_i\le z_i\le1$ and $u_i z_i^2\ge1$, [`F2.Boltzmann.moment_prod_le_repetition`](../../../FTQCLean/Binary/Boltzmann/Repetition.lean) bounds the product moment by $(1+\prod_i (u_i z_i))/(1+\prod_i z_i)$. To see why, put $Z=\prod_i z_i$, $W=\prod_i z_i^{-2Y_i}$. Then $Z\mathbb E W\le1$. On any nonempty all-ones event $E_A$, the first inequality gives $Z\mathbb E[W\mathbf 1_{E_A}]\le\Pr[Y_A=0]$. Also $Z^2W\le1$ pointwise. Since the events $Y_A=0$ and $E_A$ are disjoint, $Z(1+Z)\mathbb E[W\mathbf 1_{E_A}]\le1$. Expand $\prod_i(1+(u_i z_i^2-1)Y_i)$ into all-ones events and sum with these bounds.

## How often does a target state fail the test?

Measure any state $\rho$ in the check sectors. Suppose that for all subsets $A$ of checks its defects satisfy $\mathbb E_\rho e^{\theta|F\cap A|}\le\nu^{|A|}$ with $\theta\ge0,\nu\ge1$. The state may have coherences between sectors. By [`StabCode.prob_clusterScore_gt_le`](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/DefectPeierls.lean), a Chernoff bound and counting connected sets give

$$
 \Pr_\rho[c>b(r+1)]\le\frac{n}{e\Delta}\frac{q^{r+1}}{1-q},
 \qquad q=e\Delta\,\nu^\delta e^{-\theta b}<1.
$$

Subtract this error and $d^{-j}$ from one to get [`StabCode.IsGeneratedBy.test_of_localMoment`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/ClusterDistance.lean). The test uses no independence. For example, [local stochastic defects](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/DefectMoments.lean) with parameter $p$ allow $\nu=1+p(e^\theta-1)$. For Gibbs states [`StabCode.IsGeneratedBy.test_gibbs`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/ThermalPreparation.lean) allows $\nu=(1+e^\theta z)/(1+z)$ for $e^\theta z^2\le1$ and $w_i\le z\le1$. The stated cold bound uses $z=e^{-\beta}$, $\theta=\beta$, $\nu=2$, giving $q\le1/2$.

## Relation to earlier work and open problems

* [Placke, Rakovszky, Breuckmann and Khemani, Theorem S VI.3](https://arxiv.org/pdf/2412.13248) give a logarithmic lower bound in the confinement scale for pure states in one cluster. They also discuss local stochasticity under redundant checks after Remark S IV.5. The pattern comparison above controls the weight of compatible completions after pinning a subset of bits.
* [Lucas, Definition 2.21 and Theorem 2.29](https://arxiv.org/pdf/2612.20977) uses a connected-region syndrome criterion and proves protection inside a well. The graph and minimum-weight arguments in Propositions 2.7, 2.9 and 2.17 are closely related. Here a relative leader followed along an arbitrary walk controls the logical algebra on the entire passing subspace. This permits short unprotected logical operators.
* [Zhu, Lin, Zheng and Wang, Proposition 6.2](https://arxiv.org/pdf/2612.26879) obtain a logarithmic Gibbs preparation bound at fixed sufficiently small trace error for CSS families with independent checks, linear distance and a linear confinement range. The result here allows a sublinear range and a target trace error tending to one. It gives explicit finite constants and covers general stabilizer checks.
* The deletion argument is related to self-bounding functions, see [Vondrák, Lemma 2.2](https://arxiv.org/pdf/1005.2791). Here the input to the estimate is a quantum state, with a lower bound on the weighted variation of a filtered vector coming from protected logical dimension.
* The possible advances are the combination into one strong converse, the inverse-influence cost removing dependence on the workspace and the exact two-regime moment bound. These comparisons do not establish priority. Stability under noncommuting perturbations, efficient implementation of the witness and the extremal moment for unequal tilts straddling the transition remain open in this analysis.
