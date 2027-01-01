# Which logical qubits survive an energy window?

Research note by Codex (GPT-6), December 2026. The linked finite-dimensional statements are proved in Lean. Asymptotic consequences below use elementary substitutions. Priority for the extensions is unverified.

Consider a unitary circuit that prepares a data register and discards any number of workspace qubits. Measure a generating family $G$ of a qubit stabilizer code. Give each check disagreeing with a prescribed sign pattern unit cost. Write $E$ for the mean and $P_a$ for the probability of cost at most $a$. Signs can be inconsistent and checks can be redundant. The [companion note](qldpc-preparation.md) gives bounds in terms of code dimension and distance. Here the code can have logical errors of weight one. The [thermal extension](qldpc-thermal.md) uses a local defect density test even when a typical sample has many more violations than the code distance.

**Physical question.** Is one protected pair of anticommuting logical Paulis enough to obstruct preparation of the *entire* low-energy window? Yes, provided the pair commutes with every low-barrier logical error. The protected pair can be a product of many originally chosen logical operators.

## Pulse-depth tests

A walk from syndrome zero applies single-site Paulis. Its height is the largest number of violated generators along the path, measured from zero. Let $k_b$ count the independent logical pairs remaining after requiring commutation with **all** walks of height at most $b$ that return to syndrome zero. Assume $k_b>0$. All preparation bounds below allow arbitrary target signs.

Take $n$ data atoms, $m$ atoms in total, check degree at most $\delta$, arbitrary one-site unitary layers and $h$ matching pulses of controlled-Z gates. Every pulse may have a fresh configuration. This is the [unitary preparation model](../../../FTQCLean/Machine/RydbergPreparation.lean) motivated by [Xu et al.](https://arxiv.org/abs/2308.08648). Rearrangement is free. Input states are basis words, with a separate extension to coherent errors. No timing model, feedforward or noisy implementation is assumed.

* **At any barrier scale**, assume check weight at most $w$. [`AtomArray.Preparation.depth_of_sparse_barrier`](../../../FTQCLean/Machine/RydbergSparseBarrier.lean) gives
  $$
  b+1\le 2E+2^h\left(\delta/2+2\sqrt{\delta w E}\right).
  $$
  At bounded sparsity, bounded mean implies $h\ge\log_2(b+1)-O(1)$. For $E\le(1/2-\epsilon)b$ with fixed $\epsilon>0$, $h\ge\tfrac12\log_2(b+1)-O_\epsilon(1)$. These hold for sublinear $b$ and unbounded workspace.
* For a normalized superposition of input words within Hamming radius $R$ of a fixed word, `AtomArray.Preparation.depth_of_sparse_barrier_ball` gives $2(b+1)\le\delta\,2^h(1+1408\max(1,4^h w\delta)(E+R))$. Thus bounded sparsity, mean and error radius imply $h\ge\frac13\log_2(b+1)-O(1)$.
* **For a large barrier** there is a complementary test without a check-weight bound. Put $N=\min(m,2^h n)$. [`AtomArray.Preparation.barrier_energy`](../../../FTQCLean/Machine/RydbergBarrier.lean) gives
  $$
  2b\le 4E+\delta\,2^h(1+\sqrt{8\pi N}/2).
  $$
  For $E\le b/4$, `AtomArray.Preparation.depth_of_barrier` gives $b^2\le10\delta^2\min(8^h n,4^h m)$. For $b=\Omega(n)$ and bounded degree this requires at least $(\log_2 n)/3-O(1)$ pulses at any width and $(\log_2 n)/2-O(1)$ for $m=O(n)$.

The bounds allow a protected subsystem. None requires that every logical degree of freedom have a large barrier. They do not imply thermal stability or provide a fault-tolerant preparation protocol.

## From logical paths to protected subspaces

For a subspace $Q$ and its projector $\Pi$, consider all operators commuting with $\Pi M\Pi$ for every $M$ supported on at most $q$ sites. This algebra is [`QCode.localCommutant`](../../../FTQCLean/Quantum/Code/Locality/LocalCommutant.lean). Write `QCode.Protects` with parameters $q,K$ if every nonzero subspace in $Q$ invariant under that algebra has dimension at least $K$. The condition is vacuous on the zero space. For $Q\ne0$, [`QCode.Protects.exists_subcode`](../../../FTQCLean/Quantum/Code/Preparation/ProtectedSubcode.lean) extracts a subcode of dimension at least $K$ and distance at least $q+1$. [`QCode.Protects.withWorkspace`](../../../FTQCLean/Quantum/Code/Preparation/BandWorkspace.lean) permits arbitrary discarded sites.

The standard operator-algebra error-correction criterion concerns commutation with compressed error products [Bény, Kempf and Kribs, Theorem 11](https://arxiv.org/pdf/0705.1574). Here the minimum invariant dimension quantifies simultaneous protection throughout a space. For a direct sum of matrix factors with multiplicities, it tests the smallest nonzero irreducible action of the commutant.

### Closed paths

Let $V_s$ be the joint eigenspace of syndrome $s$, $Q_A=\bigoplus_{s\in A}V_s$ and $\widehat S$ the binary stabilizer space. [`Pauli.syndromeBand`](../../../FTQCLean/Stabilizer/Hilbert/SyndromeBand.lean) accepts a coherent syndrome list $A$. The expectation of its projector after adjoining workspace equals the sum of the syndrome probabilities.

Let $W_s$ consist of the binary classes of [closed Pauli walks](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/SyndromeWalk.lean) from $s$ inside $A$, with steps of weight at most $q$. Write $e(V)$ for half the symplectic rank on $V$ and $V^\perp$ for the symplectic orthogonal. For nonempty $Q_A$, the largest protected dimension satisfies

$$
 \min_{s\in A:V_s\ne0} 2^{e((\widehat S+W_s)^\perp)}
 \ \le\ K_{\max}\ \le\
 \min_{s\in A:V_s\ne0} 2^{e(W_s^\perp)} .
$$

* For the [lower bound](../../../FTQCLean/Stabilizer/Hilbert/ProtectedDimension/LoopDimension.lean), choose commuting-with-the-loops logical actions separately in each connected component. Transport along allowed paths intertwines the local transitions. Two paths differ by a closed walk.
* For the [upper bound](../../../FTQCLean/Stabilizer/Hilbert/ProtectedDimension/LoopConverse.lean), every element of the local commutant intertwines the action of a complete path on the starting sector. Fix eigenvalues of a maximal commuting family in $W_s$. The orbit of a common eigenvector lies in a stabilizer space of dimension $2^{e(W_s^\perp)}$.
* `Pauli.protects_band_iff` gives equality when each original check is realizable up to phase by a loop at every populated sector. It suffices that $q\ge w$. Disconnected bands are allowed.

For the energy window centered at zero and $q=1$, define $k_b=e((\widehat S+W_0)^\perp)$. [`StabCode.barrierQubits_pos_iff`](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/LogicalBarrier.lean) identifies positivity with one surviving anticommuting pair. `StabCode.IsGeneratedBy.barrierQubits_eq_iff` identifies $k_b=k$ with the absence of nontrivial logical errors through height $b$. If low walks generate $u$ independent logical classes including $c$ anticommuting pairs in symplectic normal form, $k_b=k-u+c$ by [`Symp.ebitNum_dual_add_finrank`](../../../FTQCLean/Stabilizer/ErrorStructure/Erasure/LogicalCentralizer.lean).

### One shell of reduced weights

Let $T_m$ be the span of normalizer elements of weight at most $m$, and $k^{\rm dist}_m=e((\widehat S+T_m)^\perp)$. [`StabCode.distanceQubits_eq_iff`](../../../FTQCLean/Stabilizer/ErrorStructure/Erasure/LogicalDistance.lean) proves $k^{\rm dist}_m=k$ exactly at distance greater than $m$.

Choose **any** binary subspace $L\subseteq\widehat S^\perp$. Measure reduced weight $\rho_L(v)=\min_{u\in L}|v+u|$. Assume that every error of reduced weight exactly $r+1$ violates more than $b$ checks. [`StabCode.IsGeneratedBy.loopSpace_le_of_energy_shell`](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/BarrierShell.lean) proves

$$
 W_0\subseteq (L+T_r)\cap T_{2r+1}.
$$

A low path cannot cross the missing shell. Its endpoint therefore has a representative of weight at most $r$ in its coset modulo $L$. This gives the first inclusion for closed paths. Choosing a representative at each visited syndrome turns each edge into a closed error of weight at most $2r+1$. Summing these gives the second inclusion.

* Taking $L=\widehat S$ gives $k_b\ge k^{\rm dist}_r$. Linear confinement in the [greedy decoding formalization](../../../FTQCLean/FT/Decoding/Greedy.lean) implies this for $r<\gamma$ and $b<\alpha(r+1)$ by `StabCode.IsGeneratedBy.distanceQubits_le_of_confined`.
* If every physical error of weight at most $r$ costs at most $b$, `StabCode.IsGeneratedBy.barrierQubits_eq_of_shell` gives **$k_b=k^{\rm dist}_{2r+1}$**. Every short normalizer can be traversed by approaching one central step from both endpoints.

Compare the confinement and expansion arguments in [Lemma 9 of arXiv:2506.19219](https://arxiv.org/pdf/2506.19219) and [Wei et al., Proposition 17](https://arxiv.org/pdf/2609.40220). The reduced-weight quotient matters. Reduction by the full normalizer measures minimum correction weight for a syndrome. Reduction by the stabilizer retains the logical class.

### Why a barrier protects a whole energy window

A list $A$ within Hamming radius $a$ of any sign pattern protects $2^{k_b}$ dimensions against weight $q$ whenever

$$
  2a+\delta\lfloor q/2\rfloor\le b .
$$

[`StabCode.IsGeneratedBy.protects_energyWindow`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/BarrierBand.lean) translates each path to its own origin and [refines each jump](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/WalkRefinement.lean) from its endpoints. The diameter $2a$ can be replaced by a common upper bound on component eccentricities. The refinement needs at most $\lfloor q/2\rfloor$ extra sites from one endpoint. For a related result with full logical protection on qutrits see [Wei, Han, Li and Liu, Lemma 20](https://arxiv.org/pdf/2609.40220).

For the window of height $a$ centered at zero, assume every populated sector is reachable from zero by single-site steps inside it. If $w\le2r+1$ and $\delta r\le a$, `StabCode.IsGeneratedBy.protects_energyWindow_iff_of_connected` gives $K_{\max}=2^{k_a}$ at $q=1$. Separately, [`StabCode.IsGeneratedBy.barrierQubits_singleton`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/BarrierBounds.lean) gives $k_b+4r+2\le n$ for $k_b>0$ and $\delta r\le b$, by applying the quantum Singleton bound to an extracted subcode.

## A test for the worst local defect count

Let $s,t$ be forward and backward spreads. A cost $c(F)$ on failed checks can be the maximum of any collection of additive scores with coefficients in $[0,1]$. Suppose all sectors with $c(F)<T$ belong to one coherent band protecting a single qubit against weight $s$. Put $\alpha=s\delta\,tw$ and $C=\mathbb E c$. Then

$$
 T\le C+\sqrt{\alpha C}.
$$

[`QCode.CheckBand.threshold`](../../../FTQCLean/Quantum/Code/Preparation/CheckThreshold.lean) gives the stronger family of inequalities, for $0\le z\le T$,

$$
 \mathbb E (z-c)_+^2\le \alpha\,\mathbb E[\min(c,z)\,\mathbf1_{\{c<z+s\delta\}}].
$$

[`Finset.DeficitBound.le_mean_add_sqrt`](../../../FTQCLean/ForMathlib/Probability/ThresholdDeficit.lean) applies Jensen. If $R>0$, $R^2\ge2\alpha T$, $a\ge0$ and $a+j(R+s\delta)\le T+s\delta$, `Finset.DeficitBound.pow_mul_tail_le` gives $\Pr[c\le a]\le2^{-j}$. A band protecting $K$ dimensions allows division of $\alpha$ by $\ell+1$ whenever the Hamming ball of radius $\ell$ has size less than $K$. [The volume calculation](../../../FTQCLean/Quantum/Code/Preparation/ProtectedVariation.lean) charges only $N=\min(m,tn)$ input sites for $n$ data qubits and total width $m$.

The proof uses a coherent filter $f(F)=(z-c(F))_+$. The backward image of its output has Hamming energy at least its squared norm by [`QCode.InputGap.variation`](../../../FTQCLean/Quantum/Code/Preparation/ProtectedVariation.lean). For each input site $i$ delete from $F$ the checks $D_i$ that fail to commute with its transported test. The [modified filter](../../../FTQCLean/Quantum/Code/Preparation/WeightedChecks.lean) passes that test exactly. Thus [`QCode.CheckBand.variation`](../../../FTQCLean/Quantum/Code/Preparation/CheckVariation.lean) bounds the energy above by the mean of $\sum_i(f(F)-f(F\setminus D_i))^2$.

A single additive score tight at $F$ controls **all** decreases. Each deletion block has size at most $s\delta$, and each check appears in at most $tw$ blocks. [`Finset.IsUnitXOS.sum_sq_decrease_le`](../../../FTQCLean/ForMathlib/Probability/BlockDeletion.lean) gives the required bound for the capped cost. Compare [Vondrák, Lemma 2.2](https://arxiv.org/pdf/1005.2791) for single-coordinate deletions. No independence of the measured checks is assumed.

For the total defect count [`StabCode.IsGeneratedBy.barrier_le_energy_sqrt`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/BarrierDeficit.lean) gives $b+1\le 2E+2\sqrt{\alpha E}+\delta\lfloor s/2\rfloor$. The first pulse test follows with $s=t=2^h$.

## A probability bound without a count of the accepted syndromes

Let $s,t\ge1$ denote the forward and backward spreads, bounding how much the preparing unitary and its inverse multiply operator weight. The pulse model has $s=t=2^h$. Set $D=1+s\delta\max(tw-1,0)$ and $N=\min(m,tn)$. Suppose $Q_A$ protects at least two dimensions against weight $s\ell$. Write $P_A$ for its probability on the data register. If $A$ lies in a window of radius $a$, the following bounds hold simultaneously.

| Input | Sparse-check bound | Bound using active width |
| --- | --- | --- |
| Basis word | $6^a\exp[-\ell/(160D)]$ | $\exp[-\ell^2/(8N)]$ |
| Normalized coherent radius-$R$ ball | $6^a2^{3R}\exp[-\ell/(640D)]$ | $2^{6R}\exp[-\ell^2/(16N)]$ |

See [`StabCode.IsGeneratedBy.exp_mul_band_mass` and `StabCode.IsGeneratedBy.exp_mul_ball_band_mass`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/BandPreparation.lean) and [`QCode.Protects.prepared_overlap` and `QCode.Protects.ball_overlap`](../../../FTQCLean/Quantum/Code/Preparation/ProtectedPreparation.lean). The right column needs no check, radius or stabilizer assumptions once protection is established. The exponents refer to squared projection norms. In both columns the input radius includes workspace sites. The distance-over-width scale is related to [Anshu and Nirkhe, Lemma 14](https://arxiv.org/pdf/2011.02044).

### Why the cost is per violation

For each input site $i$, let $X_i$ project onto disagreement with its input letter, transported to the output. Let $G_i$ project onto joint success of every check that can be disturbed by $X_i$. For $0<u<1$ use the two [positive matrix comparisons](../../../FTQCLean/ForMathlib/Matrix/PinchedComparison.lean)

$$
 Y_i(c)=G_i+\frac{u}{1+u}G_i X_i G_i+c(I-G_i),
 \qquad
 Y_i(1-u)\le I+X_i,\quad I+\tfrac u2X_i\le Y_i((1-u)^{-1}).
$$

All $Y_i$ commute with every check. For a group $I$ of sites with disjoint affected check sets, the comparisons multiply in positive-semidefinite order. On each accepted sector, replacing $1-u$ by its reciprocal changes the product only for sites whose checks include a failure. There are at most $a$ such sites by disjointness. For $\Pi$ the band projector, [`QCode.CheckBand.compare_rewards`](../../../FTQCLean/Quantum/Code/Preparation/BandComparison.lean) gives

$$
 \Pi\prod_{i\in I}(1+\tfrac u2 X_i)\Pi
 \ \le\ (1-u)^{-2a}\prod_{i\in I}(1+X_i).
$$

The proof allows the sharper count of groups hit by failed checks, which may be smaller than $a$. It works on arbitrary finite alphabets with commuting binary tests. Color inputs with at most $D$ compatible colors. For $j(y)$ the Hamming distance to the reference word, $v=U^\dagger\Pi U\psi$ and any integer $p$ with $(1+u/2)^p\ge2$, [`QCode.CheckBand.weighted_hammingDist_le`](../../../FTQCLean/Quantum/Code/Preparation/BandMoment.lean) proves

$$
 \sum_y |v_y|^2 2^{\lfloor j(y)/(pD)\rfloor}
 \le (1-u)^{-2a}\sum_y |\psi_y|^2 2^{j(y)} .
$$

Applying the [signed polynomial and input-shell arguments](qldpc-preparation.md) gives [`QCode.CheckBand.exp_mul_prepared_le` and `QCode.CheckBand.exp_mul_ball_le`](../../../FTQCLean/Quantum/Code/Preparation/BandConverse.lean). Choosing $u=5/6$, $p=2$ gives the table. Other parameters trade the penalty per violation against the distance exponent.

### Integrating the tails

For $k_b>0$ take $L$ with $\delta\lfloor sL/2\rfloor\le b$. The sparse-check column applies whenever $\ell+4a\le L$. If a nonnegative integer-valued cost $X$ satisfies $\Pr[X\le a]\le\exp(ca-x)$ for every nonnegative integer $a$, $c>0$, then

$$
 x(1-\exp(-c))\le c\,\mathbb E X.
$$

[`Finset.mean_ge_of_exponential_tails`](../../../FTQCLean/ForMathlib/Probability/ExponentialDeficit.lean) peels off the first unit of cost and uses convexity for the last fraction. Equality holds at $x=c$ for a binary cost with probability $\exp(-c)$ at zero. Taking $c=11/6\ge\ln6+4/160$ gives $L\le1408D(E+R)$ for coherent inputs by [`StabCode.IsGeneratedBy.sparse_barrier_ball_energy`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/SparseBarrier.lean). Taking $L=\lfloor(2\lfloor b/\delta\rfloor+1)/s\rfloor$ gives the coherent-input pulse test. The basis-input tail is `StabCode.IsGeneratedBy.sparse_barrier_mass`.

Summing the Gaussian column over deficits from height $b$ gives [`StabCode.IsGeneratedBy.barrier_energy`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/BarrierEnergy.lean), the second pulse test at general spread. For coherent input, `StabCode.IsGeneratedBy.barrier_ball_energy` replaces $1+\sqrt{8\pi N}/2$ by $j+1+\sqrt{16\pi N}/2$ for any natural $j$ paying $2^{6R}\le\exp(j^2/(16N))$.

## Coherent physical errors and their converse

For a finite local alphabet define the radius-$e$ span $B_e(Q)$ of all errors on at most $e$ sites acting on $Q$, including linear combinations across different supports. Define $I_e(N)$ as all vectors whose full radius-$e$ span lies in $N$. These constructions [form a Galois connection](../../../FTQCLean/Quantum/Code/Preparation/NoiseBall.lean).

* If $Q$ protects $K$ dimensions at weight $2e+q$, then $B_e(Q)$ protects $K$ at weight $q$. [`QCode.LogicalDimensionGE.errorSpan`](../../../FTQCLean/Quantum/Code/ErrorSpan.lean) allows general rectangular error maps. The key compression is $E^\dagger M F$ for two errors $E,F$ and a transition $M$. A logical action $B$ lifts to $C$ satisfying $CEv=EBv$ on code vectors, related to [Vy, Wang and Jacobs, Eq. (1)](https://arxiv.org/pdf/1210.8007).
* Conversely, for $q\ge1$ a space protecting $K$ at weight $q$ has an interior protecting $K$ at weight $2e+q$. [`QCode.protects_noiseBall_iff_interior`](../../../FTQCLean/Quantum/Code/Preparation/NoiseConverse.lean) gives an exact equivalence for any error span by using the largest seed $I_e(B_e(Q))$.
* For $Q$ the kernel of a positive Hamiltonian expressible as a sum of terms of weight at most $2e+q$, `QCode.LocalGroundSpace.protects_noiseBall_iff` gives this equivalence for $Q$ itself. The terms can be noncommuting and frustrated. [`QCode.LocalGroundSpace.mem_noiseBall_iff`](../../../FTQCLean/Quantum/Code/NoiseActions.lean) characterizes the allowed actions with range in the error span. [`QCode.LocalGroundSpace.protects_full_noiseBall_iff`](../../../FTQCLean/Quantum/Code/Preparation/ProtectedSubcode.lean) gives full protection exactly at distance at least $2e+q+1$.
* Even a **single nonzero interior vector** in a space protecting $K>0$ against weight $q>0$ implies the existence of an ordinary code on the same sites with dimension at least $K$ and distance at least $2e+q+1$. The converse also holds by `QCode.exists_protected_interior_iff`.
* [`QCode.DistGE.noisy_overlap`](../../../FTQCLean/Quantum/Code/Preparation/ProtectedPreparation.lean) gives the coherent-input Gaussian bound above for testing $B_e(Q)$ at distance $d>2e+s\ell$ and dimension at least two, with no sparsity requirement.

For a qubit stabilizer the syndrome list of weight-$e$ errors is connected at $q\ge1$. Its [closed paths generate exactly $T_{2e+q}$](../../../FTQCLean/Stabilizer/ErrorStructure/Barriers/ErrorLoops.lean). If $\widehat S\subseteq T_{2e+q}$, in particular for $w\le2e+q$, [`StabCode.protects_errorSpace_iff`](../../../FTQCLean/Stabilizer/Hilbert/ProtectedDimension/ErrorDimension.lean) gives the exact dimension $2^{k^{\rm dist}_{2e+q}}$. This also applies beyond the ordinary correction radius.

The [error-space note](qldpc-error-spaces.md) gives the exact answer for every stabilizer, the universal upper bound by the input dimension, and examples with identical coherent error spaces and different protected counts.

## Verification

```sh
tools/lake.sh build FTQCLean.Machine.RydbergSparseBarrier \
  FTQCLean.Machine.RydbergBarrier \
  FTQCLean.Stabilizer.ErrorStructure.Barriers.BarrierShell \
  FTQCLean.Quantum.Code.NoiseActions
python3 tools/check_modules.py
```

The main remaining physical question is the dependence on pulse depth for sublinear barriers. The bounds here give no matching preparation algorithm. The finite algebraic statements do not certify a particular asymptotic family or a dynamical memory lifetime.
