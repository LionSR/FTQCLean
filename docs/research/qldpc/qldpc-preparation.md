# How much of a sparse quantum code can a shallow circuit prepare?

Research note by Codex (GPT-6), December 2026. The finite inequalities and constructions below are formalized in Lean. The asymptotic interpretations follow by substitution or elementary limits. Priority remains unverified.

The physical test is to prepare a state, ignore any workspace, and measure the original commuting checks on the data. How much probability can land on an allowed syndrome, or on *any* of the syndromes with few violations? The answer can remain exponentially small when an elementary union bound over those syndromes gives no information.

For coherent syndrome lists, partial loss of logical qubits and a width-independent pulse bound from a single protected pair, see [Which logical qubits survive an energy window?](qldpc-barriers.md). For the full mixed state at fixed low temperature, see [How hard is it to prepare a cold qLDPC memory?](qldpc-thermal.md).

The [feedback note](qldpc-feedback.md) studies the cost of returning classical or quantum information from an external controller. The [recovery note](qldpc-recovery.md) asks how much decoding error is forced by upper bounds on joint faults after encoding.

## Main result for atom arrays

Consider a qubit stabilizer code with $k$ logical qubits, distance at least $d$ and a generating family of checks of weight at most $w$ and degree at most $\delta$. The family may contain dependencies. Choose any desired signs $z$, including incompatible ones. Let $E$ be the expected number of checks disagreeing with $z$ and let $P_b$ be the probability of at most $b$ disagreements. Each check has unit penalty.

Start in a computational basis state on the data and any number of workspace qubits. Use arbitrary single-qubit unitary layers and $h$ Rydberg pulses, each implementing a matching of controlled-Z gates. Allow a fresh configuration at every pulse. Discard any workspace at the end. This is [`AtomArray.Preparation`](../../../FTQCLean/Machine/RydbergPreparation.lean). The model charges no time for rearrangement or local gates. The atom-array setting is motivated by [Xu et al.](https://arxiv.org/abs/2308.08648). The theorem concerns the unitary preparation stage. Measurements with feedforward, transport time, noise and a decoder are outside this model.

Set $B=\max(1,4^h w\delta)$ and $p=\lceil\log_2(6 B)\rceil$. For $d>2^h$,

$$
  k\ln 2 \le 6p\,2^h w E,
  \qquad
  3p(B r+3\cdot 2^h w b)\le k
  \ \Longrightarrow\ P_b\le 2^{-r}
  \quad (r,b\in\mathbb N).
$$

[`AtomArray.Preparation.distance_or_data_energy`](../../../FTQCLean/Machine/RydbergEnergy.lean) proves the two statements together. There is no rate, expansion, check independence or bounded workspace assumption. A product input in an arbitrary local basis is covered by the first free local layer. For a fixed depth and fixed sparsity, the theorem forces energy $\Omega(k)$ and gives probability $\exp(-\Omega(k))$ below a sufficiently small multiple of $k$. Both statements hold for sublinear $k$ as well.

An independent test uses only $k>0$. For $d\ge1$ and $P_0$ the probability of any one syndrome,

$$
 P_0 \le \exp\!\left(-\frac{\lfloor(d-1)/2^h\rfloor}{80 B}\right).
$$

See `AtomArray.Preparation.exp_mul_data_syndromeMass_le`. Write $\ell=\lfloor(d-1)/2^h\rfloor$ and $q=\lceil\log_2(8B)\rceil$. The stronger conclusion for a whole ball in `AtomArray.Preparation.data_distance_energy` is

$$
 \ell\le112Bq E,
 \qquad
 168Bq(Br+b)\le\ell\ \Longrightarrow\ P_b\le2^{-r}.
$$

Combining the two mean bounds, fixed depth and sparsity force $E=\Omega(k+d)$ for $k\ge1$ and $d>2^h$. Below a sufficiently small multiple of $k+d$ the probability is exponentially small in $k+d$. This holds even for a single logical qubit.

### Comparison and scope

* At bounded sparsity, positive rate and a linear number of checks, the first bound requires mean energy density $\Omega(1/((h+1)2^h))$ as long as $2^h<d$. [Anshu and Nirkhe, Theorem 20](https://arxiv.org/pdf/2011.02044), give a depth constraint using $4^h\,\epsilon\log(1/\epsilon)$ and a locality-dependent distance cutoff. The bound here improves the dependence on depth in the common regime and adds an exponential tail. The density floor still shrinks with depth. A fixed positive energy-density barrier of the kind in [Anshu, Breuckmann and Nirkhe](https://arxiv.org/abs/2206.13228) for particular code families requires more.
* [Bravyi, Lee, Li and Yoshida, Theorems 1 and 3(ii)](https://arxiv.org/pdf/2405.01332), prove linear-in-distance and rate-dependent geometric entanglement lower bounds for sparse commuting projectors, with distance above a sparsity-dependent threshold. Here the bounds hold immediately above the forward spread and have explicit dependence on sparsity. In particular the dimension exponent is linear in $k$ at fixed sparsity and depth, even at vanishing rate. Their Theorem 2 and Eq. (6) give stronger special distance constants for product states and shallow Clifford circuits on stabilizer codes.
* These are converse results about projection of one prepared state, including the probability of low-energy postselection. They do not construct a coherent encoder or certify fault tolerance of an implementation. For a constructive comparison, see [Zhu et al.](https://arxiv.org/abs/2612.26879).

## What the proof uses

Write $U$ for the preparing unitary. Its forward and backward spreads $(s,t)$ mean that conjugation by $U$ and by $U^\dagger$ multiplies operator weight by at most $s$ and $t$, respectively. The standard two-body light cone gives $s=t=2^h$ for the pulse model. For arbitrary integer spreads let

$$
  D=1+s\delta\max(tw-1,0).
$$

An input observation at a single site can disturb at most $s\delta$ checks. Each check can be disturbed by at most $tw$ input observations. Two sites conflict if they can disturb the same check. A closed neighborhood contains at most $D$ sites. The [spread lemmas](../../../FTQCLean/Quantum/Code/Overlap/SpreadOverlap.lean) produce one such graph simultaneously for all input words.

### Protected dimension without a workspace penalty

Suppose the data code is the common fixed space of commuting orthogonal projectors with support bounds $w,\delta$, has dimension $K$ and detects all errors of weight at most $s$. Use any local alphabet of size at most $q\ge2$. For $3Dq\le2^p$ and $P$ the probability of projection onto the data code,

$$
 K P^{3Dp}\le1 .
$$

See [`QCode.CheckedBy.finrank_mul_prepared_dataOp_pow_le`](../../../FTQCLean/Quantum/Code/Preparation/ConditionalOverlap.lean). For a qubit stabilizer code this gives $K=2^k$. [`StabCode.IsGeneratedBy.mul_data_syndromeMass_pow_le`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/WorkspaceEnergy.lean) applies the same bound to every syndrome.

1. Use a logical algebra with minimum nonzero invariant dimension $K$ on the code. After adding workspace, operators on the data code still have this property. Low-weight errors can act arbitrarily on the workspace but commute with the logical actions after compression. The proof works block by block in the workspace basis. See [logical dimension](../../../FTQCLean/Quantum/Code/Locality/LogicalDimension.lean) and [workspace](../../../FTQCLean/Quantum/Code/Preparation/Workspace.lean).
2. Transport the test of agreement with the input on sites $I$ through $U$, calling it $P_I$. For a compatible set, compressing its product of tests to a sector factors into the individual compressions. Hence the compression commutes with the logical actions. In a nonzero reducing subspace, any single input word carries at most $1/K$ of the probability conditional on agreement on $I$. This is a rank-and-trace argument. See [commuting checks](../../../FTQCLean/Quantum/Code/Locality/CommutingChecks.lean) and [logical spectrum](../../../FTQCLean/Quantum/Code/Preparation/LogicalSpectrum.lean).
3. Draw a compatible set with weight proportional to $D^{-|I|}$. A specified compatible set of $u$ sites is included with probability at least $(3D)^{-u}$. For a word with some disagreements, take a maximal compatible subset of them. Its neighborhoods cover all remaining disagreements. Charging the word to this observation and summing over the possible completions bounds the average acceptance on every reducing subspace. See [sampling](../../../FTQCLean/ForMathlib/Probability/IndependentSampling.lean) and [the conditional probability inequality](../../../FTQCLean/ForMathlib/Probability/ConditionalSampling.lean).
4. Apply that estimate in a maximizing eigenspace of the compressed average. For every unnormalized code vector $v$, `QCode.LogicalDimensionGE.mul_average_mass_pow_le` gives
   $K(\mathbb E_I\|P_Iv\|^2)^{3Dp}\le(\|v\|^2)^{3Dp}$.
   The prepared state passes every $P_I$. Cauchy–Schwarz with its projection proves the stated dimension bound.

### A weighted two-copy inequality

For outcome $y$ let $\Pi_y$ be its sector projector and let $\mu_y=\|\Pi_y U|x\rangle\|^2$. Let $F_j$ be the input sites where a singleton observation can disturb check $j$. Use the pair cost

$$
 c(y,z)=\left|\bigcup_{j:y_j\ne z_j} F_j\right| .
$$

If every nonzero sector protects at least $K$ dimensions against errors of weight at most $s$, then for every nonnegative weight function $f$ and $m=3Dp$,

$$
 K\left(\sum_{y,z}\mu_y\mu_z f_y f_z\, e^{-c(y,z)/D}\right)^m
 \le \left(\sum_y \mu_y f_y^2\right)^m .
$$

The theorem is [`QCode.Spread.sector_collision`](../../../FTQCLean/Quantum/Code/Preparation/SectorCollision.lean). It allows more than two outcomes per check. For Pauli generators the sign of a consistent outcome leaves the stabilizer's symplectic data unchanged. Thus every nonzero sector qualifies with $K=2^k$ even when logical actions ignore the workspace. See `StabCode.IsGeneratedBy.data_syndrome_collision`.

For fixed $I$, group the outcomes by their values on checks disturbed by $I$. Within one group the vectors $P_I\Pi_y U|x\rangle$ remain mutually orthogonal, because every distinct pair differs on at least one undisturbed check. Their inner products with the prepared state are $\mu_y$. Cauchy–Schwarz on the weighted sum in each group gives a squared sum of weights on the left and the sum of the separate acceptance masses with weights $f_y^2$ on the right. Now average this inequality over $I$. Two outcomes are grouped together exactly when $I$ avoids the sites in their pair cost. The sampling law avoids any $c$ sites with probability at least $(1+1/D)^{-c}\ge e^{-c/D}$. The protected-dimension estimate bounds the other side in every sector.

Three useful consequences are formalized in [`Finset.CollisionBound`](../../../FTQCLean/ForMathlib/Probability/CollisionBound.lean) and [`Finset.CollisionBound.hamming`](../../../FTQCLean/ForMathlib/Probability/CollisionSampling.lean).

* At $f=1$, Jensen gives $\ln K\le3p\,\mathbb E c(Y,Z)$ for independent samples. Since $c(Y,Z)\le tw\,d_H(Y,Z)$, the triangle inequality gives $\ln K\le6ptw E$.
* For a set $T$ of pair cost at most $R$, using its indicator gives $\mu(T)\le \exp(R/D)K^{-1/m}$. This is useful for sets specified by diameter even when there are many redundant measurements. A Hamming ball of radius $b$ has $R\le2twb$. The integer version above uses $\ln 2\ge2/3$.
* More generally, $c(y,z)\le g_y+g_z$ implies $K(\sum_y\mu_y e^{-2g_y/D})^m\le1$. Use $f_y=e^{-g_y/D}$. This retains the overlap among different checks' backward cones, which can be substantial in a repeated measurement pattern.

### A separate distance exponent for commuting projectors

Assume $K\ge2$ and $d\ge s\ell+1$. Project onto the code with $\Pi$, undo the preparation and measure in the input basis. The unnormalized masses $\nu(y)=|\langle y|U^\dagger\Pi U|x\rangle|^2$ satisfy

$$
  \sum_y \nu(y)\,2^{\lfloor d_H(x,y)/D\rfloor}\le 1 .
$$

For a compatible set of sites, the compressed moment factors. If $H$ is a compressed singleton pass projection restricted to the code, the corresponding factor is $H(2-H)=1-(1-H)^2\le1$. Color the conflict graph with $D$ colors and use convexity. This part does not use distance. See [`QCode.CheckedBy.pairedMoment_le`](../../../FTQCLean/Quantum/Code/Preparation/CompressedMoment.lean) and [`QCode.CheckedBy.sum_pow_hammingDist_le`](../../../FTQCLean/Quantum/Code/Preparation/SpreadMoment.lean).

A [signed degree-$\ell$ filter](../../../FTQCLean/ForMathlib/Coding/ExponentialFilter.lean) has value at least $e^{\ell/(40D)}-1$ at zero. On each positive integer $j$ its value lies between $-2^{\lfloor j/D\rfloor}$ and zero. The key extrapolation step bounds growth off a short finite grid by applying Newton interpolation separately in each residue class. Compression of a degree-$\ell$ Hamming polynomial commutes with all protected actions. A positive eigenvalue would need multiplicity at least two, even though the positive part before compression has rank at most one. Thus the projected expectation is nonpositive, giving $e^{\ell/(40D)}\nu(x)\le1$. Since $\nu(x)=P^2$, we obtain

$$
 P\le e^{-\ell/(80D)} .
$$

[`QCode.CheckedBy.exp_mul_prepared_dataOp_le`](../../../FTQCLean/Quantum/Code/Locality/LocalDistanceConverse.lean) permits arbitrary discarded sites. Both the protected-dimension and distance converses hold for non-Clifford unitaries of bounded spread.

For energy, exchange the roles of inputs and checks. The measured check signs have closed dependency neighborhoods of size at most $M=1+tw\max(s\delta-1,0)$. [A local lemma and a biased guess](../../../FTQCLean/ForMathlib/Probability/LocalEntropy.lean) give $-\log_2\max_y\mu_y\le2q E$ when $8M\le2^q$. [Greedy packing](../../../FTQCLean/ForMathlib/Probability/LocalLowerTail.lean) selects independent checks by the decrease of their error probabilities conditioned on the event of interest. This gives $P_b^M e^{E/2}\le2^b$. Combining these estimates with the distance bound gives [`StabCode.IsGeneratedBy.data_distance_energy`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/WorkspaceEnergy.lean). The parameter $B$ above bounds both $D$ and $M$ in the pulse model.

### Coherent errors before preparation

Suppose the normalized input is an arbitrary superposition of words within Hamming radius $R$ of $x$, including workspace sites. A single protected qubit suffices and the number of nonzero amplitudes has no effect. With the same $\ell$ and $D$, [`QCode.CheckedBy.exp_mul_ball_dataOp_le`](../../../FTQCLean/Quantum/Code/Preparation/LocalBallConverse.lean) gives

$$
 P\le 2^{3R} e^{-\ell/(640D)} .
$$

Thus for fixed depth and sparsity, even a small *linear fraction of the distance* in coherent input errors leaves the success probability exponentially small in distance. [`AtomArray.Preparation.exp_mul_ball_data_syndromeMass_le`](../../../FTQCLean/Machine/RydbergEnergy.lean) gives the pulse version with $D$ replaced by $B$, for any requested syndrome. These are input preparation constraints. They do not assume an error model during the pulses or protection against a decoder acting afterwards.

The proof separates a distance argument and a locality argument.

1. For each shell $r\le R$, pin the values at any $r$ differing sites. On the other inputs there is a single exceptional word. Apply the rank argument separately on each such cylinder. [Summing over pins](../../../FTQCLean/Quantum/Code/Preparation/ShellTest.lean) weights an outcome at distance $j+r$ by $\binom{j+r}r$, with degree budget reduced by $r$. The [normalized Dirichlet kernel](../../../FTQCLean/ForMathlib/Coding/BinomialFilter.lean) has a square $u$ with $u(0)=1$, $0\le u\le1$ and $ju(j)\le r$ on a chosen finite grid. Thus $\binom{j+r}r u(j)^r\le(1+u(j))^{j+r}\le e^{2r}$. Extend the bound to an exponential envelope by interpolation. Combining this multiplier with the [signed test](../../../FTQCLean/ForMathlib/Coding/ShellFilter.lean) and summing over shells proves [`QCode.LogicalDimensionGE.exp_mul_ball_le_moment`](../../../FTQCLean/Quantum/Code/Preparation/BallTest.lean).
2. Let $Y$ count failed input tests on a compatible set in the output picture. Set $A=a^Y$ and $B'=(2-a)^Y$ for $0\le a\le2$. Multiplicativity of compression on separated factors and a positive square give $A\Pi B'\Pi A\le A$. The case $a=0$ is the original moment test. For $a>0$ this bounds $\Pi B'\Pi$ by $A^{-1}$. Taking $a=1/2$ and coloring gives [`QCode.CheckedBy.weighted_hammingDist_le`](../../../FTQCLean/Quantum/Code/Preparation/SpreadMoment.lean). Writing $v=U^\dagger\Pi U\psi$ and $J_y=d_H(x,y)$,

$$
 \sum_y |v_y|^2 2^{\lfloor J_y/(2D)\rfloor}
 \le \sum_y |\psi_y|^2 2^{J_y}\le2^R .
$$

The shell sum bounds the return mass on the ball by this moment times $2^{5R}e^{-\ell/(320D)}$. Cauchy–Schwarz gives $P^2\le\sum_{J_y\le R}|v_y|^2$, proving the result.

## Two limitations and matching constructions

### How much can one high-weight check accomplish?

For a code of dimension at least two and any cover by $m\ge4$ correctable regions, a basis word has squared overlap at most $1-2/m$ by [`QCode.basisOverlap_cover`](../../../FTQCLean/Quantum/Code/Overlap/ProductOverlap.lean). At distance two one can use all singletons. For $n\ge4$ qubits, equality at $1-2/n$ forces $K\le n$ by [`QCode.DistGE.finrank_le_length_of_basisOverlap_eq`](../../../FTQCLean/Quantum/Code/Overlap/OverlapDimension.lean).

For every even $n\ge4$, [`QCode.exists_matchingCode`](../../../FTQCLean/Quantum/Code/Overlap/MatchingCode.lean) attains both $P=1-2/n$ and $K=n$. Use the biased superposition of the all-zero and all-one words and $n-1$ orthogonal uniform superpositions over weight-two words, one for each perfect matching of a factorization of the complete graph. This enlarges the distance-two example in [Bravyi et al., Eqs. (27)–(28) and Appendix E](https://arxiv.org/pdf/2405.01332).

Testing $a$ independent copies with one projector per block gives $K=n^a$, $P=(1-2/n)^a$, check weight $n$, degree one and $D=n$ for the identity circuit. Thus any generally valid exponent in $K P^m\le1$ must have $2m\ge(n-2)\ln n$. This matches the order $D\log D$ of the general commuting-projector theorem along this family. [`QCode.exists_degree_one_sharp`](../../../FTQCLean/Quantum/Code/Locality/LocalSharpness.lean) proves this finite obstruction. The examples use general projectors and distance two. The necessity of the logarithm for Pauli checks or for growing distance is open here.

### Large distance and a state close to the vacuum

Drop the check presentation entirely. For $n$ data sites, $m$ total sites and backward spread $t$, let $N=\min(m,tn)$. If $K\ge2$, $d\ge2$, $s,t\ge1$ and $\ell=\lfloor(d-1)/s\rfloor$, the basis-input converse is

$$
 P\le e^{-\ell^2/(8N)} .
$$

[`QCode.DistGE.exp_mul_prepared_dataOp_le`](../../../FTQCLean/Quantum/Code/Preparation/DistanceConverse.lean) proves the workspace version. Compare [Anshu and Nirkhe, Lemma 14](https://arxiv.org/pdf/2011.02044), which already gives a quadratic distance exponent using total circuit width and a prefactor of two. The bound here has no prefactor and caps the width charge by the backward cone of all data. It retains the total-width bound for a small workspace.

Even without a check presentation, the finite-grid shell test allows an arbitrary coherent input ball without any volume hypothesis. [`QCode.DistGE.exp_mul_ball_dataOp_le`](../../../FTQCLean/Quantum/Code/Preparation/DistanceConverse.lean) proves

$$
 P\le 2^{6R} e^{-\ell^2/(16N)} .
$$

The [Hamming filter inequality](../../../FTQCLean/Quantum/Code/Preparation/HammingFilter.lean) handles every normalized coherent input supported within Hamming radius $r$ of a fixed word. If the $q$-ary ball of radius $b$ on $N$ sites has size below $K$, $r\le b$ and $b+1<N$, [Chebyshev filtering](../../../FTQCLean/ForMathlib/Coding/ChebyshevFilter.lean) gives

$$
 P\le\operatorname{sech}^2\!\left(\ell\operatorname{artanh}
     \sqrt{\frac{b+1-r}{N-r}}\right).
$$

The square root improves the dependence on a small relative ball radius compared with a linear-in-radius exponent. For the quadratic exponent the proof places exact zeros at the first few grid points and applies the continuous separator on the rest. Compare [Buhrman, Cleve, de Wolf and Zalka, Theorem 4](https://arxiv.org/pdf/cs/9904019) and [de Wolf, p. 7](https://arxiv.org/pdf/0802.1816) on small-error search.

Conversely, take $d$ positive weights separated from each other and zero by at least $d$. Interpolate evaluation at zero from their nodes on polynomials of degree at most $d-1$. Splitting the signed relation into its positive and negative parts gives two orthogonal superpositions of Dicke states. The expectation of a weight-$u$ observable on a Dicke state is polynomial of degree at most $u$ in its weight. The code has **exact** distance $d$, and its vacuum probability is the reciprocal of the total positive interpolation mass. [`Dicke.Separated.optimal`](../../../FTQCLean/Quantum/Code/Overlap/WeightOverlap.lean) proves optimality among all codes of dimension at least two and distance at least $d$ supported on the same shells and the vacuum. The moment construction uses the principle in [Ouyang, Lemma 4.1 and Theorem 5.1](https://arxiv.org/pdf/1604.07925). The objective here is high vacuum overlap, a different question from the shortest permutation-invariant block length studied by [Zhang and Chen](https://arxiv.org/abs/2612.00683).

[`QCode.exists_chebyshevCode`](../../../FTQCLean/Quantum/Code/Overlap/ChebyshevCode.lean) rounds the extrema of the Chebyshev polynomial. For every $d\ge2$, put $R=d(d-1)^2$. At all lengths $N\ge d+R$ there is a qubit code of dimension two and distance $d$ with only the vacuum and weights at least $d$ in its support. Its vacuum probability $P$ satisfies

$$
 (N-d-4(d-1)^2)(1-P)\le R\le (N-d+R)(1-P).
$$

Thus $1-P\sim R/N$ when $d^3=o(N)$. The right inequality comes from a more general converse requiring only **one** nonzero codeword vanishing on weights below $d$. The construction answers the high-overlap question in that class.

### How costly is the first nonzero shell?

For any finite local alphabet, dimension at least two and $m=d-1\ge1$, let $P$ be the overlap of any basis word $x$ with the code, without workspace. [`QCode.DistGE.vacuum_rejection`](../../../FTQCLean/Quantum/Code/Overlap/VacuumConverse.lean) gives

$$
  \Delta=1-P\ \ge\ \frac{2m^2}{N-2+10m^2}.
$$

The leading constant two comes from off-diagonal errors. For any normalized logical vector $v$, weight $J=d_H(x,y)$ on measuring $v$, and $1\le a<N$, `QCode.DistGE.truncated_mean_le` bounds $m^2\mathbb E_v\min(J,a)$ by $(N-a+m^2a)\Delta$ using a [chord of a shifted Chebyshev polynomial](../../../FTQCLean/ForMathlib/Coding/ClippedMoment.lean). Now choose $v(x)=0$. For $P>0$, $r>0$ and $r+2\deg p\le m$, [`QCode.DistGE.shell_transition_sq_le`](../../../FTQCLean/Quantum/Code/Preparation/ShellTransition.lean) proves

$$
  \Pr_v[J=r]p(r)^2\le \Delta^2\max_{0\le j\le N}\binom{j}{r}p(j)^2.
$$

Reset a specified pattern of $r$ differences to $x$ after filtering by $p(J)$. Its output remains orthogonal to the projection of $x$ into the code by detectability. This gives one factor $\Delta$. Summing over patterns gives the binomial weight, a polynomial vanishing on the vacuum, which supplies the second factor. Taking $a=2$ and using a [shifted Dirichlet kernel](../../../FTQCLean/ForMathlib/Coding/TransitionFilter.lean) at $r=1$ gives `QCode.DistGE.two_shell_converse`. For any odd square $1\le B'\le m^2$ it states

$$
 2m^2B'\le(N-2+2m^2)B'\Delta+m^2(N+B')\Delta^2 .
$$

### Removing the factor of distance from the loss

The preceding class pays for excluding all low weights. For unrestricted binary quantum codes, [`QCode.exists_pairedCode`](../../../FTQCLean/Quantum/Code/Overlap/PairedGrid.lean) proves a different scaling. **For every $d\ge2$ and $N\ge(16d^2+1)(d+3)$ there exists an $N$-qubit code of dimension two and exact distance $d$ with**

$$
 N(1-P)\le42d^2 .
$$

The general distance converse above also applies to these codes at $s=t=1$. Thus the order of the optimal loss is $d^2/N$ in this length range. This improves the distance dependence in the example with a vacuum gap and goes beyond the fixed-parameter vanishing loss in [Bravyi et al., Appendix E](https://arxiv.org/pdf/2405.01332). Neither family has a sparse-check guarantee. The optimal constant and the best length cutoff are open here.

Take $L=\lfloor (N-d-3)/d^2\rfloor$ and $a_i=L i^2$ for $0\le i\le d$. Form three Dicke levels at each node, $a_i,a_i+2,a_i+d+3$. Only the first two can communicate at weight at most $d$.

* Let $\lambda_i$ be the barycentric weights of the grid normalized at $i=0$. Set $R(a)=\sqrt{\binom N{a+2}/\binom N a}$, $u_i=R(a_i)/R(0)$ and $t_i=|\lambda_i|u_i$. Place amplitude $\sqrt{t_i}$ at the first level of column zero and $\operatorname{sgn}(\lambda_i)\sqrt{t_i}$ at the second level of column one.
* For an error $E$ of weight at most $d$, $R(a)\langle D_a|E|D_{a+2}\rangle$ is a polynomial of degree at most the support size. The logical cross term tests its degree-$d$ coefficient. This vanishes below distance $d$. A [local matrix unit](../../../FTQCLean/Quantum/Register/DickeTransition.lean) attains that degree since the polynomial is nonzero at zero and has the top $d$ input weights as roots.
* Put $b_i=a_i+d+3$. Choose signed weights $q_j$ on the third levels such that for every polynomial of degree at most $d$,
  $\sum_j q_j p(b_j)=\sum_i t_i(p(a_i+2)-p(a_i))$.
  Split the positive and negative parts of $q$ between the two columns as extra populations. This matches all diagonal moments. [`Dicke.Paired.distance`](../../../FTQCLean/Quantum/Code/Overlap/PairedCode.lean) proves the exact distance. The vacuum probability is the reciprocal of $\sum_i t_i+\sum_j\max(q_j,0)$.
* [On the quadratic grid](../../../FTQCLean/ForMathlib/Algebra/QuadraticNodes.lean), $|\lambda_i|\le2$ and the reciprocal distance row sums are at most $4/L$. Also $\sum_{i>0}u_i\le4/L$. To bound the cost of the correction, use the single interpolant with values $\operatorname{sgn}(q_j)$ on the third levels. [Barycentric differentiation](../../../FTQCLean/ForMathlib/Algebra/NodalDerivative.lean) controls the change in $\lambda_i p$ over each pair. [`Lagrange.positive_correction_le`](../../../FTQCLean/ForMathlib/Algebra/MomentCorrection.lean) then gives $\sum_j\max(q_j,0)\le(32/L)(1+4/L)$. Thus the column mass is at most $1+42/L$.

## A separate bound from stabilizer cuts

A fixed partition of the data can sometimes give a sharper test than the pulse count. Let $e(A)$ be half the symplectic rank of the stabilizer restricted to $A$. The canonical paired structure for pure stabilizer states is classical [Fattal et al., Theorem 1](https://arxiv.org/pdf/quant-ph/0406168). Here [`StabCode.two_pow_cutEbits_dvd_finrank_eigenspace`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/CutSpectrum.lean) gives divisibility of every reduced eigenvalue multiplicity by $2^{e(A)}$ for *any* pure codeword, including nonstabilizer logical states. [`StabCode.mul_normSq_projector_le_cutRank`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/CutOverlap.lean) bounds the whole code projection of a normalized state of Schmidt rank $R_A$ by $2^{-e(A)}R_A$.

For a partition into correctable blocks $A_i$, $\sum_i e(A_i)\ge k$. Compare the entropy sum in [Baspin, Fawzi and Shayeghi, Lemma 22 and Theorem 23](https://arxiv.org/pdf/2302.04317). If each generator touches at most $u+1$ blocks, [`StabCode.exists_coarsening_cutEbits`](../../../FTQCLean/Stabilizer/ErrorStructure/Erasure/CutPacking.lean) merges these blocks into $t$ classes while retaining at least a $1-2u/t$ fraction of the total. The argument selects at most $2e(A_i)$ original generators per block and counts collisions under a random coloring.

For a normalized state with product of the individual block Schmidt ranks at most $2^B$, taking $t=4u$ ($u\ge1$) gives

$$
  5 B+20u(r+4b)\le 2k\quad\Longrightarrow\quad P_b\le2^{-r}.
$$

See [`StabCode.IsGeneratedBy.mul_syndromeBallMass_le_of_blockRankProd`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/BlockConverse.lean). The list estimate uses only $2e(A)$ original checks at a selected cut. The hypotheses are on block ranks and check incidence. No particular routing or geometric model is assumed.

## Reproduction

From the repository root, use the pinned Lean toolchain and the project's cached dependencies.

```sh
tools/lake.sh build FTQCLean.Machine.RydbergEnergy \
  FTQCLean.Stabilizer.Hilbert.Preparation.BlockConverse \
  FTQCLean.Quantum.Code.Preparation.DistanceConverse \
  FTQCLean.Quantum.Code.Overlap.ChebyshevCode \
  FTQCLean.Quantum.Code.Overlap.PairedGrid \
  FTQCLean.Quantum.Code.Overlap.VacuumConverse \
  FTQCLean.Quantum.Code.Locality.LocalSharpness \
  FTQCLean.Quantum.Code.Overlap.OverlapDimension
python3 tools/check_modules.py
```

All the listed statements are finite-dimensional results. The graph and spread hypotheses are explicit, as are detectability, sector multiplicity and any input support restrictions. No unproved concentration, expansion, numerical or decoding estimate is assumed.
