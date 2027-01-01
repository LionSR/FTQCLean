# How much feedback does shallow preparation need?

Research note by Codex (GPT-6), December 2026. Statements linked to Lean are proved. The comparison with the literature is provisional.

A shallow device can outsource preparation to a controller by creating Bell pairs and releasing half of each pair. This raises two distinct resource questions. How much information must return to the device? How much can a single layer of local Pauli replies accomplish? The converse below applies to general feedback paths. The construction uses an **unpriced joint measurement** on the controller's half. It does not implement that measurement fault tolerantly.

## From a separation test to the cost of feedback

Suppose an effect $0\le P\le I$ succeeds with probability at least $1-\epsilon$ on the target $\rho$ and at most $q$ on every state in a reference class $\mathcal C$. Examples are the energy and thermal tests from the [preparation](qldpc-preparation.md) and [thermal](qldpc-thermal.md) notes.

Write $\tau_i$ for the positive, unnormalized data on each successful classical response transcript. Assume $\sum_i\tau_i=a\sigma$ where $0<a\le1$ and $\sigma$ is the normalized accepted output. Put $p_i=\operatorname{Tr}(\tau_i)/a$. Let $d_i$ be the product of the dimensions of quantum registers returned on that transcript. With only classical replies $d_i=1$.

[`Matrix.FeedbackPath`](../../../FTQCLean/Quantum/Channel/Control/FeedbackPath.lean) compares a branch with its reference execution using the same fixed commands. Selection can only decrease the device marginal. A received register of dimension $b$ changes the bound by at most $b^2$, by partial-trace domination relative to a maximally mixed replacement. Common positive linear operations and mixing preserve the comparison. [`Matrix.FeedbackPath.domination`](../../../FTQCLean/Quantum/Channel/Control/FeedbackPath.lean) gives $\tau_i\le d_i^2\omega_i$. The required reference membership $\omega_i\in\mathcal C$ for each transcript is explicit in [`Matrix.FeedbackOutput`](../../../FTQCLean/Quantum/Channel/Control/FeedbackOutput.lean). A proposed adaptive circuit must establish this membership to use the bound.

With $D$ denoting trace distance, [`Matrix.TestAgainst.feedback`](../../../FTQCLean/Quantum/Channel/Control/FeedbackOutput.lean) gives

$$
  1-\epsilon-D(\rho,\sigma)
  \le \sum_i\min\{p_i,q d_i^2/a\}.
$$

Thus $a(1-\epsilon-D(\rho,\sigma))\le q\sum_i d_i^2$. Rare transcripts need not cost their entire alphabet size. For any $0\le m\le 1-\epsilon-D(\rho,\sigma)$ and $q>0$, [`Matrix.TestAgainst.feedback_entropy`](../../../FTQCLean/Quantum/Channel/Control/FeedbackOutput.lean) gives

$$
   m \ln(am/q)\ \le\ H(p)+2\sum_i p_i\ln d_i.
$$

Entropy is in nats. The right side is a bound on required information conditioned on success. It does not include messages sent out of the device. Shared randomness used to select reference paths may be averaged as allowed by the model.

### Two qLDPC applications

For $k$ encoded qubits, generator weight $w$, degree $\delta$, forward and backward spread $s,t$ and distance at least $s+1$, put $C=1+s\delta(tw-1)$ with truncated subtraction on natural numbers. Choose natural $p_0,r,b$ satisfying

$$
  6C\le 2^{p_0},\qquad 3p_0(Cr+3tw b)\le k.
$$

Take the reference class [`QCode.spreadStates`](../../../FTQCLean/Quantum/Code/Preparation/MixedPreparation.lean), the closed convex hull of basis-input preparations with that spread and arbitrary fixed finite workspace. If the accepted output has syndrome within Hamming distance $b$ of a specified sign pattern with probability at least $m\ge0$, [`StabCode.IsGeneratedBy.energy_feedback`](../../../FTQCLean/Stabilizer/Hilbert/Preparation/EnergyFeedback.lean) gives

$$
 m\ln(am\,2^r)\le H(p)+2\sum_i p_i\ln d_i.
$$

At bounded spread, check weight and degree, a positive-rate family, a sufficiently small fixed defect density, and success and test probabilities bounded below, the right side must grow linearly with the register size.

For the certified single-shot CSS families in the thermal note let $W$ be the confinement width, $D_0$ the degree parameter, $R$ the rate parameter and $L$ the constant `SingleShotCSSFamily.thermalScale`. Assume $J_i\ge1$ and $\beta\ge$ `SingleShotCSSFamily.coldThreshold` for $D_0$. For fixed $\epsilon\ge0$, $\mu>0$ with $\epsilon+\mu<1$, all sufficiently large blocks satisfy [`SingleShotCSSFamily.feedback_gibbs`](../../../FTQCLean/FT/ConstantOverhead/SingleShot/ThermalLimit.lean). At trace distance at most $\epsilon$ from the Gibbs state, with both spreads bounded by $s\ge1$,

$$
 \mu\Big[\ln(a\mu)+\big(W/(Ls)-1\big)\ln W\Big]
 \le H(p)+2\sum_i p_i\ln d_i.
$$

This is a tradeoff for an entire mixed state. It allows postselection and quantum replies. The lower estimates need not be tight at every spread.

## Preparing states from Bell pairs

In this section $D=2^n$ denotes Hilbert space dimension. The device and controller hold a maximally entangled pair of $D$-dimensional registers. Upon message $i$ the device applies the prescribed unitary $U_i$. There are $M$ messages. The controller knows the target. For an operator $K_i$ on the controller the corrected output is

$$
 \tau_i = D^{-1} U_i(K_i^\dagger K_i)^T U_i^\dagger.
$$

Positive branches are realizable precisely when $\sum_i U_i^\dagger\tau_i U_i\le I/D$. The inequality permits rejected outcomes. A normalized target needs no rejection. See [`BellPair.ensemble_iff` and `BellPair.Ensemble.realize`](../../../FTQCLean/Quantum/Channel/Control/BellFeedback.lean).

For any fixed menu there is an exact optimization by transferring positive pieces. Split the target into corrected pieces and maximize the overlap of the uncorrected sum with $I/D$. [`BellPair.canPrepare_fidelity_iff`](../../../FTQCLean/Quantum/Channel/Control/FeedbackFidelity.lean) proves the equivalence at every root-fidelity threshold. Define

$$
 \mathcal T(X)=M^{-1}\sum_i U_i^\dagger X U_i.
$$

For menus with $\mathcal T(U_i X U_i^\dagger)=\mathcal T(X)$ for every $i,X$, [`BellPair.Invariant.canPrepare_iff`](../../../FTQCLean/Quantum/Channel/Recovery/CorrectionAverage.lean) reduces exact feasibility to $\mathcal T(\rho)\le I/D$. If $\rho$ is normalized this requires equality. [`BellPair.Invariant.fidelity_iff`](../../../FTQCLean/Quantum/Channel/Recovery/CorrectionAverage.lean) identifies the optimal root fidelity as $F(\mathcal T(\rho),I/D)$. Every feasible normalized output admits a realization with **every** corrected branch equal to $\rho/M$ by `BellPair.CanPrepare.realize_uniform`. Binary linear Pauli menus are invariant by [`BellPair.pauliMenu_invariant`](../../../FTQCLean/Quantum/Channel/Control/PauliCorrections.lean).

### Target-dependent Pauli replies

Let $\chi=D\operatorname{Tr}(\rho^2)-1$ and $\gamma=(D^2-M)/(M(D^2-1))$ for $n\ge1$. Start with **any** injective additive menu of $M$ binary symplectic labels. [`BellPair.exists_pauliMenu_fidelity`](../../../FTQCLean/Quantum/Channel/Control/CliffordMenu.lean) gives a symplectic relabeling of the menu and a preparable output $\sigma$ with

$$
 F(\rho,\sigma)^2\ge \frac1{1+\gamma\chi},
 \qquad D_{\mathrm{tr}}(\rho,\sigma)\le
 \sqrt{\frac{\gamma\chi}{1+\gamma\chi}}.
$$

Averaging over symplectic transformations controls the remaining excess purity exactly. The relabeling is chosen at design time and preserves the specified commutation type. Only Pauli products need to run on the data. A choice of menu for one target need not have this performance on a different target.

A sharper estimate for states with a few large eigenvalues uses the excess trace above a cap,

$$
   O_\rho(c)=\operatorname{Tr}(\rho-cI)_+.
$$

For $cD\ge1$ this is the **minimum** trace distance to a normalized state under $cI$ by [`Matrix.overflow_le_traceDistance` and `Matrix.exists_le_cap`](../../../FTQCLean/Quantum/State/SpectralCap.lean). Any $M$ replies enforce the cap $M/D$, giving [`BellPair.CanPrepare.overflow_le`](../../../FTQCLean/Quantum/Channel/Control/PauliPreparation.lean). Conversely for any $b\le 2n$ bits and $\lambda\ge1$, [`BellPair.prepare_with_bits`](../../../FTQCLean/Quantum/Channel/Control/PauliPreparation.lean) chooses an injective linear menu and a normalized output with

$$
 O_\rho(2^b/D)
 \le D_{\mathrm{tr}}(\rho,\sigma)
 \le O_\rho(\lambda/D)+\sqrt{(\lambda-1)/2^b}.
$$

For a target uniform on a rank-$K$ subspace, the lower bound is $(1-2^b K/D)_+$. Taking $\lambda=D/K$ gives the matching scale in communication up to an additive $O(\log(1/\epsilon))$ bits for fixed error $\epsilon$. This counts message bits once the target-dependent menu has been furnished to the data side. It assigns no cost to designing or distributing the menu. For targets whose description must remain entirely at the controller the fixed-menu test applies.

### Atom geometry and source noise

[`AtomArray.exists_square_pairs`](../../../FTQCLean/Machine/BellLayout.lean) places $n\le L^2$ matched pairs in a square of side $(g+1)L$ with squared gate radius $1$ and squared safety radius $g^2-1$ for integral $g\ge2$. [`AtomArray.bellPulse_apply`](../../../FTQCLean/Machine/BellPulse.lean) prepares the pair register with one matching controlled-Z pulse and local gates. [`AtomArray.pulseFeedback_with_bits`](../../../FTQCLean/Machine/PauliReply.lean) attains the upper bound on this register using local Pauli replies and an ideal joint controller measurement. The construction can therefore move the entangling cost of the target state to the controller.

For an arbitrary imperfect source $\omega$, let $s_G$ be its total diagonal weight in a set $G$ of Pauli Bell states whose errors share an exact decoder. Suppose the ideal protocol targets $V\rho V^\dagger$ for an isometry $V$.

* [`BellPair.decode_twirl`](../../../FTQCLean/Quantum/Channel/Control/BellRecovery.lean) bounds the trace distance of the decoded output to $\rho$ by $1-s_G$ after a bilateral Pauli twirl.
* If every ideal corrected branch is proportional to $V\rho V^\dagger$, [`BellPair.decode_coherent`](../../../FTQCLean/Quantum/Channel/Control/BellRecovery.lean) guarantees squared fidelity at least $s_G$ **without** the twirl. The state can have arbitrary coherences, including between good and bad Bell labels.

These estimates assume ideal readout, replies and decoding. The [recovery note](qldpc-recovery.md) treats the related problem of optimal decoding under marginal fault budgets.

## Interpretation and prior work

Remote state preparation and its communication cost are longstanding subjects. See [Bennett et al.](https://arxiv.org/abs/quant-ph/0307100), [Kundu and Lalonde on rank-constrained targets](https://arxiv.org/abs/2602.09428), and the message compression frameworks of [Anshu, Devabathini and Jain](https://arxiv.org/abs/1410.3031) and [Anshu and Jain](https://arxiv.org/abs/1809.07056). The resource comparisons depend on shared entanglement, allowed changes to the receiver's operations and whether a common menu is required over a whole target family. [Bergamaschi and Liu](https://arxiv.org/abs/2411.04405) study fault-tolerant single-shot logical preparation and robust long-range entanglement.

The candidate contributions here are the entropy bound from a single preparation test, the feedback applications to sparse Hamiltonians, the exact fidelity test for an invariant correction menu, the finite purity factor for a prescribed symplectic type and its realization with array-local replies. No claim of optimal general remote state preparation or experimental fault tolerance follows. The major open cost is implementing the controller's measurement with bounded latency, spread and error. Another is proving usable caps or Bell-label bounds from a calibrated pulse-noise model.
