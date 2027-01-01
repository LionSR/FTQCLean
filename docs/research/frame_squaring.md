# Random Pauli frames square the non-Markovian noise rate (paper)

## Source context

H. K. Ng and J. Preskill, *Fault-tolerant quantum computation versus Gaussian noise*,
PRA 79, 032318 (2009), arXiv:0810.4953, §II.3 (Assessment), v1. Verbatim:

> "in the non-Markovian noise model ε is really an error amplitude."

> "That is, if the phases of fault paths can be regarded as random, then we expect the probabilities
> of the fault paths, rather than their amplitudes, to accumulate linearly."

> "An important open problem for the theory of quantum fault tolerance is to put this
> phase-randomization hypothesis on a rigorous footing, and thereby to establish a much higher
> estimate of the accuracy threshold for local noise."

The result below settles this **in the twirled setting**: random Pauli frames are applied around
every noise period. It does not address phase randomization without frames.

## Model

* System qubits `ι` and a bath `B` (finite-dimensional, arbitrary Hamiltonian, arbitrary initial
  state `ρ_B`).
* The computation runs in rounds `t = 1..T`. Round `t` has three parts:
  1. an ideal Clifford layer `C_t` on the system;
  2. a fresh uniformly random Pauli `F_t` on all system qubits (the frame);
  3. the noise period `N_t`, a unitary on system ⊗ bath, then `F_t` again, undoing the frame.
* `N_t` contains the bath dynamics and the system–bath couplings of that period.
* **Frame independence (the hypothesis).** The frame Paulis `F_t` are applied ideally, or more
  generally `N_t` does not depend on `F_t`, and the frames are independent and uniform across rounds.
  * This is necessary. If the errors of the twirl gates depend on the frame, the bath learns the frame
    parity and the twirl fails.
  * This is J. Winick, J. Wallman, D. Dahlen et al., arXiv:2212.07500, §III.C. Their Theorem 3 is the
    structure statement used in step 1 below.

## Single period

* Expand the noise period in the Pauli basis: `U = ∑_E P_E ⊗ K_E`, with
  `K_E = d⁻¹ tr_sys((P_E† ⊗ 1) U)` and `d = 2^{#ι}`.
* Averaging over the frame kills the cross terms `E ≠ E'`. The result is the Pauli channel
  `ρ ↦ ∑_E p(E) P_E ρ P_E†`, with `p(E) = tr(ρ_B K_E† K_E)`.
* Its error set is `supp E`, the qubits on which `P_E` is not the identity.

**Theorem.** Suppose the fault-path operators `W_Ω` of `U` are locally bounded with rate `ε`:
`‖∑_{Ω⊇S} W_Ω‖ ≤ ε^{#S}` (operator norm). This is the local non-Markovian condition of Terhal–Burkard
and AGP, and the output of `PowerLawThreshold` / `KBodyThreshold` for Hamiltonian noise. Then

  `P(supp E ⊇ S) = ∑_{supp E ⊇ S} p(E) ≤ ((3/2) ε)^{2 #S}`.

*Proof.*
1. `∑_{E⊇S} K_E† K_E = d⁻¹ tr_sys(V† V)` with `V = Π_S U`, where `Π_S` keeps the Pauli components
   that are non-identity on every qubit of `S`. So `P ≤ ‖V‖²`.
2. `Π_S = ∏_{a∈S} D_a` with `D_a(X) = ¾ X − ¼ ∑_{P ∈ {X_a, Y_a, Z_a}} P X P`. This is a combination
   of unitary conjugations, so `‖D_a‖ ≤ 3/2`.
3. A fault path `W_Ω` acts on the system only at qubits in `Ω`, so it commutes with the Paulis at
   `a ∉ Ω`. Then `D_a(W_Ω) = 0`, and `D_b` for `b ≠ a` preserves this commutation, because Paulis on
   different qubits commute. Hence `Π_S W_Ω = 0` unless `Ω ⊇ S`, and
   `Π_S U = Π_S ∑_{Ω⊇S} W_Ω`, whose norm is `≤ (3/2)^{#S} ε^{#S}`. ∎

## Many periods: what "error set" means and what the theorem gives

* **Channel.** Averaging over all frames (independent across rounds) kills the cross terms round by
  round. The map is `ρ ↦ ∑_{E_1…E_T} p(E) 𝒰_E(ρ)`, where:
  * `𝒰_E` is the ideal circuit with the Pauli `P_{E_t}` inserted after period `t`. Pauli faults are
    propagated through the ideal Clifford layers as usual; this is the fault model of
    threshold proofs.
  * `p(E) = tr(ρ_B K_E† K_E)`, `K_E = K_{T,E_T} ⋯ K_{1,E_1}`. The bath correlates the rounds, so
    `p` is a genuine but correlated distribution over Pauli fault histories.
* **Error set.** The space-time set `{(a, t) : P_{E_t}` is non-identity on qubit `a}`.
* **Bound.** Let `V = N_T^{(T)} ⋯ N_1^{(1)}` act on `T` copies of the system and the bath, period
  `t` on copy `t`, with the Clifford layers removed. Then
  `∑_{E ⊇ S} K_E† K_E = d^{-T} tr_{sys^T}((Π_S V)†(Π_S V))`, and the single-period argument gives

  `P(error set ⊇ S) ≤ ((3/2) ε_V)^{2 #S}`

  for every space-time set `S`. Here `ε_V` is the locally bounded rate of `V`'s fault paths.
  * `V` is the same ordered product of bath evolutions and interaction factors as the physical
    circuit, without the system Cliffords.
  * So the hypotheses of `PowerLawThreshold.akp_isLocallyBounded` or `KBodyThreshold` hold for `V`
    verbatim, with the same constants.
* **For threshold arguments.** The twirled noise is local stochastic noise with rate
  `p = (9/4) ε²` on space-time locations, correlated arbitrarily. Every threshold theorem for local
  stochastic Pauli faults (AGP, Gottesman Thm. 15.x, the library's towers) therefore applies with
  `p = (9/4) ε²` in place of the amplitude `ε`.
  * Terhal–Burkard and AGP's condition `ε ≲ ε₀` becomes `ε ≲ (2/3) √p₀`.
  * For AKP pair noise the rate `√akpRate` becomes `(9/4) akpRate`.
* **Limits.**
  * Ideal instantaneous Clifford layers and frame gates; noise only in the periods.
  * Measurements and preparations are not twirled here.
  * Leakage is excluded, since the system is qubits.

## Comparison with `KBodyPhases`

That file proves `P(E⊇S) ≤ (e ε)^{2#S}` for `Z`-type `H` with random `X` frames, under
`∑_{T∋a} |J_T| ε^{-#(T∩S)} ≤ 1`, which charges only `T ∩ S`. It has no bath and no general
coupling. The new bound has the better constant `3/2` but needs the amplitude rate `ε` of all fault
paths, which charges `#supp`. Neither contains the other, so no `KBodyPhases` corollary is derived.

The same holds for `PairPhases.sum_errorProb_superset_le`, the case `k = 2` with `Z_a Z_b`
couplings: `P(E⊇S) ≤ (e R)^{#S}`, where `R ≤ 1` bounds the row sums of `|J|` *inside `S`*. For
pair noise the fault-path rate needs `ε² ≳ |J|` per pair, so the new bound reads about
`((9/4) R')^{#S}`, where `R'` is a row sum over *all* couplings at a site, not only those inside
`S`. The constant `9/4 < e` is better, but the charged couplings are more. Neither bound contains the
other, so no `PairPhases` corollary is derived.

## Lean

* `FTQCLean/FT/Hamiltonian/Twirling/FrameSquaring.lean`: the abstract C*-algebra part. `norm_D_le` (`‖D_a‖ ≤ 3/2`) and
  `norm_piS_sum_le` (`‖Π_S U‖ ≤ ((3/2) ε)^{#S}`).
* `FTQCLean/FT/Hamiltonian/Twirling/FrameSquaringMatrix.lean`: qubits `ι` and a finite bath `B`, as matrices with the
  operator norm.
  * `pauli_mul_lift_sum_coef`: the Pauli expansion `U = ∑_E P_E ⊗ K_E`.
  * `sum_coef_sq_eq_one`: for unitary `U`, `∑_E ‖K_E ψ‖² = 1`.
  * `twirled_errorProb_le`: `∑_{supp E ⊇ S} ‖K_E ψ‖² ≤ ((3/2) ε)^{2#S}`, for a pure bath state `ψ`.
    A mixed bath state follows by convexity, but this is not in Lean.
* `FTQCLean/FT/Hamiltonian/Twirling/FrameSquaringTwirl.lean`: the twirl identity.
  * `twirl_eq`: the frame average is `X ↦ ∑_E (P_E ⊗ K_E) X (P_E ⊗ K_E)*`.
  * `ptr_twirl_eq`: on `ρ ⊗ σ`, after the partial trace over the bath, this is the Pauli channel
    with `p(E) = tr(K_E σ K_E*)`.
  * `trace_mul_vecMulVec`: `p(E) = ‖K_E ψ‖²` for a pure bath state.
* `FTQCLean/FT/Hamiltonian/Twirling/FrameSquaringCircuit.lean`: STower Clifford circuits, noise `N x` after each
  location on its qubits and a shared bath, in fresh random frames. `physLaw_eq_out`: the
  physical outcome law is the mixture over Pauli histories, an `AdvNoise` on `snoisy`.
* `FTQCLean/FT/Hamiltonian/Twirling/FrameSquaringThreshold.lean`: the many-period version and the threshold.
  * `spaceTime`, `coef_spaceTime`: the space-time operator `V` on copies; its coefficient at a
    history is `K_E`.
  * `sum_weight_superset_le`: rate `(9/2) ε²` per location (two qubits per location).
  * `frame_tower_threshold`: `ε < √(2 p_th / 9) ≈ 8.2 · 10⁻⁴` is below threshold, against about
    `9.5 · 10⁻⁸` for the coherent tower without frames.
* `FTQCLean/FT/Hamiltonian/Twirling/FrameSquaringMagic.lean`: Clifford + magic states injected inside the tower
  (`MInj`). `frame_inj_statDist_le` is `MInj.inj_statDist_le` with `p = (9/2) ε²`. The raw magic
  states are ideal, and their encoders carry the same framed noise.
* Not in Lean: noise on qubits outside locations, distillation inside the tower, software frame
  tracking.
