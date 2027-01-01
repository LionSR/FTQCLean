/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian
import FTQCLean.FT.Gadget.AncillaFactory
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Postselection under coherent non-Markovian noise: one fixed-size gadget

A postselected gadget (an ancilla preparation with verification, a cultivation check) runs a
circuit and keeps the output only if the measured record is accepted. We bound the probability of
rejection and the error of the accepted output for coherent noise with an arbitrary bath.

## The model

The joint evolution of system and bath applied to the input is a sum `v = ∑ Φ, W Φ` over fault
paths, with locally bounded weights (`IsLocallyBounded W p`, Gottesman, eqs. (15.41)-(15.42):
`‖∑ Φ ⊇ S, W Φ‖ ≤ ∏ l ∈ S, p l`). Acceptance is the orthogonal projection onto a closed subspace
`K` of the joint space (the accepted records, tensored with anything). The ideal circuit is
accepted with certainty: `W ∅ ∈ K`. The bath is arbitrary; nothing is assumed of it beyond the
operator-norm bounds, which hold for every input state.

## Results

* `CoherentPostselection.norm_reject_le`: the rejected part of the output has norm at most
  `∏ l, (1 + p l) - 1`.
* `CoherentPostselection.acceptProb_ge`: so the acceptance probability is at least
  `‖v‖ ^ 2 - (∏ l, (1 + p l) - 1) ^ 2`; with rates `q` on `L` locations and a normalized input,
  `1 - p_acc ≤ ((1 + q) ^ L - 1) ^ 2 ≈ (L q) ^ 2`. For stochastic noise the corresponding bound
  is `p_acc ≥ (1 - ε) ^ L` (Aliferis, Gottesman and Preskill, quant-ph/0703264, eq. (68)); here
  amplitudes add, which gives `L ^ 2` with `q ^ 2` in place of `ε`. The order is attained by `L`
  coherent rotations by `q` towards the rejected subspace.
* `CoherentPostselection.infDist_accepted_le`: if every good fault path gives an accepted output
  in a closed subspace `S` (the ideal output tensored with anything), the normalized accepted
  output is within `‖B‖ / √p_acc` of `S`, where `B` is the sum over the bad fault paths.
* `CoherentPostselection.infDist_accepted_le_choose`: with uniform rates `q`, bad meaning at least
  `t + 1` faults, and a normalized input, the distance is at most
  `C(L, t + 1) (2 e q) ^ (t + 1) / √(1 - ((1 + q) ^ L - 1) ^ 2)`.
* `CoherentPostselection.markov_acceptProb_ge`: the instance of local non-Markovian noise in the
  form of Gottesman's Section 16.3 (`MarkovianNoise.markovWeight`): `L` location operations
  `U l + D l` on system and bath, contractions, applied in order, with `‖D l‖` the coupling to the
  bath at location `l`.

## Status and scope

This is the estimate sketched by Ng and Preskill (arXiv:0810.4953, Section VI.3, eqs. (71)-(73))
for postselection under local coherent noise, which they did not carry out ("we have not done the
calculation in detail"), made rigorous for an arbitrary bath. The argument is short: the ideal
path is never rejected, so the rejected amplitude is carried by the non-empty fault paths, whose
sum is bounded by inclusion-exclusion. For stochastic (completely positive) noise on each gate the
corresponding bounds, `p_acc ≥ ∏ k, (1 - ε k)` and an error conditioned on acceptance, are in
Fujii, arXiv:1610.03632, eqs. (26)-(31); there the lower bound on acceptance uses that the noise
is completely positive, which coherent noise with a bath is not.

Scope: **one fixed-size gadget**. The bound is useful only while `L q` is small. It applies to
each postselected ancilla of an architecture in which only ancilla preparation is postselected
(Aliferis, Gottesman and Preskill, quant-ph/0703264, at level `1`), but not to concatenated or
otherwise unbounded postselection, where the acceptance probability of a whole preparation tends
to `0`; for correlated noise the latter has no threshold at all
(`FTQCLean.FT.Postselection.CorrelatedPostselection`).

Distances are between vectors of the joint space, not between reduced states of the system.

Sources: H. K. Ng and J. Preskill, arXiv:0810.4953, Section VI.3; P. Aliferis, D. Gottesman and
J. Preskill, quant-ph/0703264, Sections 4, 7, 13 and 14; D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (2026 draft), Section 15.2 (eqs. (15.41)-(15.42), Claim 15.8) and
Section 16.3.
-/

open Finset

namespace CoherentPostselection

section Abstract

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

omit [DecidableEq Loc] in
private theorem filter_not_nonempty :
    (univ.filter fun Φ : Finset Loc => ¬ Φ.Nonempty) = {∅} := by
  ext Φ
  simp [not_nonempty_iff_eq_empty]

/-- **The rejected amplitude** (the estimate of Ng and Preskill, arXiv:0810.4953, Section VI.3,
for an arbitrary bath). If the ideal path is accepted, `W ∅ ∈ K`, the rejected part of the output
`∑ Φ, W Φ` has norm at most `∏ l, (1 + p l) - 1`. -/
theorem norm_reject_le (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] {W : Finset Loc → H}
    {p : Loc → ℝ} (hW : IsLocallyBounded W p) (h0 : W ∅ ∈ K) :
    ‖Kᗮ.starProjection (∑ Φ, W Φ)‖ ≤ ∏ l, (1 + p l) - 1 := by
  have hsplit := sum_filter_add_sum_filter_not univ (fun Φ : Finset Loc => Φ.Nonempty) W
  rw [filter_not_nonempty, sum_singleton] at hsplit
  have hK : Kᗮ.starProjection (W ∅) = 0 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.2 h0,
      sub_self]
  rw [← hsplit, map_add, hK, add_zero]
  exact (Kᗮ.norm_starProjection_apply_le _).trans (NonMarkovianThreshold.norm_sum_nonempty_le hW)

/-- **The acceptance probability.** If the ideal path is accepted, the probability
`‖P_K v‖ ^ 2` of acceptance is at least `‖v‖ ^ 2 - (∏ l, (1 + p l) - 1) ^ 2`. -/
theorem acceptProb_ge (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] {W : Finset Loc → H}
    {p : Loc → ℝ} (hW : IsLocallyBounded W p) (h0 : W ∅ ∈ K) :
    ‖∑ Φ, W Φ‖ ^ 2 - (∏ l, (1 + p l) - 1) ^ 2 ≤ ‖K.starProjection (∑ Φ, W Φ)‖ ^ 2 := by
  have h := K.norm_sq_eq_add_norm_sq_starProjection (∑ Φ, W Φ)
  have hr := pow_le_pow_left₀ (norm_nonneg _) (norm_reject_le K hW h0) 2
  linarith

omit [DecidableEq Loc] in
/-- **The accepted output is close to the good outputs.** If every good fault path gives an
accepted output in the closed subspace `S` (`P_K G ∈ S` for the sum `G` over the good fault
paths), the normalized accepted output `P_K v / ‖P_K v‖` is within `‖B‖ / ‖P_K v‖` of `S`, where
`B` is the sum over the bad fault paths. -/
theorem infDist_accepted_le (K S : Submodule 𝕜 H) [K.HasOrthogonalProjection]
    (W : Finset Loc → H) (Bad : Finset Loc → Prop) [DecidablePred Bad]
    (hG : K.starProjection (∑ Φ with ¬ Bad Φ, W Φ) ∈ S) :
    Metric.infDist (((‖K.starProjection (∑ Φ, W Φ)‖⁻¹ : ℝ) : 𝕜) •
        K.starProjection (∑ Φ, W Φ)) (S : Set H) ≤
      ‖∑ Φ with Bad Φ, W Φ‖ / ‖K.starProjection (∑ Φ, W Φ)‖ := by
  have hmem : (((‖K.starProjection (∑ Φ, W Φ)‖⁻¹ : ℝ) : 𝕜) •
      K.starProjection (∑ Φ with ¬ Bad Φ, W Φ)) ∈ (S : Set H) := S.smul_mem _ hG
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  have hsplit := sum_filter_add_sum_filter_not univ Bad W
  have hdiff : K.starProjection (∑ Φ, W Φ) - K.starProjection (∑ Φ with ¬ Bad Φ, W Φ) =
      K.starProjection (∑ Φ with Bad Φ, W Φ) := by
    rw [← map_sub, ← hsplit, add_sub_cancel_right]
  have hn : 0 ≤ ‖K.starProjection (∑ Φ, W Φ)‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  rw [dist_eq_norm, ← smul_sub, hdiff, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hn,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (K.norm_starProjection_apply_le _) hn

/-- The sum over the fault paths with at least `t + 1` faults, for rates `q` on at most `A`
locations: Gottesman's eq. (15.66) for one block. -/
theorem norm_sum_card_ge_le {W : Finset Loc → H} {q : ℝ} (hW : IsLocallyBounded W fun _ => q)
    (hq : 0 ≤ q) {A t : ℕ} (hA : Fintype.card Loc ≤ A)
    (hsmall : 2 * q * ((A : ℝ) - t - 1) ≤ t + 1) :
    ‖∑ Φ with t + 1 ≤ #Φ, W Φ‖ ≤ (A.choose (t + 1) : ℝ) * (Real.exp 1 * (2 * q)) ^ (t + 1) := by
  have h := NonMarkovianThreshold.norm_sum_malignant_le hW hq ({()} : Finset Unit)
    (fun _ => (univ : Finset Loc)) (by simp) (A := A) (t := t) (by simpa using hA) hsmall
    (fun Ξ => t + 1 ≤ #Ξ) (by simp)
  have hU : (({()} : Finset Unit).biUnion fun _ => (univ : Finset Loc)) = univ := by simp
  have hin : ∀ Ξ : Finset Loc, ∑ Ω with Ω ∩ univ = Ξ, W Ω = W Ξ := by
    intro Ξ
    have : (univ.filter fun Ω : Finset Loc => Ω ∩ univ = Ξ) = {Ξ} := by
      ext Ω
      simp
    rw [this, sum_singleton]
  simp only [hU, hin, powerset_univ, card_singleton, pow_one] at h
  exact h

/-- **One postselected gadget under coherent noise** (the estimate of Ng and Preskill,
arXiv:0810.4953, Section VI.3, made rigorous for an arbitrary bath; one fixed-size gadget). Let the
weights be locally bounded with rate `q` on `L` locations, the input normalized
(`‖∑ Φ, W Φ‖ = 1`), the ideal path accepted, and every fault path with at most `t` faults give an
accepted output in `S`. If `((1 + q) ^ L - 1) ^ 2 < 1`, the acceptance probability is at least
`1 - ((1 + q) ^ L - 1) ^ 2` and the normalized accepted output is within
`C(L, t + 1) (2 e q) ^ (t + 1) / √(1 - ((1 + q) ^ L - 1) ^ 2)` of `S`. -/
theorem infDist_accepted_le_choose (K S : Submodule 𝕜 H) [K.HasOrthogonalProjection]
    {W : Finset Loc → H} {q : ℝ} (hW : IsLocallyBounded W fun _ => q) (hq : 0 ≤ q)
    (hv : ‖∑ Φ, W Φ‖ = 1) (h0 : W ∅ ∈ K) {t : ℕ}
    (hsmall : 2 * q * ((Fintype.card Loc : ℝ) - t - 1) ≤ t + 1)
    (hc : ((1 + q) ^ Fintype.card Loc - 1) ^ 2 < 1)
    (hG : K.starProjection (∑ Φ with ¬ t + 1 ≤ #Φ, W Φ) ∈ S) :
    1 - ((1 + q) ^ Fintype.card Loc - 1) ^ 2 ≤ ‖K.starProjection (∑ Φ, W Φ)‖ ^ 2 ∧
    Metric.infDist (((‖K.starProjection (∑ Φ, W Φ)‖⁻¹ : ℝ) : 𝕜) •
        K.starProjection (∑ Φ, W Φ)) (S : Set H) ≤
      ((Fintype.card Loc).choose (t + 1) : ℝ) * (Real.exp 1 * (2 * q)) ^ (t + 1) /
        √(1 - ((1 + q) ^ Fintype.card Loc - 1) ^ 2) := by
  have hacc : 1 - ((1 + q) ^ Fintype.card Loc - 1) ^ 2 ≤ ‖K.starProjection (∑ Φ, W Φ)‖ ^ 2 := by
    have h := acceptProb_ge K hW h0
    rwa [hv, prod_const, card_univ, one_pow] at h
  refine ⟨hacc, (infDist_accepted_le K S W _ hG).trans ?_⟩
  have hpos : 0 < √(1 - ((1 + q) ^ Fintype.card Loc - 1) ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hle : √(1 - ((1 + q) ^ Fintype.card Loc - 1) ^ 2) ≤ ‖K.starProjection (∑ Φ, W Φ)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (K.starProjection (∑ Φ, W Φ)))]
    exact Real.sqrt_le_sqrt hacc
  calc ‖∑ Φ with t + 1 ≤ #Φ, W Φ‖ / ‖K.starProjection (∑ Φ, W Φ)‖
      ≤ ‖∑ Φ with t + 1 ≤ #Φ, W Φ‖ / √(1 - ((1 + q) ^ Fintype.card Loc - 1) ^ 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) hpos hle
    _ ≤ _ := div_le_div_of_nonneg_right (norm_sum_card_ge_le hW hq le_rfl hsmall) hpos.le

end Abstract

/-! ## Local non-Markovian noise in the form of Section 16.3 -/

section Markov

open MarkovianNoise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Nontrivial H] {n : ℕ}

/-- The fault-path weights of a circuit of `n` location operations `U l + D l` on system and
bath, applied in order to the input `ψ`. -/
noncomputable def markovOut (U D : Fin n → H →L[ℂ] H) (ψ : H) (Φ : Finset (Fin n)) : H :=
  markovWeight (MultilinearMap.mkPiAlgebraFin ℂ n (H →L[ℂ] H)) U D Φ ψ

/-- The weights of an input of norm at most `1` are locally bounded with rates `‖D l‖`. -/
theorem isLocallyBounded_markovOut (U D : Fin n → H →L[ℂ] H) (hN : ∀ l, ‖D l + U l‖ ≤ 1)
    {ψ : H} (hψ : ‖ψ‖ ≤ 1) : IsLocallyBounded (markovOut U D ψ) fun l => ‖D l‖ := by
  intro S
  have h := isLocallyBounded_markovWeight (MultilinearMap.mkPiAlgebraFin ℂ n (H →L[ℂ] H))
    norm_mkPiAlgebraFin_le U D hN S
  simp only [markovOut, ← sum_apply]
  exact (ContinuousLinearMap.le_opNorm_of_le _ hψ).trans (by simpa using h)

/-- **The acceptance probability of a gadget under local non-Markovian noise** (Section 16.3
model; the estimate of Ng and Preskill, arXiv:0810.4953, Section VI.3, for an arbitrary bath).
The location operations `U l + D l` act on system and bath (any Hilbert space) and are
contractions, `D l` is the deviation of location `l` from its ideal operation `U l`, the input
`ψ` is normalized, and the ideal circuit's output is accepted. Then the noisy output is accepted
with probability at least `1 - (∏ l, (1 + ‖D l‖) - 1) ^ 2`. -/
theorem markov_acceptProb_ge (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (U D : Fin n → H →L[ℂ] H) (hN : ∀ l, ‖D l + U l‖ ≤ 1) {ψ : H}
    (hψ : ‖ψ‖ = 1)
    (hideal : MultilinearMap.mkPiAlgebraFin ℂ n (H →L[ℂ] H) U ψ ∈ K)
    (hunit : ‖MultilinearMap.mkPiAlgebraFin ℂ n (H →L[ℂ] H) (D + U) ψ‖ = 1) :
    1 - (∏ l, (1 + ‖D l‖) - 1) ^ 2 ≤
      ‖K.starProjection (MultilinearMap.mkPiAlgebraFin ℂ n (H →L[ℂ] H) (D + U) ψ)‖ ^ 2 := by
  have hW := isLocallyBounded_markovOut U D hN hψ.le
  have h0 : markovOut U D ψ ∅ ∈ K := by simpa [markovOut, markovWeight] using hideal
  have hsum : ∑ Φ, markovOut U D ψ Φ = MultilinearMap.mkPiAlgebraFin ℂ n (H →L[ℂ] H) (D + U) ψ :=
    by simp only [markovOut, ← sum_apply, sum_markovWeight]
  have h := acceptProb_ge K hW h0
  rwa [hsum, hunit, one_pow] at h

end Markov

end CoherentPostselection
