/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.DecoderLaw
import FTQCLean.FT.Noise.TailBounds.EventProb

/-!
# The output law of a postselected decoder

A decoded circuit with a rule `rej` that rejects some syndromes. A rejected run outputs `none`. If
the detectors are deterministic without noise, then for every input state and every law `w` of the
fault path:

* the probability of the output `none` is the probability that the syndrome is rejected
  (`ComposableFT.abortProb_mixedPostselectedLaw`);
* **given acceptance**, the law of the observables is within
  `P(accepted and fail) / P(accepted)` of its noiseless law in total variation
  (`ComposableFT.tvDist_acceptedLaw_le`).

The observables may be random without noise. So the theorem applies to a circuit that prepares or
stores a magic state and then measures a logical operator.

## Main definitions

* `ComposableFT.postselectedLaw`, `ComposableFT.mixedPostselectedLaw`: the output laws.
* `ComposableFT.acceptedLaw`: the law of the output given that it is not `none`.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit

namespace ComposableFT

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O]

open Classical in
/-- The output of a postselected decoder: `none` if the syndrome is rejected, and otherwise the
output of the decoder. -/
noncomputable def postselectDetObs {ι : Type*} [Fintype ι] (P : DistProblem D O ι)
    (dec : Decoder P) (rej : (D → F2) → Prop) (d₀ : D → F2) (x : (D → F2) × (O → F2)) :
    Option (O → F2) :=
  if rej (x.1 + d₀) then none else decodeDetObs P dec d₀ x

/-- The output law of the postselected decoder for the noisy circuit with the fault `f`, by the Born
rule. -/
noncomputable def postselectedLaw (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    (dec : Decoder (dem c δ Λ)) (rej : (D → F2) → Prop) (d₀ : D → F2)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (f : Λ.Mech → F2) : OptionOutLaw (O → F2) :=
  (FlatCircuit.toNoisyQICCircuit c Λ f).outcomeProb StabGate.ev
    (postselectDetObs (dem c δ Λ) dec rej d₀ ∘ FlatCircuit.noisyDetObsReadout c δ Λ f) ρ

/-- The output law of the postselected decoder, averaged over the law `w` of the fault path. -/
noncomputable def mixedPostselectedLaw (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) (dec : Decoder (dem c δ Λ)) (rej : (D → F2) → Prop) (d₀ : D → F2)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (w : Finset Λ.Mech → ℝ) : OptionOutLaw (O → F2) :=
  mixedLaw w fun E => postselectedLaw c δ Λ dec rej d₀ ρ (F2.indicator E)

/-- **The law of an accepted output**: the output law, given that the run is not aborted. -/
noncomputable def acceptedLaw {Out : Type*} (law : OptionOutLaw Out) (o : Out) : ℝ :=
  law (some o) / (1 - abortProb law)

section

variable (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
  (dec : Decoder (dem c δ Λ)) (rej : (D → F2) → Prop) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
  (d₀ : D → F2)

open Classical in
/-- **The postselected law for one fault**: the output is `none` with certainty if the syndrome of
the fault is rejected, and it has the law of the decoder otherwise. -/
theorem postselectedLaw_eq (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ)) (f : Λ.Mech → F2) :
    postselectedLaw c δ Λ dec rej d₀ ρ f =
      if rej ((dem c δ Λ).H *ᵥ f) then pointDistOn none else decodedOutLaw c δ Λ dec d₀ ρ f := by
  have hs : (d₀ + (dem c δ Λ).H *ᵥ f) + d₀ = (dem c δ Λ).H *ᵥ f := by
    rw [add_comm d₀, F2.vec_add_add_cancel]
  funext y
  have h : postselectedLaw c δ Λ dec rej d₀ ρ f y =
      ∑ o, cleanObsLaw c δ ρ (o + (dem c δ Λ).L *ᵥ f) *
        (if postselectDetObs (dem c δ Λ) dec rej d₀ (d₀ + (dem c δ Λ).H *ᵥ f, o) = y
          then 1 else 0) := by
    rw [postselectedLaw, outcomeProb_comp_eq_fiberWeight]
    unfold fiberWeight
    rw [Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_eq_single (d₀ + (dem c δ Λ).H *ᵥ f)]
    · refine Finset.sum_congr rfl fun o _ => ?_
      rw [FlatCircuit.noisyDetObs_outcomeProb_eq, F2.vec_add_add_cancel, cleanObsLaw_apply hz]
      split_ifs <;> simp
    · intro d _ hd
      refine Finset.sum_eq_zero fun o _ => ?_
      rw [FlatCircuit.noisyDetObs_outcomeProb_eq, hz _ _ fun h => hd ?_]
      · simp
      · rw [← h, F2.vec_add_add_cancel]
    · intro h
      exact absurd (mem_univ _) h
  rw [h]
  unfold postselectDetObs
  simp only [hs]
  by_cases hr : rej ((dem c δ Λ).H *ᵥ f)
  · simp only [hr, ite_true]
    have hshift : ∑ o, cleanObsLaw c δ ρ (o + (dem c δ Λ).L *ᵥ f) = 1 :=
      (Fintype.sum_equiv (Equiv.addRight ((dem c δ Λ).L *ᵥ f)) _ _ fun _ => rfl).trans
        hπ.sum_eq_one
    rw [← sum_mul, hshift, one_mul]
    simp [pointDistOn, eq_comm]
  · simp only [hr, ite_false]
    exact (decodedOutLaw_apply c δ Λ dec hz f y).symm

/-- Without rejections the postselected law is the law of the decoder. -/
theorem mixedPostselectedLaw_false (w : Finset Λ.Mech → ℝ) :
    mixedPostselectedLaw c δ Λ dec (fun _ => False) d₀ ρ w =
      mixedDecodedOutLaw c δ Λ dec d₀ ρ w := by
  have h : postselectDetObs (dem c δ Λ) dec (fun _ => False) d₀ =
      decodeDetObs (dem c δ Λ) dec d₀ := by
    funext x
    simp [postselectDetObs]
  unfold mixedPostselectedLaw mixedDecodedOutLaw postselectedLaw decodedOutLaw noisyDecodedReadout
  rw [h]

variable {dec}

/-- A consistent decoder never aborts. -/
theorem decodedOutLaw_none (hdec : dec.IsConsistent)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0) (f : Λ.Mech → F2) :
    decodedOutLaw c δ Λ dec d₀ ρ f none = 0 := by
  have hs : (d₀ + (dem c δ Λ).H *ᵥ f) + d₀ = (dem c δ Λ).H *ᵥ f := by
    rw [add_comm d₀, F2.vec_add_add_cancel]
  rw [decodedOutLaw_apply c δ Λ dec hz]
  refine sum_eq_zero fun o _ => ?_
  have : decodeDetObs (dem c δ Λ) dec d₀ (d₀ + (dem c δ Λ).H *ᵥ f, o) ≠ none := by
    simp only [decodeDetObs, hs]
    rw [ite_eq_left (hdec f)]
    exact Option.some_ne_none _
  rw [ite_eq_right this, mul_zero]

/-- **The probability of an abort is the probability that the syndrome is rejected.** -/
theorem abortProb_mixedPostselectedLaw (hdec : dec.IsConsistent)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ)) (w : Finset Λ.Mech → ℝ) :
    abortProb (mixedPostselectedLaw c δ Λ dec rej d₀ ρ w) =
      eventProb w fun E => rej ((dem c δ Λ).H *ᵥ F2.indicator E) := by
  classical
  rw [← sum_filter_eq_eventProb, sum_filter]
  refine sum_congr rfl fun E _ => ?_
  beta_reduce
  rw [postselectedLaw_eq c δ Λ dec rej ρ d₀ hz hπ]
  split_ifs
  · rw [pointDistOn_self, mul_one]
  · rw [decodedOutLaw_none c δ Λ ρ d₀ hdec hz, mul_zero]

/-- **The law of an accepted output.** Let the detectors be deterministic without noise. Given that
the syndrome is accepted, the law of the decoded observables is within
`P(accepted and fail) / P(accepted)` of their noiseless law in total variation. -/
theorem tvDist_acceptedLaw_le (hdec : dec.IsConsistent)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ)) {w : Finset Λ.Mech → ℝ} (hw0 : ∀ E, 0 ≤ w E)
    (hw1 : ∑ E, w E = 1)
    (hacc : eventProb w (fun E => rej ((dem c δ Λ).H *ᵥ F2.indicator E)) < 1) :
    tvDist (acceptedLaw (mixedPostselectedLaw c δ Λ dec rej d₀ ρ w)) (cleanObsLaw c δ ρ) ≤
      eventProb w (fun E => ¬ rej ((dem c δ Λ).H *ᵥ F2.indicator E) ∧
          (dem c δ Λ).L *ᵥ (F2.indicator E +
            dec.decode ((dem c δ Λ).H *ᵥ F2.indicator E)) ≠ 0) /
        (1 - eventProb w fun E => rej ((dem c δ Λ).H *ᵥ F2.indicator E)) := by
  classical
  have habort := abortProb_mixedPostselectedLaw c δ Λ rej ρ d₀ hdec hz hπ w
  set r := eventProb w fun E => rej ((dem c δ Λ).H *ᵥ F2.indicator E) with hr
  have hr1 : 0 < 1 - r := by linarith
  -- the law of the fault path, given acceptance
  let w' : Finset Λ.Mech → ℝ := fun E =>
    if rej ((dem c δ Λ).H *ᵥ F2.indicator E) then 0 else w E / (1 - r)
  have hsum : ∑ E, w' E = 1 := by
    have h1 : ∀ E, w' E = (w E -
        if rej ((dem c δ Λ).H *ᵥ F2.indicator E) then w E else 0) / (1 - r) := by
      intro E
      simp only [w']
      split_ifs <;> simp
    rw [sum_congr rfl fun E _ => h1 E, ← sum_div, sum_sub_distrib, hw1, ← sum_filter,
      sum_filter_eq_eventProb, ← hr, div_self hr1.ne']
  have hlaw : acceptedLaw (mixedPostselectedLaw c δ Λ dec rej d₀ ρ w) =
      fun o => ∑ E, w' E * decodedOutLaw c δ Λ dec d₀ ρ (F2.indicator E) (some o) := by
    funext o
    rw [acceptedLaw, habort, mixedPostselectedLaw, mixedLaw, sum_div]
    refine sum_congr rfl fun E _ => ?_
    rw [postselectedLaw_eq c δ Λ dec rej ρ d₀ hz hπ]
    simp only [w']
    split_ifs
    · rw [pointDistOn_of_ne (Option.some_ne_none o)]
      simp
    · ring
  have hdist : ∀ E : Finset Λ.Mech,
      IsProbDist fun o => decodedOutLaw c δ Λ dec d₀ ρ (F2.indicator E) (some o) := by
    intro E
    have h := isProbDist_decodedOutLaw_of_clean c δ Λ dec hz hπ (F2.indicator E)
    refine ⟨fun o => h.nonneg _, ?_⟩
    have h1 := h.sum_eq_one
    rwa [Fintype.sum_option, decodedOutLaw_none c δ Λ ρ d₀ hdec hz, zero_add] at h1
  rw [hlaw]
  refine (tvDist_mixture_le_pred (fun E => ?_) hsum hdist hπ
    (fun E => ¬ rej ((dem c δ Λ).H *ᵥ F2.indicator E) → (dem c δ Λ).L *ᵥ (F2.indicator E +
      dec.decode ((dem c δ Λ).H *ᵥ F2.indicator E)) ≠ 0) fun E hE => ?_).trans_eq ?_
  · simp only [w']
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hw0 E) hr1.le
  · push Not at hE
    funext o
    have hr : (dem c δ Λ).L *ᵥ dec.residual (F2.indicator E) = 0 := hE.2
    rw [decodedOutLaw_eq c δ Λ dec hz hπ,
      ite_eq_left ((dec.H_residual_eq_zero_iff _).2 (hdec _)), hr, liftIdeal_some, add_zero]
  · rw [← sum_filter_eq_eventProb, sum_div, sum_filter, sum_filter]
    refine sum_congr rfl fun E _ => ?_
    simp only [w']
    by_cases h1 : rej ((dem c δ Λ).H *ᵥ F2.indicator E) <;> simp [h1]

end

end ComposableFT
