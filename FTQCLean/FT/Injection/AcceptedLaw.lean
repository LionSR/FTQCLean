/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Injection.Postselected

/-!
# The output of corner injection with postselection

The output laws of the experiment of `Postselected.lean`, by the Born rule for the noisy circuit.

* `postselectedExpectation_eq`: **exactly**, the expectation of the decoded logical operator, given
  that the run is accepted, is `1 - 2 q` times the expectation of the Pauli operator on the corner
  qubit, where `q` is the probability of a logical flip given acceptance.
  `injectedExpectation_eq` is the case without postselection.
* `acceptedFailRate_le`: `q ≤ (6.8 p + 2.1 · 10⁹ p² + 6 (T + 2) d ρ ^ d) / (1 - 231 r (r + 1) p)`.
* `tvDist_postselectedInjectedLaw_le`: the law of the decoded logical operator, given acceptance, is
  within this bound of the noiseless law in total variation.

The rule and the decoder of the basis `b` use only the checks of the basis `b`.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT

/-! ### The postselected law of one observable -/

namespace ComposableFT

variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [DecidableEq D]
  (c : FlatCircuit Q) (δ : DetectorData c D (Fin 1)) (Λ : FaultModel c)
  {dec : Decoder (dem c δ Λ)} (rej : (D → F2) → Prop) (ρ : Matrix (Q → F2) (Q → F2) ℂ)

/-- **The expectation of a decoded observable with postselection**: with the noiseless law
`(1 ± e) / 2`, the difference of the probabilities of the two values is `e` times
`P(accepted) - 2 P(accepted and fail)`. -/
theorem mixedPostselectedLaw_sub_eq (hdec : dec.IsConsistent)
    (hz : ∀ d o, d ≠ 0 → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ 0)) {e : ℝ}
    (he : ∀ o, cleanObsLaw c δ ρ 0 o = (1 + (-1) ^ (o 0).val * e) / 2) (w : Finset Λ.Mech → ℝ)
    (hw1 : ∑ E, w E = 1) :
    mixedPostselectedLaw c δ Λ dec rej 0 ρ w (some 0) -
        mixedPostselectedLaw c δ Λ dec rej 0 ρ w (some 1) =
      ((1 - eventProb w fun E => rej ((dem c δ Λ).H *ᵥ F2.indicator E)) -
        2 * eventProb w fun E => ¬ rej ((dem c δ Λ).H *ᵥ F2.indicator E) ∧
          (dem c δ Λ).L *ᵥ (F2.indicator E +
            dec.decode ((dem c δ Λ).H *ᵥ F2.indicator E)) ≠ 0) * e := by
  classical
  have hterm : ∀ f : Λ.Mech → F2, postselectedLaw c δ Λ dec rej 0 ρ f (some 0) -
      postselectedLaw c δ Λ dec rej 0 ρ f (some 1) =
      ((1 - if rej ((dem c δ Λ).H *ᵥ f) then 1 else 0) -
        2 * if ¬ rej ((dem c δ Λ).H *ᵥ f) ∧
          (dem c δ Λ).L *ᵥ (f + dec.decode ((dem c δ Λ).H *ᵥ f)) ≠ 0 then 1 else 0) * e := by
    intro f
    rw [postselectedLaw_eq c δ Λ dec rej ρ 0 hz hπ]
    by_cases hr : rej ((dem c δ Λ).H *ᵥ f)
    · simp [hr, delta]
    set v := (dem c δ Λ).L *ᵥ (f + dec.decode ((dem c δ Λ).H *ᵥ f)) with hv
    have hlaw : ∀ y, decodedOutLaw c δ Λ dec 0 ρ f (some y) = cleanObsLaw c δ ρ 0 (y + v) := by
      intro y
      have h1 : ∀ o, decodeDetObs (dem c δ Λ) dec 0 (0 + (dem c δ Λ).H *ᵥ f, o) =
          some (o + (dem c δ Λ).L *ᵥ dec.decode ((dem c δ Λ).H *ᵥ f)) := by
        intro o
        simp only [decodeDetObs, zero_add, add_zero]
        rw [ite_eq_left (hdec f)]
      rw [decodedOutLaw_eq_of_detDet c δ Λ dec ρ 0 hz,
        sum_eq_single (y + (dem c δ Λ).L *ᵥ dec.decode ((dem c δ Λ).H *ᵥ f))]
      · rw [h1, add_add_cancel_F2, ite_eq_left rfl, mul_one, hv, mulVec_add, add_assoc,
          add_comm ((dem c δ Λ).L *ᵥ dec.decode _)]
      · intro o _ ho
        rw [h1, ite_eq_right, mul_zero]
        intro h2
        exact ho (by rw [← Option.some.inj h2, add_add_cancel_F2])
      · exact fun h => absurd (mem_univ _) h
    rw [ite_eq_right hr, hlaw, hlaw, he, he]
    have hv0 : v ≠ 0 ↔ v 0 = 1 := by
      rcases F2.eq_zero_or_eq_one (v 0) with h | h
      · refine ⟨fun h1 => absurd (funext fun i => ?_) h1, fun h1 => by simp [h] at h1⟩
        rw [Subsingleton.elim i 0, h, Pi.zero_apply]
      · exact ⟨fun _ => h, fun _ h1 => by simp [h1] at h⟩
    simp only [hr, not_false_eq_true, true_and, hv0, ite_false, Pi.add_apply, Pi.zero_apply,
      Pi.one_apply]
    rcases F2.eq_zero_or_eq_one (v 0) with h | h
    · rw [h, show ((0 + 0 : F2)).val = 0 from rfl, show ((1 + 0 : F2)).val = 1 from rfl,
        ite_eq_right zero_ne_one]
      ring
    · rw [h, show ((0 + 1 : F2)).val = 1 from rfl, show ((1 + 1 : F2)).val = 0 from rfl,
        ite_eq_left rfl]
      ring
  have hsplit : ∀ E, w E * (postselectedLaw c δ Λ dec rej 0 ρ (F2.indicator E) (some 0) -
      postselectedLaw c δ Λ dec rej 0 ρ (F2.indicator E) (some 1)) =
      (w E - (if rej ((dem c δ Λ).H *ᵥ F2.indicator E) then w E else 0) -
        2 * if ¬ rej ((dem c δ Λ).H *ᵥ F2.indicator E) ∧ (dem c δ Λ).L *ᵥ (F2.indicator E +
          dec.decode ((dem c δ Λ).H *ᵥ F2.indicator E)) ≠ 0 then w E else 0) * e := by
    intro E
    rw [hterm]
    split_ifs <;> ring
  unfold mixedPostselectedLaw mixedLaw
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  rw [sum_congr rfl fun E _ => hsplit E, ← sum_mul, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    hw1, ← sum_filter, ← sum_filter, sum_filter_eq_eventProb, sum_filter_eq_eventProb]

end ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- The output law of the injection experiment: `none` if a check near the corner fires, and the
decoded logical operator otherwise. -/
noncomputable def postselectedInjectedLaw (p : ℝ) (r : ℕ) (dec : Decoder (injProblem b m T))
    (ρ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ) : OptionOutLaw (Fin 1 → F2) :=
  mixedPostselectedLaw (circuit b m T).flat (injDetectors b m T) (circuit b m T).faultModel dec
    (fun s => ¬ IsQuiet r s) 0 ρ ((circuit b m T).depolWeight (strength p p))

/-- The expectation of the decoded logical operator, given that the run is accepted. -/
noncomputable def postselectedExpectation (p : ℝ) (r : ℕ) (dec : Decoder (injProblem b m T))
    (ρ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ) : ℝ :=
  acceptedLaw (postselectedInjectedLaw p r dec ρ) 0 -
    acceptedLaw (postselectedInjectedLaw p r dec ρ) 1

/-- The probability of a logical flip, given that the run is accepted. -/
noncomputable def acceptedFailRate (p : ℝ) (r : ℕ) (dec : Decoder (injProblem b m T)) : ℝ :=
  postselectedFail p r dec / (1 - rejectedInjection b m T p r)

/-- **The probability of a logical flip, given acceptance**, for `p ≤ 1/62720`, `d = m + 1 ≥ 4` and
`r ≥ 3`. -/
theorem acceptedFailRate_le {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 3 ≤ m) {r : ℕ}
    (hr : 3 ≤ r) (hrp : 231 * (r * (r + 1)) * p < 1) {dec : Decoder (injProblem b m T)}
    (hdec : IsInjectionDecoder p dec) :
    acceptedFailRate p r dec ≤ postselectedError m T p / (1 - 231 * (r * (r + 1)) * p) := by
  have h1 := rejectedInjection_le (b := b) (T := T) hp (by linarith) (by omega : 1 ≤ m) r
  refine div_le_div₀ ?_ (postselectedFail_le hp hp0 hm hr hdec) (by linarith) (by linarith)
  unfold postselectedError
  positivity

theorem acceptedFailRate_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hm : 1 ≤ m) {r : ℕ}
    (hrp : 231 * (r * (r + 1)) * p < 1) (dec : Decoder (injProblem b m T)) :
    0 ≤ acceptedFailRate p r dec := by
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  have h1 := rejectedInjection_le (b := b) (T := T) hp hp1 hm r
  exact div_nonneg (eventProb_nonneg hw.nonneg _) (by linarith)

/-- **The law of an accepted output** (circuit-level noise). For every input state of the injection
experiment the law of the decoded logical operator, given that no check near the corner fires in the
first two rounds, is within `(6.8 p + 2.1 · 10⁹ p² + 6 (T + 2) d ρ ^ d) / (1 - 231 r (r + 1) p)` of
the law of the Pauli operator on the corner qubit, in total variation. -/
theorem tvDist_postselectedInjectedLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 3 ≤ m)
    {r : ℕ} (hr : 3 ≤ r) (hrp : 231 * (r * (r + 1)) * p < 1) {dec : Decoder (injProblem b m T)}
    (hdec : IsInjectionDecoder p dec) {ψ : (Qubit m T → F2) → ℂ} (hψ : IsInjectionInput b m T ψ) :
    tvDist (acceptedLaw (postselectedInjectedLaw p r dec (vecMulVec ψ (star ψ))))
        (injectedIdealLaw b m T ψ) ≤
      postselectedError m T p / (1 - 231 * (r * (r + 1)) * p) := by
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  have h1 := rejectedInjection_le (b := b) (T := T) hp (by linarith) (by omega : 1 ≤ m) r
  have h2 := tvDist_acceptedLaw_le (circuit b m T).flat (injDetectors b m T)
    (circuit b m T).faultModel (fun s => ¬ IsQuiet r s) (vecMulVec ψ (star ψ)) 0 hdec.1
    hψ.cleanDetObsProb_eq_zero hψ.isProbDist hw.nonneg hw.sum_eq_one (h1.trans_lt hrp)
  simp only [not_not] at h2
  exact h2.trans (acceptedFailRate_le hp hp0 hm hr hrp hdec)

/-- **The expectation of an accepted output is exact**: it is `1 - 2 q` times the expectation of the
Pauli operator on the corner qubit, where `q` is the probability of a logical flip, given
acceptance. -/
theorem postselectedExpectation_eq {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hm : 1 ≤ m) {r : ℕ}
    (hrp : 231 * (r * (r + 1)) * p < 1) {dec : Decoder (injProblem b m T)}
    (hdec : IsInjectionDecoder p dec) {ψ : (Qubit m T → F2) → ℂ} (hψ : IsInjectionInput b m T ψ) :
    postselectedExpectation p r dec (vecMulVec ψ (star ψ)) =
      (1 - 2 * acceptedFailRate p r dec) *
        (star ψ ⬝ᵥ (Pauli.toMatrix (cornerOp b m T) *ᵥ ψ)).re := by
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  have h1 := rejectedInjection_le (b := b) (T := T) hp hp1 hm r
  have habort : abortProb (postselectedInjectedLaw p r dec (vecMulVec ψ (star ψ))) =
      rejectedInjection b m T p r :=
    abortProb_mixedPostselectedLaw (circuit b m T).flat (injDetectors b m T)
      (circuit b m T).faultModel (fun s => ¬ IsQuiet r s) (vecMulVec ψ (star ψ)) 0 hdec.1
      hψ.cleanDetObsProb_eq_zero hψ.isProbDist _
  have h2 := mixedPostselectedLaw_sub_eq (circuit b m T).flat (injDetectors b m T)
    (circuit b m T).faultModel (fun s => ¬ IsQuiet r s) (vecMulVec ψ (star ψ)) hdec.1
    hψ.cleanDetObsProb_eq_zero hψ.isProbDist hψ.idealLaw_eq _ hw.sum_eq_one
  simp only [not_not] at h2
  have hne : 1 - rejectedInjection b m T p r ≠ 0 := by linarith
  unfold postselectedExpectation acceptedLaw
  rw [habort, ← sub_div]
  change (postselectedInjectedLaw p r dec (vecMulVec ψ (star ψ)) (some 0) -
    postselectedInjectedLaw p r dec (vecMulVec ψ (star ψ)) (some 1) = ((1 -
      rejectedInjection b m T p r) - 2 * postselectedFail p r dec) * _) at h2
  rw [h2, acceptedFailRate]
  field_simp

/-- **The expectation without postselection** is `1 - 2 q` times the expectation of the Pauli
operator on the corner qubit, where `q` is the failure probability of the decoder. -/
theorem injectedExpectation_eq {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {dec : Decoder (injProblem b m T)} (hdec : IsInjectionDecoder p dec)
    {ψ : (Qubit m T → F2) → ℂ} (hψ : IsInjectionInput b m T ψ) :
    injectedExpectation p dec (vecMulVec ψ (star ψ)) =
      (1 - 2 * injectionFail p dec) *
        (star ψ ⬝ᵥ (Pauli.toMatrix (cornerOp b m T) *ᵥ ψ)).re := by
  classical
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  have h2 := mixedPostselectedLaw_sub_eq (circuit b m T).flat (injDetectors b m T)
    (circuit b m T).faultModel (fun _ => False) (vecMulVec ψ (star ψ)) hdec.1
    hψ.cleanDetObsProb_eq_zero hψ.isProbDist hψ.idealLaw_eq _ hw.sum_eq_one
  have heq : mixedPostselectedLaw (circuit b m T).flat (injDetectors b m T)
      (circuit b m T).faultModel dec (fun _ => False) 0 (vecMulVec ψ (star ψ))
        ((circuit b m T).depolWeight (strength p p)) = injectedLaw p dec (vecMulVec ψ (star ψ)) :=
    mixedPostselectedLaw_false _ _ _ _ _ 0 _
  rw [heq] at h2
  have h0 : eventProb ((circuit b m T).depolWeight (strength p p)) (fun _ => False) = 0 :=
    eventProb_eq_zero fun _ => not_false
  have h3 : eventProb ((circuit b m T).depolWeight (strength p p)) (fun Φ => ¬ False ∧
      (injProblem b m T).L *ᵥ (F2.indicator Φ +
        dec.decode ((injProblem b m T).H *ᵥ F2.indicator Φ)) ≠ 0) = injectionFail p dec := by
    unfold injectionFail ComposableFT.failProb
    rw [sum_filter_eq_eventProb]
    congr 1
    funext Φ
    rw [not_false_eq_true, true_and]
  refine h2.trans ?_
  rw [← h3]
  change ((1 - eventProb ((circuit b m T).depolWeight (strength p p)) (fun _ => False)) - _) * _ = _
  rw [h0, sub_zero]
  rfl

end FowlerCircuit
