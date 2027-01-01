/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.ProtocolLaw

/-!
# Latency conditioned on passing a quantum test

Different branches can have different lengths, probabilities and
degrees of success. Weighting by the actual test and normalizing
only at the end handles both heralded events and soft scores.
-/

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.Protocol

open InstrumentTree (Result)

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [Fintype I]
  {params : Params} {c : Conf A} {r u : ℕ} {H : ℕ → ℕ} {f : Ω → δ ↪ A}

/-- Mean score of an experiment with a possible reference. -/
noncomputable def score (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (f : Ω → δ ↪ A) (T : Result f I → ℝ) (X : Matrix (A → F2) I ℂ) : ℝ :=
  mass κ f (fun _ => T) p [] X / ‖X‖ ^ 2

/-- Conditional mean of an arbitrary statistic of the executed commands,
weighted by the terminal test. At zero success it is defined to be zero. -/
noncomputable def givenPass (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (f : Ω → δ ↪ A) (T : Result f I → ℝ) (X : Matrix (A → F2) I ℂ)
    (g : List (Op A) → ℝ) : ℝ :=
  mass κ f (fun σ t => g σ * T t) p [] X / mass κ f (fun _ => T) p [] X

omit [Fintype I] in
/-- Score-weighted conditional means are linear in the statistic.
This remains true at zero score under the convention above. -/
theorem givenPass_linear (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (f : Ω → δ ↪ A) (T : Result f I → ℝ) (X : Matrix (A → F2) I ℂ)
    (a b : ℝ) (g h : List (Op A) → ℝ) :
    p.givenPass κ f T X (fun σ => a * g σ + b * h σ) =
      a * p.givenPass κ f T X g + b * p.givenPass κ f T X h := by
  unfold givenPass
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine congrArg (· / _) ?_
  suffices ∀ s, mass κ f (fun σ t => (a * g σ + b * h σ) * T t) p s X =
      a * mass κ f (fun σ t => g σ * T t) p s X +
      b * mass κ f (fun σ t => h σ * T t) p s X from this []
  induction p generalizing X with
  | stop ω =>
    intro s
    simp only [mass, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  | act o K _ _ _ _ ih =>
    intro s
    simp only [mass, ih, mul_sum, sum_add_distrib]

omit [Fintype I] in
theorem givenPass_mul (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (f : Ω → δ ↪ A) (T : Result f I → ℝ) (X : Matrix (A → F2) I ℂ)
    (a : ℝ) (g : List (Op A) → ℝ) :
    p.givenPass κ f T X (fun σ => a * g σ) = a * p.givenPass κ f T X g := by
  simpa only [zero_mul, add_zero] using p.givenPass_linear κ f T X a 0 g g

omit [Fintype I] in
/-- Affine comparisons of tests pass through the adaptive protocol. -/
theorem affine (p : Protocol params Ω r u H c) (κ : JointLaw A)
    {P Q S : List (Op A) → Result f I → ℝ} {a b : ℝ}
    (hle : ∀ σ t, a * P σ t + b * Q σ t ≤ S σ t)
    (s : List (Op A)) (X : Matrix (A → F2) I ℂ) :
    a * mass κ f P p s X + b * mass κ f Q p s X ≤ mass κ f S p s X := by
  induction p generalizing s X with
  | stop ω =>
    simp only [mass, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun _ _ => hle _ _
  | act o K _ _ _ _ ih =>
    simp only [mass, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun _ _ => ih i _ _

theorem score_nonneg (p : Protocol params Ω r u H c) (κ : JointLaw A) {T : Result f I → ℝ}
    (hT : ∀ t, 0 ≤ T t) (X : Matrix (A → F2) I ℂ) : 0 ≤ p.score κ f T X := by
  apply div_nonneg _ (sq_nonneg _)
  simpa only [zero_mul, add_zero] using p.affine κ (P := fun _ => T) (Q := fun _ => T)
    (S := fun _ => T) (a := 0) (b := 0) (fun _ t => by simpa using hT t) [] X

/-- Conditional Jensen inequality with no finite-support assumption
on the result type. Only the actual experiment needs to be finite. -/
theorem tilt (p : Protocol params Ω r u H c) (κ : JointLaw A) {T : Result f I → ℝ}
    (hT : ∀ t, 0 ≤ T t) (X : Matrix (A → F2) I ℂ) (g : List (Op A) → ℝ) (μ : ℝ) :
    exp (μ * p.givenPass κ f T X g) * p.score κ f T X ≤
      mass κ f (fun σ t => exp (μ * g σ) * T t) p [] X / ‖X‖ ^ 2 := by
  let M := mass κ f (fun _ => T) p [] X
  let C := mass κ f (fun σ t => g σ * T t) p [] X
  let z := C / M
  have ha (a b : ℝ) (h : ∀ σ t, a * T t + b * (g σ * T t) ≤ exp (μ * g σ) * T t) :
      a * M + b * C ≤ mass κ f (fun σ t => exp (μ * g σ) * T t) p [] X :=
    p.affine κ (P := fun _ => T) (Q := fun σ t => g σ * T t) h [] X
  rw [score, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  change exp (μ * z) * M ≤ _
  by_cases hm : M = 0
  · have h := ha 0 0 (fun σ t => by
      simpa only [zero_mul, add_zero] using mul_nonneg (exp_pos (μ * g σ)).le (hT t))
    simpa only [hm, mul_zero, zero_mul, add_zero] using h
  have hz : z * M = C := div_mul_cancel₀ C hm
  refine le_trans (le_of_eq ?_) (ha (exp (μ * z) * (1 - μ * z)) (exp (μ * z) * μ) ?_)
  · rw [← hz]
    ring
  intro σ t
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_one_le_exp (μ * g σ - μ * z)) (exp_pos (μ * z)).le)
      (hT t)
  rw [← exp_add, add_sub_cancel] at he
  linarith only [he]

end AtomArray.Transport.PhaseNoise.Protocol
