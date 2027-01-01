/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.ProtocolMoment

/-!
# From a postselected mean to the cost of the full experiment

The unconditional cost depends only on the executed commands. Changing
the choice of output carriers or measuring the discarded atoms cannot
alter it. Any terminal test of probability at most one can only reduce
the total amount charged to a nonnegative resource.
-/

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.Protocol

open InstrumentTree

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [Fintype I]
  {params : Params} {c : Conf A} {r u : ℕ} {H : ℕ → ℕ} {f : Ω → δ ↪ A}
  {T : Result f I → ℝ} {g : List (Op A) → ℝ}

/-- Ordinary expected cost under the Born probabilities, including
every failed or aborted history. No choice of data output is required. -/
noncomputable def expected (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (X : Matrix (A → F2) I ℂ) (g : List (Op A) → ℝ) : ℝ :=
  mass κ (fun _ => Function.Embedding.refl A) (fun σ y => g σ * ‖y.amplitude‖ ^ 2) p [] X /
    ‖X‖ ^ 2

private theorem mass_full [DecidableEq δ] (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (f : Ω → δ ↪ A) (X : Matrix (A → F2) I ℂ) (g : List (Op A) → ℝ) (s : List (Op A)) :
    mass κ (fun _ => Function.Embedding.refl A) (fun σ y => g σ * ‖y.amplitude‖ ^ 2) p s X =
      mass κ f (fun σ y => g σ * ‖y.amplitude‖ ^ 2) p s X := by
  induction p generalizing X s with
  | stop ω =>
    simp only [mass, ← mul_sum]
    erw [(outsideReadout_tp (Function.Embedding.refl A)).sum_frobenius_sq_mul X,
      (outsideReadout_tp (f ω)).sum_frobenius_sq_mul X]
  | act o K _ _ _ _ ih =>
    simp only [mass]
    exact sum_congr rfl fun i _ => sum_congr rfl fun _ _ => ih i _ _

theorem expected_eq [DecidableEq δ] (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (f : Ω → δ ↪ A) (X : Matrix (A → F2) I ℂ) (g : List (Op A) → ℝ) :
    p.expected κ X g = p.givenPass κ f (fun y => ‖y.amplitude‖ ^ 2) X g := by
  rw [expected, givenPass, p.mass_full κ f, p.total]

theorem expected_mul (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (X : Matrix (A → F2) I ℂ) (a : ℝ) (g : List (Op A) → ℝ) :
    p.expected κ X (fun σ => a * g σ) = a * p.expected κ X g := by
  let f := fun _ : Ω => Function.Embedding.refl A
  rw [p.expected_eq κ f, p.expected_eq κ f, p.givenPass_mul]

/-- Compare test-conditioned cost to unconditional cost. There is
no lower bound on the passing probability, even implicitly. -/
theorem cost_le [DecidableEq δ] (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (X : Matrix (A → F2) I ℂ) (hT : ∀ y, 0 ≤ T y ∧ T y ≤ ‖y.amplitude‖ ^ 2)
    (hg : ∀ σ, 0 ≤ g σ) :
    0 ≤ p.givenPass κ f T X g ∧
      p.score κ f T X * p.givenPass κ f T X g ≤ p.expected κ X g := by
  have hn (S : List (Op A) → Result f I → ℝ) (hs : ∀ σ y, 0 ≤ S σ y) :
      0 ≤ mass κ f S p [] X := by
    simpa only [zero_mul, add_zero] using p.affine κ (P := S) (Q := S) (S := S)
      (a := 0) (b := 0) (fun σ t => by simpa using hs σ t) [] X
  have hC := hn (fun σ y => g σ * T y) (fun σ y => mul_nonneg (hg σ) (hT y).1)
  refine ⟨div_nonneg hC (hn (fun _ => T) (fun _ y => (hT y).1)), ?_⟩
  rw [expected, p.mass_full κ f, score, givenPass, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine le_trans (b := mass κ f (fun σ y => g σ * T y) p [] X) ?_ ?_
  · by_cases h : mass κ f (fun _ => T) p [] X = 0
    · rw [h, zero_mul]
      exact hC
    rw [mul_div_cancel₀ _ h]
  simpa only [one_mul, zero_mul, add_zero] using p.affine κ
    (P := fun σ y => g σ * T y) (Q := fun _ => T)
    (S := fun σ y => g σ * ‖y.amplitude‖ ^ 2) (a := 1) (b := 0)
    (fun σ y => by simpa using mul_le_mul_of_nonneg_left (hT y).2 (hg σ)) [] X

end AtomArray.Transport.PhaseNoise.Protocol
