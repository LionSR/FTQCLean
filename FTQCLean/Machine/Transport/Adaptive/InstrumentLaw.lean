/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.InstrumentTree

/-!
# Reduction of an adaptive quantum instrument to a causal law

Condition on the full Kraus index, including any unobserved environment
outcomes. At a nonzero amplitude matrix the conditional branch mass is
the ratio of squared Frobenius norms. Classical feedback receives the
entire index, so forgetting any part of it is permitted.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.InstrumentTree

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {κ : JointLaw A}
  {r u : ℕ} {H : ℕ → ℕ} {f : Ω → δ ↪ A}
  {p : InstrumentTree A Ω} {X : Matrix (A → F2) I ℂ} {T : Result f I → ℝ}

theorem integrate_zero (κ : JointLaw A) (params : Params) (p : InstrumentTree A Ω)
    (c : Conf A) (hz : ∀ y, y.amplitude = 0 → T y = 0) :
    integrate κ params f T p c 0 = 0 := by
  induction p generalizing c with
  | stop ω =>
    rw [integrate]
    exact sum_eq_zero fun a _ => hz _ (Matrix.mul_zero _)
  | act o M next ih =>
    rw [integrate]
    refine sum_eq_zero fun j _ => mul_eq_zero_of_right _ (sum_eq_zero fun i _ => ?_)
    rw [Matrix.mul_zero]
    exact ih j i _

variable [Fintype I] [DecidableEq δ]

/-- Divide an unnormalized event by the current mass. The definition
gives zero on impossible leaves. -/
noncomputable def conditional (T : Result f I → ℝ) (y : Result f I) : ℝ :=
  T y / ‖y.amplitude‖ ^ 2

/-- The test can be represented by any signed payoff that agrees
after weighting by the Born mass. Values at zero mass are arbitrary. -/
theorem Valid.sample (hv : Valid params r u H c p) (K : κ.Records params)
    {V : Result f I → ℝ} (he : ∀ y, T y = V y * ‖y.amplitude‖ ^ 2) (hx : X ≠ 0) :
    Trial K u H V c (Branch K f p c X) (integrate κ params f T p c X / ‖X‖ ^ 2) := by
  have hz (y) (hy : y.amplitude = 0) : T y = 0 := by simp [he, hy]
  induction hv generalizing X with
  | stop c ω =>
    let L := outsideReadout (f ω)
    rw [integrate]
    refine Trial.born (fun a : Outside (f ω) => ‖L.op a * X‖ ^ 2)
      (fun a => T ⟨ω, a, L.op a * X⟩) (by positivity)
      (fun _ => sq_nonneg _) ((outsideReadout_tp (f ω)).sum_frobenius_sq_mul X) ?_ ?_
    · intro i hi
      apply hz
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    intro i hi
    let y : Result f I := ⟨ω, i, L.op i * X⟩
    change Trial K u H V c (Branch K f (.stop ω) c X) (T y / ‖y.amplitude‖ ^ 2)
    rw [he, mul_div_cancel_right₀ _ hi.ne']
    exact Trial.stop y (Branch.stop c X ω i)
  | @act c o M next hv hm ht _ _ ih =>
    rw [integrate, sum_div]
    simp only [mul_div_assoc]
    refine Trial.act (o := o) (v := fun j =>
      (∑ i, integrate κ params f T (next j i) ((Machine params A).next c o)
        ((M j).op i * X)) / ‖X‖ ^ 2) hv hm ?_
    intro j
    refine Trial.born (fun i => ‖(M j).op i * X‖ ^ 2) _ (by positivity)
      (fun _ => sq_nonneg _) ((ht j).sum_frobenius_sq_mul X) ?_ ?_
    · intro i hi
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hi)]
      exact integrate_zero _ _ _ _ hz
    intro i hi
    have hne : (M j).op i * X ≠ 0 := by
      intro h
      simp [h] at hi
    exact (ih j i hne).weaken fun _ _ _ h => .act j i h

/-- **Exact conditional law of a resolved quantum experiment.**
The only condition on the test is that the zero vector contributes
zero. No independence of instrument outcomes is assumed. -/
theorem Valid.trial (hv : Valid params r u H c p) (K : κ.Records params)
    (hz : ∀ y, y.amplitude = 0 → T y = 0) (hx : X ≠ 0) :
    Trial K u H (conditional T) c (Branch K f p c X)
      (integrate κ params f T p c X / ‖X‖ ^ 2) := by
  refine hv.sample K (fun y => ?_) hx
  by_cases h : y.amplitude = 0
  · simp [hz y h, conditional]
  exact (div_mul_cancel₀ _ (by positivity : ‖y.amplitude‖ ^ 2 ≠ 0)).symm

end AtomArray.Transport.PhaseNoise.InstrumentTree
