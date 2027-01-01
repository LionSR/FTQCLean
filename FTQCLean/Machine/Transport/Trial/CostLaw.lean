/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.ProtocolCost

/-!
# Charging an observed protocol for every attempt

Normalize the test on each nonzero leaf and subtract a cost that
depends on the executed commands. This gives a signed trial, so a
failed experiment is still charged. The refinement is valid for
every linear combination of Born tests.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.Protocol

open InstrumentTree

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {r u : ℕ} {H : ℕ → ℕ} {f : Ω → δ ↪ A}
  {T : Result f I → ℝ} {X : Matrix (A → F2) I ℂ}

theorem trial_cost (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (hx : X ≠ 0) (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩))
    (a : ℝ) (g : List (Op A) → ℝ) :
    let f' := fun z : List (Op A) × Ω => f z.2
    let P := Branch (κ.reference params) f' (record p.refineFlags []) c X
    let V := conditional (logged (fun _ => T))
    Trial (κ.reference params) u H (fun y => a * V y - g y.out.1) c P
      (a * p.score κ f T X - p.expected κ X g) := by
  intro f' P V
  let S := fun σ y => a * T y - g σ * ‖y.amplitude‖ ^ 2
  have hS : ∀ σ ω i, BornTest (fun Y => S σ ⟨ω, i, Y⟩) :=
    fun σ ω i => ((ht ω i).scale a).sub (BornTest.frobenius.scale (g σ))
  have he (s : List (Op A)) :
      mass κ f S p s X = a * mass κ f (fun _ => T) p s X -
        mass κ f (fun σ y => g σ * ‖y.amplitude‖ ^ 2) p s X := by
    clear hx P
    induction p generalizing s X with
    | stop ω => simp only [mass, S, mul_sum, ← sum_sub_distrib]
    | act _ _ _ _ _ _ ih =>
      simp only [mass, ih, mul_sum, ← sum_sub_distrib]
  rw [p.expected_eq κ f, givenPass, p.total, score, ← mul_div_assoc, ← sub_div, ← he,
    p.mass_eq κ hS]
  refine (p.valid.recorded []).sample _ ?_ hx
  rintro ⟨z, b, Y⟩
  change a * T ⟨z.2, b, Y⟩ - g z.1 * ‖Y‖ ^ 2 =
    (a * (T ⟨z.2, b, Y⟩ / ‖Y‖ ^ 2) - g z.1) * ‖Y‖ ^ 2
  rw [sub_mul, mul_assoc]
  by_cases hz : Y = 0
  · have hzero {U : Matrix (δ → F2) I ℂ → ℝ} (h : BornTest U) : U 0 = 0 := by
      induction h with
      | probe P => simp
      | scale _ _ ih => simp [ih]
      | sum h ih => simp [ih]
    have hz' : T ⟨z.2, b, 0⟩ = 0 := hzero (ht z.2 b)
    simp [hz, hz']
  rw [div_mul_cancel₀ _ (by positivity)]

end AtomArray.Transport.PhaseNoise.Protocol
