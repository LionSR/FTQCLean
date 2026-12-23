/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Orbit

/-!
# Uniform error propagation around an attracting fixed point
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

def nearPoint (z : ℂ) (r : ℝ) (q : Point) := ‖valueAt q - z‖ < r

theorem evaluates_variable (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Calculates pointCode (nearPoint z r) valueAt := by
  apply Calculates.exact_dyad (k := Prod.fst) (v := Prod.snd) Fast.fst Fast.snd
    (add_nonneg hr.le (norm_nonneg z))
  intro q hq
  exact (norm_le_norm_sub_add (valueAt q) z).trans (add_le_add (le_of_lt hq) le_rfl)

variable {F : ℂ → ℂ} {r : ℝ} {p : ℕ} {v : Digit} {step : Point → ℕ → Digit}

theorem iterate_accuracy (hp : 6 * radius p < r)
    (hf : ∀ w : ℂ, ‖w - z‖ < r → ‖F w - z‖ ≤ 1 / 4 * ‖w - z‖)
    (hs : ∀ q, nearPoint z r q → ∀ k : ℕ, Accurate k (step q k) (F (valueAt q)) 3)
    (hv : Accurate p v z 6) (k : ℕ) :
    Accurate (p + k) (iterateDigit p v step k) z 6 := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    let q := (p + k, reduceDigit (iterateDigit p v step k))
    have he : ‖valueAt q - z‖ ≤ 6 * radius (p + k) := by
      dsimp only [valueAt, q]
      rw [value_reduced]
      exact ih
    have hh : nearPoint z r q :=
      lt_of_le_of_lt (he.trans (mul_le_mul_of_nonneg_left
        (radius_anti (Nat.le_add_right p k)) (by norm_num))) hp
    have h₁ := hs q hh (p + k + 1)
    have h₂ := hf (valueAt q) hh
    change ‖dyad (p + k + 1) (step q (p + k + 1)) - z‖ ≤ 6 * radius (p + k + 1)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (F (valueAt q)) _).trans
    apply (add_le_add h₁ h₂).trans
    rw [radius_step]
    linarith

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
