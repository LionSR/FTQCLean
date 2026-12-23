/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Contraction

/-!
# A finite bit machine for contracting iterations
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

def Evaluates (F : ℂ → ℂ) :=
  ∀ (P : Point → Prop), Calculates pointCode P valueAt →
    Calculates pointCode P (fun q => F (valueAt q))

theorem PolyNumber.contract {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ w : ℂ, ‖w - z‖ < r → ‖F w - z‖ ≤ 1 / 4 * ‖w - z‖)
    (hc : Evaluates F) : PolyNumber z := by
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (6 / r) (show (1 : ℝ) < 2 by norm_num)
  have hs : 6 * radius p < r := by
    rw [radius, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ hr).mp hp
  let v := digit ((2 : ℂ) ^ p * z)
  have hv : Accurate p v z 6 := accurate_iff.mpr ((digit_error _).trans (by norm_num))
  obtain ⟨step, hstep, he⟩ := (hc _ (evaluates_variable z hr)).eval
  have ha := iterate_accuracy hs hf he hv
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (6 + ‖z‖) (show (1 : ℝ) < 2 by norm_num)
  have hb (k : ℕ) : ‖dyad (p + k) (iterateDigit p v step k)‖ ≤ (2 : ℝ) ^ l := by
    have he' : ‖dyad (p + k) (iterateDigit p v step k) - z‖ ≤ 6 :=
      le_trans (ha k) (mul_le_of_le_one_right (by norm_num) (radius_le_one _))
    exact (norm_le_norm_sub_add _ z).trans ((add_le_add he' le_rfl).trans hl.le)
  have h := iterate_fast hstep hb
  obtain ⟨t, ht⟩ := shift_error 6
  have hk : Fast unary unary (fun k => k + t) :=
    Fast₂.add.comp (Fast.identity unary) (Fast.const _)
  refine ⟨fun k => rescaleDigit k (p + (k + t)) (reduceDigit (iterateDigit p v step (k + t))),
    rescale_fast (Fast.identity unary) (Fast₂.add.comp (Fast.const _) hk) (h.comp hk),
    fun k => ?_⟩
  apply rescale_to
  rw [value_reduced]
  exact le_trans (ha _) ((mul_le_mul_of_nonneg_left
    (radius_anti (Nat.le_add_left _ p)) (by norm_num)).trans (ht k))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
