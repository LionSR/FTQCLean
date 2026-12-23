/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Orbit

/-!
# Clipping is unnecessary with two guard bits and balanced digits
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

theorem small_round {j k : ℕ} (h : j ≤ 2 ^ (k + 2) + 3) :
    j * 2 ^ k / 2 ^ (k + 2) ≤ 2 ^ k := by
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ h)
  rw [pow_add]
  have h₁ : 0 < 2 ^ k := by positivity
  nlinarith

def roundUnit (k : ℕ) (v : Digit) := rescaleDigit k (k + 2) (reduceDigit v)

theorem roundUnit_size (hz : ‖z‖ ≤ 1) {v : Digit} (h : Accurate (k + 2) v z 3) :
    Within (roundUnit k v) (2 ^ k) := by
  have hb : ‖Digit.value v‖ ≤ ((2 ^ (k + 2) + 3 : ℕ) : ℝ) := by
    apply (norm_le_norm_sub_add _ ((2 : ℂ) ^ (k + 2) * z)).trans
    rw [norm_mul, norm_pow, Complex.norm_ofNat, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_ofNat, add_comm ((2 : ℝ) ^ (k + 2)) 3]
    exact add_le_add (accurate_iff.mp h) (mul_le_of_le_one_right (by positivity) hz)
  obtain ⟨ha, hb, hc, hd⟩ := reduced_within v hb
  exact ⟨small_round ha, small_round hb, small_round hc, small_round hd⟩

theorem roundUnit_error {v : Digit} (h : Accurate (k + 2) v z 3) :
    Accurate k (roundUnit k v) z 3 := by
  apply rescale_to
  rw [value_reduced]
  apply le_trans h
  rw [radius_step, radius_step]
  linarith [radius_pos k]

theorem PolyNumber.unit (h : PolyNumber z) (hz : ‖z‖ ≤ 1) :
    ∃ v : ℕ → Digit, Fast unary digitCode v ∧
      ∀ k, ‖Digit.value (v k) - (2 : ℂ) ^ k * z‖ ≤ 3 ∧ Within (v k) (2 ^ k) := by
  obtain ⟨v, hv, he⟩ := h
  have hk : Fast unary unary (fun k => k + 2) :=
    Fast₂.add.comp (Fast.identity unary) (Fast.const _)
  exact ⟨fun k => roundUnit k (v (k + 2)),
    rescale_fast (Fast.identity _) hk (reduce_fast.comp (hv.comp hk)), fun k =>
      ⟨accurate_iff.mp (roundUnit_error (he _)), roundUnit_size hz (he _)⟩⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
