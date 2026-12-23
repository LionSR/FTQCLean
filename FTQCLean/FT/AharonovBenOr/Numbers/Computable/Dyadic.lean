/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Names

/-!
# Error accounting for Gaussian dyadics at arbitrary scales
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

def dyad (k : ℕ) (v : Digit) := (radius k : ℂ) * Digit.value v

def Accurate (k : ℕ) (v : Digit) (z : ℂ) (C : ℝ) :=
  ‖dyad k v - z‖ ≤ C * radius k

variable {v w : Digit} {C D : ℝ}

theorem scale_dyad (k : ℕ) (v : Digit) : (2 : ℂ) ^ k * dyad k v = Digit.value v := by
  have he : (2 : ℂ) ^ k * (radius k : ℂ) = 1 := by exact_mod_cast radius_cancel k
  rw [dyad, ← mul_assoc, he, one_mul]

theorem accurate_iff :
    Accurate k v z C ↔ ‖Digit.value v - (2 : ℂ) ^ k * z‖ ≤ C := by
  rw [Accurate, ← scaled_bound, ← rescale, scale_dyad]

theorem Accurate.mono (h : Accurate k v z C) (hc : C ≤ D) : Accurate k v z D :=
  le_trans h (mul_le_mul_of_nonneg_right hc (radius_pos k).le)

def rescaleDigit (k l : ℕ) (v : Digit) := Digit.cut (2 ^ k) (2 ^ l) v

theorem rescale_error (k l : ℕ) (v : Digit) :
    Accurate k (rescaleDigit k l v) (dyad l v) 2 := by
  rw [accurate_iff, dyad, ← mul_assoc]
  have he : (((2 ^ k : ℕ) / (↑(2 ^ l : ℕ) : ℝ) : ℝ) : ℂ) =
      (2 : ℂ) ^ k * (radius l : ℂ) := by
    simp [radius, div_eq_mul_inv]
  rw [← he]
  exact FinitePrecision.digit_cut _ _ (by positivity)

theorem Accurate.rescale (h : Accurate l v z C) (hc : C * radius l ≤ radius k) :
    Accurate k (rescaleDigit k l v) z 3 := by
  have hh := rescale_error k l v
  unfold Accurate at *
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hh (h.trans hc)).trans_eq (by ring))

theorem rescale_fast {p q : α → ℕ} {v : α → Digit} (hp : Fast a unary p)
    (hq : Fast a unary q) (hv : Fast a digitCode v) :
    Fast a digitCode fun i => rescaleDigit (p i) (q i) (v i) :=
  digit_cut hp hq hv

theorem shift_error (C : ℝ) : ∃ p : ℕ, ∀ k : ℕ, C * radius (k + p) ≤ radius k := by
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 2 by norm_num)
  refine ⟨p, fun k => ?_⟩
  rw [radius_add, mul_left_comm]
  have hc : C * radius p ≤ 1 :=
    (mul_le_mul_of_nonneg_right hp.le (radius_pos p).le).trans_eq (radius_cancel p)
  exact mul_le_of_le_one_right (radius_pos k).le hc

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
