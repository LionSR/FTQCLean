/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Inverse

/-!
# Extracting any fixed branch of an integral root in polynomial time
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

theorem root_derivative {n : ℕ} (hn : 0 < n) (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => w + w * (n : ℂ)⁻¹ * (1 - w ^ n * (z ^ n)⁻¹)) 0 z := by
  have hw := hasDerivAt_id' z
  have hd := hw.add ((hw.mul_const (n : ℂ)⁻¹).mul
    (((hw.pow n).mul_const (z ^ n)⁻¹).const_sub 1))
  have hp : z ^ n ≠ 0 := pow_ne_zero n hz
  have he : z * (n : ℂ)⁻¹ * (n * z ^ (n - 1) * (z ^ n)⁻¹) = 1 := by
    calc
      _ = (n : ℂ)⁻¹ * n * (z * z ^ (n - 1)) * (z ^ n)⁻¹ := by ring
      _ = 1 := by
        rw [inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul, ← pow_succ',
          Nat.sub_add_cancel hn, mul_inv_cancel₀ hp]
  have hc : 1 + (1 * (n : ℂ)⁻¹ * (1 - z ^ n * (z ^ n)⁻¹) +
      z * (n : ℂ)⁻¹ * -(n * z ^ (n - 1) * 1 * (z ^ n)⁻¹)) = 0 := by
    rw [mul_inv_cancel₀ hp, sub_self, mul_zero, zero_add, mul_one, mul_neg, he, add_neg_cancel]
  simp only [Pi.pow_apply, hc] at hd
  exact hd

theorem PolyNumber.of_pow (hn : 0 < n) (h : PolyNumber (z ^ n)) : PolyNumber z := by
  by_cases hz : z = 0
  · rw [hz]
    exact zero
  refine fixed ?_ (root_derivative hn hz) ?_
  · rw [mul_inv_cancel₀ (pow_ne_zero _ hz), sub_self, mul_zero, add_zero]
  intro P w
  exact w.add ((w.mul ((natCast n).inv.const _ _)).mul
    ((one.const _ _).sub ((w.pow n).mul (h.inv.const _ _))))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
