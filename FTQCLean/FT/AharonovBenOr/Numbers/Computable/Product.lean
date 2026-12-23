/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Sum

/-!
# Gaussian multiplication at twice the working scale
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

theorem dyad_mul (k : ℕ) (u v : Digit) :
    dyad (k + k) (Digit.times u v) = dyad k u * dyad k v := by
  rw [dyad, dyad, dyad, radius_add, Complex.ofReal_mul, FinitePrecision.digit_times]
  ring

theorem product_error {X Y r : ℝ} {u v : ℂ} (hr : r ≤ 1)
    (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) (hu : ‖u - x‖ ≤ 3 * r) (hv : ‖v - y‖ ≤ 3 * r) :
    ‖u * v - x * y‖ ≤ (3 * (3 + Y) + X * 3) * r := by
  have hb : ‖v‖ ≤ 3 + Y :=
    (norm_le_norm_sub_add v y).trans (add_le_add (hv.trans (by linarith)) hy)
  rw [show u * v - x * y = (u - x) * v + x * (v - y) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul hu hb (norm_nonneg _) ((norm_nonneg _).trans hu))
    (mul_le_mul hx hv (norm_nonneg _) ((norm_nonneg _).trans hx))).trans_eq (by ring)

variable {P : α → Prop} {f g : α → ℂ}

theorem Calculates.mul (h : Calculates a P f) (g' : Calculates a P g) :
    Calculates a P fun i => f i * g i := by
  obtain ⟨X, hX, hx⟩ := h.bounded
  obtain ⟨Y, hY, hy⟩ := g'.bounded
  obtain ⟨u, hu, h₁⟩ := h.eval
  obtain ⟨v, hv, h₂⟩ := g'.eval
  refine of_error (s := fun k => k + k) (v := fun i k => Digit.times (u i k) (v i k))
    (C := 3 * (3 + Y) + X * 3) (mul_nonneg hX hY) (fun i hi => ?_)
    (Fast₂.add.comp (Fast.identity _) (Fast.identity _)) (digit_times.comp hu hv) ?_
  · rw [norm_mul]
    exact mul_le_mul (hx i hi) (hy i hi) (norm_nonneg _) hX
  intro i hi k
  rw [dyad_mul]
  exact product_error (radius_le_one _) (hx i hi) (hy i hi) (h₁ i hi k) (h₂ i hi k)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
