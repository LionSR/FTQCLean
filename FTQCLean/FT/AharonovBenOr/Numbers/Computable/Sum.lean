/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Number

/-!
# Uniform error slack and addition
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

variable {P : α → Prop} {f g : α → ℂ}

theorem rescale_to {k l : ℕ} {v : Digit} (h : ‖dyad l v - z‖ ≤ radius k) :
    Accurate k (rescaleDigit k l v) z 3 := by
  have hh := rescale_error k l v
  unfold Accurate at *
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hh h).trans_eq (by ring))

theorem Calculates.of_error {C B : ℝ} {s : ℕ → ℕ} {v : α → ℕ → Digit}
    (hB : 0 ≤ B) (hb : ∀ i, P i → ‖f i‖ ≤ B)
    (hs : Fast unary unary s) (hv : Fast₂ a unary digitCode v)
    (he : ∀ i, P i → ∀ k, ‖dyad (s k) (v i k) - f i‖ ≤ C * radius k) :
    Calculates a P f := by
  obtain ⟨p, hp⟩ := shift_error C
  have hk : Fast (both a unary) unary (fun r => r.2 + p) :=
    Fast₂.add.comp Fast.snd (Fast.const _)
  refine ⟨⟨_, hB, hb⟩, (fun i t => rescaleDigit t (s (t + p)) (v i (t + p))),
    rescale_fast Fast.snd (hs.comp hk) (hv.comp Fast.fst hk), fun i hi k => ?_⟩
  exact rescale_to ((he i hi _).trans (hp k))

theorem Calculates.add (h : Calculates a P f) (g' : Calculates a P g) :
    Calculates a P fun i => f i + g i := by
  obtain ⟨X, hX, hx⟩ := h.bounded
  obtain ⟨Y, hY, hy⟩ := g'.bounded
  obtain ⟨u, hu, h₁⟩ := h.eval
  obtain ⟨v, hv, h₂⟩ := g'.eval
  refine of_error (v := fun i k => u i k + v i k) (C := 6) (add_nonneg hX hY)
    (fun i hi => (norm_add_le _ _).trans (add_le_add (hx i hi) (hy i hi)))
    (Fast.identity _) (digit_add.comp hu hv) ?_
  intro i hi k
  change ‖dyad k (u i k + v i k) - _‖ ≤ _
  rw [dyad, FinitePrecision.digit_add, mul_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (h₁ i hi k) (h₂ i hi k)).trans_eq (by ring))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
