/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Dyadic

/-!
# Polynomial-time complex numbers and uniform evaluation on bounded domains
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

/-- One signed Gaussian integer per requested precision. The signs are
encoded by pairs of natural numbers written in binary. -/
def PolyNumber (z : ℂ) :=
  ∃ v : ℕ → Digit, Fast unary digitCode v ∧ ∀ k, Accurate k (v k) z 3

/-- The machine is total on all inputs. Only its approximation guarantee
is restricted to the indicated domain. -/
structure Calculates (a : α → Bits) (P : α → Prop) (f : α → ℂ) : Prop where
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, P i → ‖f i‖ ≤ C
  eval : ∃ v : α → ℕ → Digit, Fast₂ a unary digitCode v ∧
    ∀ i, P i → ∀ k, Accurate k (v i k) (f i) 3

variable {P : α → Prop} {f g : α → ℂ}

theorem PolyNumber.const (h : PolyNumber z) (a : α → Bits) (P : α → Prop) :
    Calculates a P (fun _ => z) := by
  obtain ⟨v, hv, he⟩ := h
  exact ⟨⟨_, norm_nonneg z, fun _ _ => le_rfl⟩, fun _ => v,
    hv.comp Fast.snd, fun _ _ => he⟩

theorem Calculates.at_point (h : Calculates a P f) (i : α) (hi : P i) :
    PolyNumber (f i) := by
  obtain ⟨v, hv, he⟩ := h.eval
  exact ⟨v i, hv.comp (Fast.const i) (Fast.identity _), he i hi⟩

theorem PolyNumber.of_algebraic_small (h : IsAlgebraic ℤ z) (hz : ‖z‖ ≤ 1) : PolyNumber z :=
  ⟨_, digit_fast h hz, fun k => accurate_iff.mpr ((digit_error _).trans (by norm_num))⟩

theorem PolyNumber.zero : PolyNumber 0 :=
  of_algebraic_small isAlgebraic_zero (by simp)

theorem PolyNumber.one : PolyNumber 1 :=
  of_algebraic_small isAlgebraic_one (by simp)

theorem Calculates.exact_dyad {k : α → ℕ} {v : α → Digit}
    (hk : Fast a unary k) (hv : Fast a digitCode v) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ i, P i → ‖dyad (k i) (v i)‖ ≤ C) :
    Calculates a P (fun i => dyad (k i) (v i)) :=
  ⟨⟨_, hc, he⟩, fun i t => rescaleDigit t (k i) (v i),
    rescale_fast Fast.snd (hk.comp Fast.fst) (hv.comp Fast.fst),
    fun _ _ _ => (rescale_error _ _ _).mono (by norm_num)⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
