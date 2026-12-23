/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitTime
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Algebraic.Basic

/-!
# A simple integer polynomial for an algebraic real

We descend through derivatives, so repeated roots in the initial
presentation never cause the sign test to miss the desired root.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

open Filter Topology

variable {x : ℝ}

theorem simple_factor (hx : IsAlgebraic ℤ x) :
    ∃ (p : ℤ[X]) (q : ℝ[X]), p.map (algebraMap ℤ ℝ) = (X - C x) * q ∧ q.eval x ≠ 0 := by
  obtain ⟨p, hp, he⟩ := hx
  induction p using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h p ih =>
    by_cases hd : aeval x (derivative p) = 0
    · have hn : p.natDegree ≠ 0 := by
        intro h
        have hC := eq_C_of_natDegree_eq_zero h
        rw [hC, aeval_C] at he
        have hz : p.coeff 0 = 0 := by
          change (↑(p.coeff 0) : ℝ) = 0 at he
          exact_mod_cast he
        exact hp (hC.trans (by rw [hz, map_zero]))
      exact ih _ (natDegree_derivative_lt hn) (derivative_ne_zero.mpr hn) hd
    · rw [aeval_def, eval₂_eq_eval_map] at he hd
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr he)
      refine ⟨p, q, hq, ?_⟩
      rw [← derivative_map, hq, derivative_mul, derivative_X_sub_C] at hd
      simpa using hd

theorem simple_positive (hx : IsAlgebraic ℤ x) :
    ∃ (p : ℤ[X]) (q : ℝ[X]), p.map (algebraMap ℤ ℝ) = (X - C x) * q ∧ 0 < q.eval x := by
  obtain ⟨p, q, he, hn⟩ := simple_factor hx
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact ⟨-p, -q, by rw [Polynomial.map_neg, he, mul_neg], by simpa using hn⟩
  exact ⟨p, q, he, hn⟩

theorem isolating (hx : IsAlgebraic ℤ x) :
    ∃ (p : ℤ[X]) (δ : ℝ), 0 < δ ∧ ∀ y : ℝ, |y - x| < δ → (aeval y p ≤ 0 ↔ y ≤ x) := by
  obtain ⟨p, q, he, hn⟩ := simple_positive hx
  obtain ⟨δ, hd, h⟩ := Metric.eventually_nhds_iff.mp
    (q.continuous.continuousAt.eventually (Ioi_mem_nhds hn))
  refine ⟨p, δ, hd, fun y hy => ?_⟩
  have hq : 0 < q.eval y := h (by rwa [Real.dist_eq])
  rw [aeval_def, eval₂_eq_eval_map, he, eval_mul, eval_sub, eval_X, eval_C,
    ← sub_nonpos (a := y) (b := x),
    ← mul_le_mul_iff_left₀ (b := y - x) hq, zero_mul]

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
