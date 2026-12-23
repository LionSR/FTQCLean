/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Budget

/-!
# Unary accuracy and the arbitrary positive tolerance formulation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {c k v w d b n : ℕ} {ε : ℝ}

open PhysicalClock

structure Precision (k : ℕ) (ε : ℝ) : Prop where
  sufficient : FinitePrecision.radius k ≤ ε
  efficient : k ≤ Program.request ε

theorem Precision.request (h : 0 < ε) : Precision (Program.request ε) ε :=
  ⟨by linarith [Program.request_bound h, FinitePrecision.radius_pos (Program.request ε)],
    le_rfl⟩

theorem Precision.dyadic (k : ℕ) : Precision k (FinitePrecision.radius k) := by
  refine ⟨le_rfl, ?_⟩
  by_contra! h
  have hn := FinitePrecision.radius_anti h.le
  have hp := FinitePrecision.radius_pos k
  linarith [Program.request_bound hp]

theorem Precision.positive (h : Precision k ε) : 0 < ε :=
  (FinitePrecision.radius_pos _).trans_le h.sufficient

theorem Precision.local (h : Precision k ε) (c v : ℕ) :
    reserve c k v ≤ ε / 2 := by
  apply (reserve_le _ _ _).trans
  rw [FinitePrecision.radius_step]
  exact div_le_div_of_nonneg_right h.sufficient (by norm_num)

theorem Precision.log (h : Precision k ε) (hv : 0 < v) :
    (k : ℝ) ≤ 20 * Entrance.logSize v ε :=
  (show (k : ℝ) ≤ (↑(bitCount (Program.request ε) v + 1) : ℝ) by
    exact_mod_cast (h.efficient.trans ((Nat.le_add_right _ v.size).trans (Nat.le_succ _)))).trans
      (precision_bound hv h.positive)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
