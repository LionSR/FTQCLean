/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Copies

/-!
# Pin and gate formulas for an arbitrary row of a printed panel
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace Wiring

def row (p : Wiring G) (b t : ℕ) (a : Leads G) (i : ℕ) :=
  p.run (b + i * p.size) t (shift (i * p.inputs) a)

theorem row_zero (p : Wiring G) (b t : ℕ) (a : Leads G) :
    p.row b t a 0 = p.run b t a := by
  have h : shift 0 a = a := by
    funext j
    exact congrArg a (Nat.zero_add j)
  simp only [row, zero_mul, add_zero, h]

theorem row_succ (p : Wiring G) (b t : ℕ) (a : Leads G) (i : ℕ) :
    p.row b t a (i + 1) = p.row (b + p.size) t (shift p.inputs a) i := by
  have h : shift (p.inputs + i * p.inputs) a = shift (i * p.inputs) (shift p.inputs a) := by
    funext j
    exact congrArg a (Nat.add_assoc _ _ j)
  simp only [row, h, Nat.succ_mul, add_assoc, Nat.add_comm (i * p.size) p.size,
    Nat.add_comm (i * p.inputs) p.inputs]

theorem panel_gates (p : Wiring G) (n b t : ℕ) (a : Leads G) :
    ((p.copies n).run b t a).2 = ∑ i ∈ range (n + 1), (p.row b t a i).2 := by
  induction n generalizing b a with
  | zero => simp [copies, row_zero]
  | succ n ih =>
    rw [sum_range_succ', add_comm _ (p.row b t a 0).2, row_zero]
    change (p.run b t a).2 + ((p.copies n).run (b + p.size) t (shift p.inputs a)).2 = _
    rw [ih]
    simp only [row_succ]

theorem panel_pin (p : Wiring G) (n b t : ℕ) (a : Leads G)
    {i j : ℕ} (hi : i < n + 1) (hj : j < p.outputs) :
    ((p.copies n).run b t a).1 (i * p.outputs + j) = (p.row b t a i).1 j := by
  induction n generalizing i b a with
  | zero =>
    have he : i = 0 := by omega
    simp only [he, copies, row_zero, zero_mul, zero_add]
  | succ n ih =>
    cases i with
    | zero =>
      simp only [copies, par, zero_mul, zero_add, ite_eq_left hj, row_zero]
    | succ i =>
      have he : (i + 1) * p.outputs + j = p.outputs + (i * p.outputs + j) := by
        rw [Nat.succ_mul, Nat.add_comm (i * p.outputs), Nat.add_assoc]
      simp only [copies, par, he, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left, row_succ]
      exact ih _ _ (by omega)

end Wiring

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
