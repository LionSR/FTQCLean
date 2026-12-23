/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Stretch
import FTQCLean.FT.AharonovBenOr.BitMachine.Sizes

/-!
# Linear bit growth for one grid permutation

The numerical labels use unary, so it is essential to control the
sum of their lengths across all new wires.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def stretchFactor (s : ℕ) := s * (s + 1) + 1

theorem stretchFactor_pos (s : ℕ) : 0 < stretchFactor s := Nat.succ_pos _

theorem digit_size (s i : ℕ) :
    (lists unary (digitRow s i)).length ≤ stretchFactor s * (2 * i + 2) := by
  have hb : ∀ j ∈ digitRow s i, (unary j).length ≤ i * s + s := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    rw [unary_length]
    exact Nat.add_le_add_left (List.mem_range.mp hk).le _
  apply (lists_bound hb).trans
  rw [digit_length, stretchFactor]
  nlinarith

theorem stretch_size (s : ℕ) (l : List ℕ) :
    (lists unary (stretch s l)).length ≤ stretchFactor s * (lists unary l).length := by
  induction l with
  | nil =>
    change 1 ≤ stretchFactor s * 1
    rw [mul_one]
    exact stretchFactor_pos s
  | cons i t ih =>
    rw [stretch, List.flatMap_cons, ← stretch, lists_cons, unary_length, Nat.mul_add]
    exact (append_size _ _ _).trans (Nat.add_le_add (digit_size s i) ih)

def expandedRoute (s : ℕ) (a : Route) : Route := (a.1, stretch s a.2.1, stretch s a.2.2)

theorem route_size (s : ℕ) (r : Route) :
    (routeCode (expandedRoute s r)).length ≤ stretchFactor s * (routeCode r).length := by
  rcases r with ⟨i, p, q⟩
  have hp := stretch_size s p
  have hq := stretch_size s q
  have hh := Nat.le_mul_of_pos_left (2 * i + 1) (stretchFactor_pos s)
  have hc := stretchFactor_pos s
  simp only [routeCode, expandedRoute, both, pair_length, unary_length]
  linarith

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
