/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Cycles
import FTQCLean.FT.AharonovBenOr.Printer.File.Recursion
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Ports

/-!
# Recovering a source digit from an address after recursive expansion
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open Entrance

theorem original_rank [Nonempty S] (r : ℕ) (x : A → ℕ) (i : region S r A) :
    regionOrder S r x i / Fintype.card S ^ r = x (original S r i) := by
  induction r generalizing A with
  | zero => rw [pow_zero, Nat.div_one]; rfl
  | succ r ih =>
    change (region S r (grid A S)).Carrier at i
    rw [pow_succ, ← Nat.div_div_eq_div_mul, regionOrder, ih (blocksOf S x) i]
    let j := original S r i
    change (x j.1 * Fintype.card S + position S j.2) / Fintype.card S = x j.1
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos,
      Nat.div_eq_of_lt ((natural_order S).lt _), zero_add]

theorem selected_port [Nonempty S] [Nonempty X] (r : ℕ) (i : region S r (grid A X)) :
    portAt X (regionOrder S r (blocksOf X (position A)) i / Fintype.card S ^ r) =
      (original S r i).2 := by
  rw [original_rank]
  exact portAt_pos _ _

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
