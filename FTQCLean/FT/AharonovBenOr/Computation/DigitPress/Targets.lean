/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Array
import FTQCLean.FT.AharonovBenOr.Computation.Press.Decode
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Loader

/-!
# Identifying each digit by its place in a decoded source register
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Press Seam

def order (S X : Ports) (r : ℕ) (p : A → ℕ) :=
  regionOrder S r (CircuitCode.blocksOf X p)

theorem index (r : ℕ) (p : A → ℕ) (i : region S r (grid A X)) :
    order S X r p i / Fintype.card S ^ r =
      CircuitCode.blocksOf X p (origin S r i) := by
  rw [order, region_rank]
  exact (split_digit (slot_lt S r i)).1

theorem tags [Nonempty S] [Nonempty X] [Nonempty A] (r : ℕ) (p : A → ℕ) :
    Tags X (order S X r p) (fun i => (origin S r i).2)
      (Fintype.card A) (Fintype.card S ^ r) := by
  refine ⟨Fintype.card_pos, pow_pos Fintype.card_pos _, ?_, ?_⟩
  · rw [Entrance.region_count, grid_card, Nat.mul_assoc]
  intro i
  rw [index]
  exact portAt_pos _ _

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
