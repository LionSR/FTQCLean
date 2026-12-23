/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.End
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Layout

/-!
# Contiguous repeated inputs and a numerical source map for every memory pin
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam

structure Raw (A Y : Ports) (p : A → ℕ) (f : Y → A) (a : Y → ℕ) (k : ℕ) : Prop where
  positive : 0 < k
  width : Fintype.card Y = Fintype.card A * k
  rank : ∀ i, a i / k = p (f i)

def copiesPer (S : Ports) (r t : ℕ) := copies t * Fintype.card S ^ r

theorem raw_pins [Nonempty S] (r : ℕ) (z : Relay x t)
    (hz : Fintype.card z.pins = copies t) (p : A → ℕ)
    {a : z.pins → ℕ} (ha : Numbering (A := z.pins) a) :
    Raw A (side (grid z.pins (region S r A)) (region S r start))
      p (fromPin S A r z)
      (concatenate (byColumn (S := region S r A) (A := z.pins) (regionOrder S r p) a)
        (regionOrder S r (position start))) (copiesPer S r t) := by
  let _ := z.used
  unfold copiesPer
  rw [← hz]
  refine ⟨by positivity, ?_, ?_⟩
  · change Fintype.card ((grid z.pins (region S r A)) ⊕ (region S r start)) = _
    rw [Fintype.card_sum, grid_card, Entrance.region_count, no_pins, Nat.add_zero]
    ring
  rintro (i | i)
  · change (regionOrder S r p i.2 * Fintype.card z.pins + a i.1) / _ =
      p (origin S r i.2)
    rw [← Nat.div_div_eq_div_mul, (split_digit (hj := ha.lt i.1)).1,
      region_rank, (split_digit (hj := slot_lt S r i.2)).1]
  exact ((region_empty S start r ⟨fun i => Empty.elim i⟩).false i).elim

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
