/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Restricted

/-!
# Restricting to the rows actually read by the queried logical decisions
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open SignedClock PhysicalClock RecordChronology

variable {N : Type} {δ : ℝ}

variable [DecidableEq J] {z : J → Rule J m w}

def bits (F : Finset J) (i : J) : Bool := decide (i ∈ F)

def window (z : J → Rule J m w) (T : Finset J) : Finset (J × Fin m) :=
  (T.biUnion fun j => (z j).rows) ×ˢ univ

theorem window_card (z : J → Rule J m w) (T : Finset J) :
    (window z T).card ≤ w * m * T.card := by
  rw [window, card_product, card_univ, Fintype.card_fin, mul_right_comm]
  apply Nat.mul_le_mul_right
  refine card_biUnion_le.trans ?_
  simpa [Nat.mul_comm] using sum_le_sum (s := T)
    (f := fun i => (z i).rows.card) (g := fun _ => w) (fun i _ => (z i).bound)

variable [Fintype J]

def select (z : J → Rule J m w) (F : Finset (J × Fin m)) :=
  univ.filter (fun i => (z i).run (bits F))

theorem mem_select (z : J → Rule J m w) (F : Finset (J × Fin m)) (i : J) :
    i ∈ select z F ↔ (z i).run (bits F) = true := by simp [select]

theorem selected (z : J → Rule J m w) (F : Finset (J × Fin m)) :
    bits (select z F) = flags z (bits F) := by
  funext i
  simp [bits, mem_select, flags]

theorem restrict_window (z : J → Rule J m w) (T : Finset J) (F : Finset (J × Fin m)) :
    T ⊆ select z F ↔ T ⊆ select z (F ∩ window z T) := by
  have he (j) (hj : j ∈ T) : (z j).run (bits F) = (z j).run (bits (F ∩ window z T)) := by
    refine (z j).localizes _ _ fun i hi => ?_
    funext l
    have hh : (i, l) ∈ window z T :=
      mem_product.mpr ⟨mem_biUnion.mpr ⟨j, hj, hi⟩, mem_univ _⟩
    simp [slot, bits, hh]
  constructor <;> intro h j hj <;> simpa only [mem_select, he j hj] using h hj

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
