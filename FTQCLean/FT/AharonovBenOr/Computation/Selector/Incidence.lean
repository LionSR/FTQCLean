/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Last

/-!
# Incidence between selector alarms and final producers
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

structure Incidence (I J : Type) (w d : ℕ) where
  reach : I → Finset J
  depend : J → Finset I
  sees : ∀ i j, j ∈ reach i ↔ i ∈ depend j
  copies : ∀ i, (reach i).card ≤ w
  degree : ∀ j, (depend j).card ≤ d

namespace Incidence

variable (f : Incidence I J w d) [DecidableEq I] [DecidableEq J]

def mark (F : Finset I) := F.biUnion f.reach

omit [DecidableEq I] in
theorem output (F : Finset I) : (f.mark F).card ≤ w * F.card := by
  refine card_biUnion_le.trans ?_
  simpa [Nat.mul_comm] using sum_le_sum (s := F)
    (f := fun i => (f.reach i).card) (g := fun _ => w) (fun i _ => f.copies i)

omit [DecidableEq J] in
theorem inputs (T : Finset J) : (T.biUnion f.depend).card ≤ d * T.card := by
  refine card_biUnion_le.trans ?_
  simpa [Nat.mul_comm] using sum_le_sum (s := T)
    (f := fun i => (f.depend i).card) (g := fun _ => d) (fun i _ => f.degree i)

theorem restrict (T : Finset J) (F : Finset I) :
    T ⊆ f.mark F ↔ T ⊆ f.mark (F ∩ T.biUnion f.depend) := by
  constructor
  · intro h j hj
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp (h hj)
    exact mem_biUnion.mpr ⟨i, mem_inter.mpr ⟨hi, mem_biUnion.mpr
      ⟨j, hj, (f.sees _ _).mp he⟩⟩, he⟩
  intro h j hj
  obtain ⟨i, hi, he⟩ := mem_biUnion.mp (h hj)
  exact mem_biUnion.mpr ⟨i, (mem_inter.mp hi).1, he⟩

end Incidence

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
