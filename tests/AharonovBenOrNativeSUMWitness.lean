import FTQCLean.FT.AharonovBenOr.Gadget.Native.ScheduleEvaluation

open Finset
open FTQCLean.SignedExpansion FTQCLean.AharonovBenOr

private def fresh (j : Fin 4) : Finset (Fin 3) :=
  if j = 0 ∨ j = 2 then {1} else if j = 3 then {2} else ∅

private theorem fresh_small (j : Fin 4) : (fresh j).card ≤ 1 := by
  unfold fresh
  split
  · simp
  · split <;> simp

private theorem cover_eq (G : Finset (Fin 4)) :
    OccurrenceCover.columns (Function.Embedding.refl (Fin 4)) fresh G = G.biUnion fresh := by
  ext i
  simp only [OccurrenceCover.mem_columns, mem_biUnion]
  rfl

-- Two physical slots share one column; the covered incoming slot is free.
example : ({0, 1, 2} : Finset (Fin 4)) ∈ witnessFree (OccurrenceCover.slotWitnesses fresh 2) := by
  rw [OccurrenceCover.witnessFree_slotWitnesses_iff _ fresh_small, cover_eq]
  decide

-- Including the genuinely new column tips the same support over budget.
example : ({0, 2, 3} : Finset (Fin 4)) ∉ witnessFree (OccurrenceCover.slotWitnesses fresh 2) := by
  rw [OccurrenceCover.witnessFree_slotWitnesses_iff _ fresh_small, cover_eq]
  decide

example : ({1} : Finset (Fin 4)) ∈ witnessFree (OccurrenceCover.slotWitnesses fresh 1) := by
  rw [OccurrenceCover.witnessFree_slotWitnesses_iff _ fresh_small, cover_eq]
  decide

example : witnessCoefficients (OccurrenceCover.slotWitnesses fresh 2)
    ({3} : Finset (Fin 4)) = 0 := by
  apply witnessCoefficients_eq_zero_of_card_lt _ 2 _ _ (by decide)
  intro w hw
  exact ((OccurrenceCover.mem_slotWitnesses _ _ _).mp hw).1.ge
