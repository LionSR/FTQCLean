/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Supported

/-!
# Charging the output error of each block separately
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def rowSet (s : Finset (grid A S)) (i : A) : Finset S :=
  univ.filter (fun j : S => (show grid A S from (i, j)) ∈ s)

theorem row_mem {s : Finset (grid A S)} {i : A} {j : S} :
    j ∈ rowSet s i ↔ (i, j) ∈ s := by
  rw [rowSet, mem_filter, and_iff_right (mem_univ _)]
  rfl

theorem Limited.row {s : Finset (grid A S)} (h : Limited (blocksOf A S) k s)
    (i : A) : (rowSet s i).card ≤ k := by
  have aux (p : grid A S → Prop) [DecidablePred p] (hp : ∀ j : S, p (i, j)) :
      (rowSet s i).card ≤ (s.filter p).card := by
    refine card_le_card_of_injOn (fun j => (i, j)) ?_ ?_
    · exact fun j hj => mem_filter.mpr ⟨row_mem.mp hj, hp j⟩
    intro j _ l _ he
    exact congrArg Prod.snd he
  exact (@aux (fun j => blocksOf A S j = i) (fun _ => Classical.propDecidable _)
    (fun _ => rfl)).trans (h i)

theorem factors_write (c : Code Q S) {s : Finset (grid A S)}
    (h : Limited (blocksOf A S) k s) (d b : BadPart Q s) (i : A) :
    (cut c k).write (onRow (factors s d b) i * outputBlock c.embed) := by
  refine product_write c (h.row i) (L := fun j => factors s d b (i, j)) ?_
  intro j hj
  exact factors_off s d b _ (fun he => hj (row_mem.mpr he))

theorem grouped_neighborhood (c : Code Q S) {E : Act Q B A} {Y : Space Q B A}
    (he : E ∈ Y) {M : Act Q (grid B S) A}
    (hm : M ∈ neighborhood (blocksOf B S) k (KrausFamily.single (c.columns B * E))) :
    groupOutputs M ∈ (cut c k).sent Y := by
  let V := (cut c k).sent Y
  refine Submodule.span_induction (p := fun H _ => groupOutputs H ∈ V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨s, hs, d, b, _, rfl⟩
    rw [KrausFamily.single_op, patch_factor, ← Matrix.mul_assoc, group_right, group_error]
    exact Submodule.subset_span ⟨_, _, factors_write c hs d b, he, rfl⟩
  · exact V.zero_mem
  · exact fun _ _ _ _ => V.add_mem
  exact fun a _ _ => V.smul_mem a

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
