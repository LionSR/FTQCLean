/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Barriers.ErrorLoops
import FTQCLean.Symplectic.PauliVolume
import FTQCLean.Symplectic.Restriction
import FTQCLean.ForMathlib.Coding.BallGrowth

/-!
# Counting the syndromes seen by a sparse subfamily

The number of different syndromes induced by errors on the *whole* data
register is controlled by a Pauli ball on the union of check supports.
In particular, for `t` checks of weight at most `w`, a ball of length
`w t` suffices. This needs no bound on the column weights.
-/

open Finset Symp

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {G : κ → Pauli ι} {w : ℕ}

/-- Errors outside the specified sites have no influence on the checks. -/
theorem card_errorSyndromes_le (G : κ → Pauli ι) (A : Finset ι)
    (hA : ∀ i, (G i).support ⊆ A) (r : ℕ) :
    #(errorSyndromes G r) ≤ hammingBallCard 4 #A r := by
  classical
  let X := {p : (supported (A : Set ι) : Submodule F2 (Symp ι F2)) // weight p.val ≤ r}
  let f (p : X) (j : κ) := form (G j).toSymp p.val.val
  have hs : errorSyndromes G r ⊆ univ.image f := by
    intro s hs
    obtain ⟨P, hp, rfl⟩ := mem_errorSyndromes.mp hs
    have hw := weight_restrict_add_compl (A : Set ι) P.toSymp
    refine mem_image.mpr ⟨⟨⟨restrict (A : Set ι) P.toSymp, restrict_mem_supported _ _⟩,
      (Nat.le_add_right _ _).trans (hw.trans_le hp)⟩, mem_univ _, ?_⟩
    ext j
    have hh : (G j).toSymp ∈ supported (A : Set ι) := mem_supported_iff.mpr (hA j)
    change form (G j).toSymp (restrict (A : Set ι) P.toSymp) = _
    rw [← form_restrict_left, restrict_eq_self_iff.mpr hh, syndrome_apply]
  refine ((card_le_card hs).trans card_image_le).trans_eq ?_
  rw [card_univ, ← Nat.card_eq_fintype_card]
  exact card_weight_le_supported A r

theorem card_errorSyndromes_le_of_weight (hw : ∀ i, (G i).support.card ≤ w) (r : ℕ) :
    #(errorSyndromes G r) ≤ hammingBallCard 4 (min (Fintype.card ι) (w * Fintype.card κ)) r := by
  classical
  have hu : #(univ.biUnion fun i => (G i).support) ≤ w * Fintype.card κ :=
    card_biUnion_le.trans ((sum_le_sum fun i _ => hw i).trans_eq (by simp [mul_comm]))
  exact (card_errorSyndromes_le G _ (fun i =>
    subset_biUnion_of_mem (fun j => (G j).support) (mem_univ i)) r).trans
    (hammingBallCard_mono_length _ _ (le_min (card_le_univ _) hu))

end Pauli
