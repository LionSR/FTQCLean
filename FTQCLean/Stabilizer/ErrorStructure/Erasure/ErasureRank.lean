/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCounting

/-!
# Stabilizer dimension and logical leakage on a region

The number of independent stabilizers supported on a region is supermodular.
The number of independent logical Paulis there is monotone and increases by at most
two bits per added qubit. The region and its complement give an exact formula for
the latter in terms of the former.
-/

open Module Finset

namespace StabCode

variable {ι : Type*} [Fintype ι] (S : StabCode ι)

/-- Dimension over `F2` of the stabilizers supported entirely in `A`. -/
noncomputable def stabilizerCount (A : Finset ι) : ℕ :=
  finrank F2 (S.hat ⊓ Symp.supported (A : Set ι) : Submodule F2 (Symp ι F2))

@[simp] theorem stabilizerCount_empty : S.stabilizerCount ∅ = 0 := by
  simp [stabilizerCount]

theorem stabilizerCount_mono : Monotone S.stabilizerCount :=
  fun _ _ h => Submodule.finrank_mono (inf_le_inf_left _ (Symp.supported_mono h))

/-- Adding sites cannot destroy a logical Pauli class that was already supported. -/
theorem logicalCount_mono : Monotone S.logicalCount := by
  intro A B h
  let N := Symp.dual S.hat ⊓ Symp.supported (A : Set ι)
  let W := S.hat ⊓ Symp.supported (B : Set ι)
  have hsup : N ⊔ W ≤ Symp.dual S.hat ⊓ Symp.supported (B : Set ι) :=
    sup_le (inf_le_inf_left _ (Symp.supported_mono h)) (S.hat_inf_le_dual_inf B)
  have hinf : N ⊓ W ≤ S.hat ⊓ Symp.supported (A : Set ι) :=
    le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq N W
  have h₁ := Submodule.finrank_mono hsup
  have h₂ := Submodule.finrank_mono hinf
  unfold logicalCount
  dsimp only [N, W] at *
  omega

variable [DecidableEq ι]

/-- The stabilizers on the survivors are precisely the superchecks. -/
theorem stabilizerCount_compl (A : Finset ι) :
    S.stabilizerCount Aᶜ = (S.superchecks A).rank := by
  rw [stabilizerCount, rank, hat_superchecks, coe_compl]

/-- The dimension lost by requiring support in both regions is bounded by that gained
on their union. -/
theorem stabilizerCount_supermodular (A B : Finset ι) :
    S.stabilizerCount A + S.stabilizerCount B ≤
      S.stabilizerCount (A ∪ B) + S.stabilizerCount (A ∩ B) := by
  let U := S.hat ⊓ Symp.supported (A : Set ι)
  let V := S.hat ⊓ Symp.supported (B : Set ι)
  have hsup : U ⊔ V ≤ S.hat ⊓ Symp.supported ((A ∪ B : Finset ι) : Set ι) :=
    sup_le (inf_le_inf_left _ (Symp.supported_mono (subset_union_left (s₂ := B))))
      (inf_le_inf_left _ (Symp.supported_mono (subset_union_right (s₁ := A))))
  have hinf : U ⊓ V ≤ S.hat ⊓ Symp.supported ((A ∩ B : Finset ι) : Set ι) := by
    intro v hv
    refine ⟨hv.1.1, Symp.mem_supported_iff.2 fun i hi => mem_inter.2 ?_⟩
    exact ⟨Symp.mem_supported_iff.1 hv.1.2 hi, Symp.mem_supported_iff.1 hv.2.2 hi⟩
  exact (Submodule.finrank_sup_add_finrank_inf_eq U V).symm.le.trans
    (Nat.add_le_add (Submodule.finrank_mono hsup) (Submodule.finrank_mono hinf))

/-- Logical loss equals twice the erasure size minus the check rank, plus the excess of
surviving over erased stabilizer dimensions. This is the dimension formula behind
Delfosse–Zémor (arXiv:1205.7036), Theorem 3.5. -/
theorem logicalCount_add_rank_add_stabilizerCount (A : Finset ι) :
    S.logicalCount A + S.rank + S.stabilizerCount A =
      2 * A.card + S.stabilizerCount Aᶜ := by
  have h := S.finrank_dual_inf_supported A
  have hm := Submodule.finrank_mono (S.hat_inf_le_dual_inf A)
  have hc := card_add_card_compl A
  unfold logicalCount rank stabilizerCount
  omega

omit [DecidableEq ι] in
/-- At most two new logical Pauli bits per added site. -/
theorem logicalCount_le_add_of_subset {A B : Finset ι} (h : A ⊆ B) :
    S.logicalCount B ≤ S.logicalCount A + 2 * (B.card - A.card) := by
  classical
  have h₁ := S.logicalCount_add_rank_add_stabilizerCount A
  have h₂ := S.logicalCount_add_rank_add_stabilizerCount B
  have h₃ := S.stabilizerCount_mono h
  have h₄ := S.stabilizerCount_mono (compl_le_compl h)
  omega

end StabCode
