/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.SystematicProduct
import FTQCLean.Stabilizer.Generators

/-!
# Sites on which distinct Pauli words stay distinct modulo a stabilizer

A binary subspace of rank `r` in symplectic coordinates admits an
information set of `r` bits. At most `r` qubits meet that set. On the
remaining qubits the quotient map is injective. The result does not
require purity, a distance hypothesis, or a choice of check basis.
-/

open Finset Module

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- No two distinct Pauli vectors supported on the chosen sites
represent the same coset of the stabilizer. -/
def FreeSites (S : StabCode ι) (I : Finset ι) : Prop :=
  ∀ v ∈ S.hat, Symp.support v ⊆ I → v = 0

theorem exists_freeSites (S : StabCode ι) :
    ∃ I : Finset ι, S.numLogical ≤ I.card ∧ S.FreeSites I := by
  classical
  obtain ⟨p,e,he⟩ := LinearCode.exists_informationSet (ι := ι ⊕ ι) S.hat
  let f (z : ι ⊕ ι) := Sum.elim id id z
  let P := univ.image (f ∘ p)
  have hp : P.card ≤ S.rank := card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin]; rfl)
  refine ⟨Pᶜ,?_,?_⟩
  · rw [card_compl]
    have := S.rank_add_numLogical
    omega
  intro v hv hI
  suffices (⟨v,hv⟩ : S.hat) = 0 from congrArg Subtype.val this
  apply e.injective
  rw [map_zero]
  funext i
  rw [he]
  have hm : f (p i) ∈ P := mem_image_of_mem (f ∘ p) (mem_univ i)
  have hh := Symp.notMem_support.mp (fun h => mem_compl.mp (hI h) hm)
  change v (p i) = 0
  cases ha : p i with
  | inl j => rw [ha] at hh; exact hh.1
  | inr j => rw [ha] at hh; exact hh.2

theorem exists_free_embedding (S : StabCode ι) :
    ∃ f : Fin S.numLogical ↪ ι, ∀ v ∈ S.hat, (↑v.support : Set ι) ⊆ Set.range f → v = 0 := by
  classical
  obtain ⟨I,hI,hi⟩ := S.exists_freeSites
  let a : Fin S.numLogical ↪ I :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa))
  let f := a.trans (Function.Embedding.subtype fun i => i ∈ I)
  refine ⟨f,fun v hv h => hi v hv ?_⟩
  intro i ht
  obtain ⟨j,rfl⟩ := h ht
  exact (a j).property

end StabCode
