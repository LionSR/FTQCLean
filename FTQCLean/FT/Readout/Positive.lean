/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Preparation
import FTQCLean.Codes.Quantum.Small.Light1000Optimal

/-!
# Positive generator signs in the readout certificates

Choosing the positive Hermitian lift of each independent row leaves
the symplectic code unchanged. This makes every input seed an
ordinary plus state in the exported circuits.
-/

open Finset Pauli FTQCLean.Cert.SyndromeColumns

namespace PauliReadout

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

theorem seedBit_herm (v : Symp ι F2) (b : F2) :
    seedBit (herm v) b = unit 1 := by
  have he : ∑ i, (letter (herm v) i).phase = (numY v : ZMod 4) := by
    rw [numY, natCast_card_filter]
    rfl
  simp [seedBit, rowPhase, he]

omit [DecidableEq ι] in
theorem positive_rows {S : StabCode ι} {M : κ → Pauli ι} (h : S.IsBasis M) :
    ∃ T : StabCode ι, T.IsBasis (fun j => herm (M j).toSymp) ∧ T.hat = S.hat := by
  let P := fun j => herm (M j).toSymp
  have hp : ∀ j, (P j).IsHermitian := fun _ => isHermitian_herm _
  have hc (i j : κ) : Commute (P i) (P j) := by
    simp only [P, Pauli.commute_iff, toSymp_herm]
    exact Pauli.commute_iff.mp (h.isGeneratedBy.commute i j)
  have hm : (fun j => (P j).toSymp) = fun j => (M j).toSymp :=
    funext fun _ => toSymp_herm _
  have hi : GenPauli.IsIndependent P := by
    rw [GenPauli.isIndependent_iff, hm]
    exact GenPauli.isIndependent_iff.mp h.isIndependent
  have hh := StabCode.ofGenerators_isBasis P hp hc hi
  refine ⟨_, hh, ?_⟩
  rw [hh.isGeneratedBy.hat_eq, hm, h.isGeneratedBy.hat_eq]

/-- A table at the optimal rank supplies a genuine all-positive basis.
Its row bits can all be prepared by Hadamards on zeroes. -/
theorem plus_inputs {L : List Pair} (hn : L.length = 1000) (hv : check 12 L = true) :
    ∃ (S : StabCode (Fin L.length)) (M : Fin 12 → Pauli (Fin L.length)),
      S.IsGeneratedBy M ∧ S.DistGE 3 ∧ (∀ j, (M j).toSymp = matrix 12 L j) ∧
      ∀ j b, seedBit (M j) b = unit 1 := by
  obtain ⟨S, M, hM, hd, _, hm⟩ := exists_matrix_code hv
  have hr := Light1000.rank_lower ((Fintype.card_fin _).trans hn) hd
  have hu := hM.rank_le_card
  rw [Fintype.card_fin] at hu
  obtain ⟨T, ht, he⟩ := positive_rows (hM.isBasis_of_card_eq (by rw [Fintype.card_fin]; omega))
  refine ⟨T, _, ht.isGeneratedBy, ?_, fun j => (toSymp_herm _).trans (hm j),
    fun _ _ => seedBit_herm _ _⟩
  rwa [StabCode.distGE_iff_symp, he, ← StabCode.distGE_iff_symp]

end PauliReadout
