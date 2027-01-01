/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Preparation.CutSyndrome
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.ErrorDimension
import FTQCLean.Stabilizer.ErrorStructure.Barriers.LogicalBarrier
import FTQCLean.Stabilizer.ErrorStructure.Barriers.SyndromeVolume

/-!
# A joint window for faulty data and faulty syndromes

A wrong check outcome moves the center of the syndrome ball. A Pauli
error then translates the possible syndromes. The resulting projector
tests the linear span of all compatible states and allows coherent
superpositions of both error mechanisms. No independence or bound on
the number of checks per qubit is needed.
-/

open Finset Matrix

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {w : ℕ}
  {G : κ → Pauli ι}

/-- At most `a` damaged data qubits together with at most `b` wrong
checks around the reported string `z`. -/
noncomputable def faultWindow (G : κ → Pauli ι) (z : κ → F2) (a b : ℕ) : Finset (κ → F2) :=
  image₂ (· + ·) (energyWindow z b) (errorSyndromes G a)

theorem faultWindow_no_checks (G : κ → Pauli ι) (a : ℕ) :
    faultWindow G 0 a 0 = errorSyndromes G a := by
  ext s
  simp [faultWindow, mem_image₂, mem_energyWindow]

theorem faultWindow_no_data (G : κ → Pauli ι) (z : κ → F2) (b : ℕ) :
    faultWindow G z 0 b = energyWindow z b := by
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht, e, he, rfl⟩ := mem_image₂.mp hs
    obtain ⟨P, hp, rfl⟩ := mem_errorSyndromes.mp he
    rw [GenPauli.weight_eq_zero.mp (Nat.eq_zero_of_le_zero hp), syndrome_scalar, add_zero]
    exact ht
  intro hs
  exact mem_image₂.mpr ⟨s, hs, 0, mem_errorSyndromes.mpr ⟨1, by simp, syndrome_one _⟩,
    add_zero s⟩

/-- **Exact coherent meaning of the joint test.** The accepted subspace
is spanned by applying arbitrary weight-`a`-or-less Pauli errors to the
whole check-tolerant subspace. -/
theorem faultBand_eq [DecidableEq ι] (G : κ → Pauli ι) (z : κ → F2) (a b : ℕ) :
    syndromeBand G (faultWindow G z a b) =
      ⨆ (E : Pauli ι) (_ : E.weight ≤ a),
        (syndromeBand G (energyWindow z b)).map (toMatrix E).mulVecLin := by
  simp only [syndromeBand, Submodule.map_iSup, map_syndromeSpace]
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    obtain ⟨t, ht, e, he, rfl⟩ := mem_image₂.mp hs
    obtain ⟨E, hE, rfl⟩ := mem_errorSyndromes.mp he
    exact le_iSup₂_of_le E hE (le_iSup₂_of_le t ht le_rfl)
  refine iSup₂_le fun E hE => iSup₂_le fun t ht => ?_
  exact le_iSup₂_of_le _ (mem_image₂.mpr ⟨t, ht, _, mem_errorSyndromes.mpr
    ⟨E, hE, rfl⟩, rfl⟩) le_rfl

/-- Only errors visible on the selected checks need be counted.
The two Hamming balls have different alphabets and lengths. -/
theorem card_restrict_faultWindow (hw : ∀ i, (G i).support.card ≤ w)
    (J : Finset κ) (z : κ → F2) (a b : ℕ) :
    ((faultWindow G z a b).image fun s => fun j : ↥J => s j).card ≤
      hammingBallCard 2 J.card b * hammingBallCard 4 (min (Fintype.card ι) (w * J.card)) a := by
  let r (s : κ → F2) (j : ↥J) := s j
  have hs : (faultWindow G z a b).image r ⊆ image₂ (· + ·)
      ((energyWindow z b).image r) (errorSyndromes (fun j : ↥J => G j) a) := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    obtain ⟨u, hu, e, he, rfl⟩ := mem_image₂.mp ht
    obtain ⟨P, hp, rfl⟩ := mem_errorSyndromes.mp he
    exact mem_image₂.mpr ⟨_, mem_image_of_mem r hu, _, mem_errorSyndromes.mpr ⟨P, hp, rfl⟩, rfl⟩
  have hc := card_image_restrict_hammingBall_le J z b
  rw [ZMod.card] at hc
  have ha := card_errorSyndromes_le_of_weight (G := fun j : ↥J => G j)
    (w := w) (fun _ => hw _) a
  rw [Fintype.card_coe] at ha
  exact (card_le_card hs).trans ((card_image₂_le ..).trans (Nat.mul_le_mul hc ha))

end Pauli
