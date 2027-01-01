/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Hamming.Binary
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.ErrorVolume
import FTQCLean.Stabilizer.ErrorStructure.Barriers.SyndromeVolume

/-!
# The coherent covering radius of binary quantum Hamming codes

These distance-three CSS codes illustrate the distinction between a defect
count and the number of physical errors. Their `2r` syndrome bits can be
arbitrary and two Pauli errors still suffice. The proof uses the usual
single-column decoding of each binary Hamming matrix separately.
-/

open Finset Matrix Pauli

namespace BinaryHamming

variable {r : ℕ}

private theorem realize_half (s : Fin r → F2) :
    ∃ x : Qubit r → F2, hammingNorm x ≤ 1 ∧ binaryHammingMatrix (Fin r) *ᵥ x = s := by
  by_cases hs : s = 0
  · exact ⟨0, by simp, by rw [hs, mulVec_zero]⟩
  let i : Qubit r := ⟨s, hs⟩
  exact ⟨Pi.single i 1, hammingNorm_single_le i _, by rw [mulVec_single_one]; rfl⟩

/-- The `e`-error space fills the entire Hilbert space precisely at radius two.
This is a covering statement, independent of any ability to recover logical data. -/
theorem errorSpace_eq_top_iff (hr : 3 ≤ r) (e : ℕ) :
    (css r hr).toStabCode.errorSpace e = ⊤ ↔ 2 ≤ e := by
  let H := binaryHammingMatrix (Fin r)
  let G := CSSCode.checkGenerators H H
  have ho := isWeaklySelfDual_simplex hr
  change simplex r ≤ (simplex r).dual at ho
  rw [simplex_eq, LinearCode.dual_ofGenerator, LinearCode.ofGenerator_le_ofCheck_iff] at ho
  have he : css r hr = CSSCode.ofCheck H H ho := CSSCode.ext (simplex_eq r) (simplex_eq r)
  have hg : (css r hr).toStabCode.IsGeneratedBy G :=
    he.symm ▸ CSSCode.ofCheck_isGeneratedBy H H ho
  have hd : (css r hr).toStabCode.rank = r + r := by
    rw [CSSCode.rank_toStabCode]
    exact congrArg₂ (· + ·) (finrank_simplex r) (finrank_simplex r)
  constructor
  · intro ht
    by_contra! h
    have h₁ : (css r hr).toStabCode.errorSpace 1 = ⊤ :=
      top_unique (ht.ge.trans ((css r hr).toStabCode.errorSpace_mono (by omega)))
    have hb := card_errorSyndromes_le G univ (fun _ => subset_univ _) 1
    rw [(hg.errorSpace_eq_top_iff 1).mp h₁, hd, pow_add, card_univ, card_qubit] at hb
    simp [hammingBallCard, Finset.sum_range_succ, ConcatRate.hammingN] at hb
    have h₈ : 8 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr
    nlinarith [Nat.sub_le (2 ^ r) 1]
  intro h
  rw [hg.errorSpace_eq_top_iff, hd]
  have hv : errorSyndromes G e = univ := by
    refine eq_univ_of_forall fun s => ?_
    obtain ⟨z, hz, hez⟩ := realize_half (s ∘ Sum.inl)
    obtain ⟨x, hx, hex⟩ := realize_half (s ∘ Sum.inr)
    refine mem_errorSyndromes.mpr ⟨ofX x * ofZ z, ?_, ?_⟩
    · refine (GenPauli.weight_mul_le _ _).trans ?_
      rw [GenPauli.weight_ofX, GenPauli.weight_ofZ]
      omega
    rw [CSSCode.syndrome_checkGenerators]
    simp only [GenPauli.mul_x, GenPauli.mul_z, GenPauli.ofX_z, GenPauli.ofZ_x,
      GenPauli.ofZ_z, GenPauli.ofX_x, zero_add, add_zero, H, hez, hex]
    funext i
    cases i <;> rfl
  rw [hv, card_univ, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ZMod.card]

end BinaryHamming
