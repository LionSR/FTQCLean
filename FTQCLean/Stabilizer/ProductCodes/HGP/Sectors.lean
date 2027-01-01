/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.Short
import FTQCLean.Stabilizer.ProductCodes.HGP.LogicalBasis
import FTQCLean.Codes.Quantum.CSSReindex

/-!
# Detecting and classifying logical words in all four HGP sectors

Use one oriented contraction test. Exchanging factors changes X into Z,
and transposing both factors in reverse order exchanges the two blocks.
A sector contributes a nonzero logical word only when its indexing
classical code is nonzero. Thus the product distance alone suffices to
apply the short-word classification.
-/

open Finset Matrix CSSCode

namespace HGP

variable {R I S J : Type} {H : Matrix R I F2} {K : Matrix S J F2} {d : ℕ}

/-- The permutation bringing the second block to the first in the dual product. -/
def reverseBlocks (R I S J : Type) :
    ((S × R) ⊕ (J × I)) ≃ ((I × J) ⊕ (R × S)) :=
  (Equiv.sumComm _ _).trans (hgpSwapEquiv S J R I)

variable [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq S]

/-- A cycle detected by a contraction on the first block. -/
def Sector (H : Matrix R I F2) (K : Matrix S J F2) (v : (I × J) ⊕ (R × S) → F2) : Prop :=
  hgpHZ H K *ᵥ v = 0 ∧ ∃ u, H *ᵥ u = 0 ∧
    u ᵥ* Matrix.of (fun i j => v (Sum.inl (i, j))) ≠ 0

/-- A classical word on any active row gives a nontrivial sector. -/
theorem sector_line {i : I} {u : I → F2} {x : J → F2}
    (hu : H *ᵥ u = 0) (hi : u i ≠ 0) (hx : K *ᵥ x = 0) (hn : x ≠ 0) :
    Sector H K (hgpLogicalX R S i x) := by
  refine ⟨hgpHZ_mulVec_hgpLogicalX _ _ _ hx, u, hu, fun h => hn ?_⟩
  funext j
  have he := congrFun h j
  simpa [vecMul, dotProduct, hgpLogicalX, mul_ite, F2.eq_one_of_ne_zero hi] using he

variable [DecidableEq R] [DecidableEq J] {v : (I × J) ⊕ (R × S) → F2}

theorem logicalX_iff :
    (v ∈ (hgp H K).C_Z.dual ∧ v ∉ (hgp H K).C_X) ↔
      Sector H K v ∨ Sector Kᵀ Hᵀ (v ∘ reverseBlocks R I S J) := by
  let A := Matrix.of fun i j => v (Sum.inl (i, j))
  let B := Matrix.of fun r s => v (Sum.inr (r, s))
  have h : v = hgpBlockWord A B := by funext q; cases q <;> rfl
  have h' : v ∘ reverseBlocks R I S J = hgpBlockWord Bᵀ Aᵀ := by
    funext q; cases q <;> rfl
  rw [hgp, ofCheck_C_Z, ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
    Sector, Sector, h', h, hgpHZ_mulVec_blockWord, hgpHZ_mulVec_blockWord]
  have he : Bᵀ * Hᵀᵀ = Kᵀᵀ * Aᵀ ↔ A * Kᵀ = Hᵀ * B := by
    rw [← transpose_mul, ← transpose_mul, transpose_inj, eq_comm]
  rw [he, ← and_or_left]
  exact and_congr_right fun hc => hgpBlockWord_notMem_iff hc

/-- Swap a Z logical into the X sectors of the exchanged product. -/
theorem logicalZ_iff :
    (v ∈ (hgp H K).C_X.dual ∧ v ∉ (hgp H K).C_Z) ↔
      Sector K H (v ∘ hgpSwapEquiv S J R I) ∨
        Sector Hᵀ Kᵀ (v ∘ Equiv.sumComm _ _) := by
  let e := hgpSwapEquiv R I S J
  have he : (v ∘ e.symm) ∘ reverseBlocks S J R I = v ∘ Equiv.sumComm _ _ := by
    funext q; cases q <;> rfl
  have he' : v ∘ e.symm = v ∘ hgpSwapEquiv S J R I := by funext q; cases q <;> rfl
  refine Iff.trans ?_ ((logicalX_iff (H := K) (K := H) (v := v ∘ e.symm)).trans ?_)
  · rw [hgp, hgp, ofCheck_C_X, ofCheck_C_Z, ofCheck_C_X, ofCheck_C_Z,
      LinearCode.dual_ofGenerator, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
      LinearCode.mem_ofCheck, hgpHX_eq_submatrix_hgpHZ H, hgpHZ_eq_submatrix_hgpHX H]
    change ((hgpHZ K H).submatrix (Equiv.prodComm R J) e *ᵥ v = 0 ∧
      v ∉ LinearCode.ofGenerator ((hgpHX K H).submatrix (Equiv.prodComm I S) e)) ↔ _
    rw [submatrix_mulVec_equiv, LinearCode.mem_ofGenerator_submatrix]
    exact and_congr_left' ((Equiv.prodComm R J).surjective.injective_comp_right.eq_iff' rfl)
  · rw [he, he']

/-- At most one extra qubit above the X-distance bound allows a single bend. -/
theorem Sector.shape (h : Sector H K v) (hd : (d : ℕ∞) ≤ (hgp H K).xDistance)
    (hw : hammingNorm v ≤ d + 1) :
    HasLine H K (Matrix.of fun i j => v (Sum.inl (i, j))) ∨
      ∃ D : Bend H K d, v = hgpBlockWord D.segments D.joint := by
  obtain ⟨hc, u, hu, hn⟩ := h
  have hH : LinearCode.ofCheck H ≠ ⊥ := by
    intro he
    have h' := LinearCode.mem_ofCheck.mpr hu
    rw [he, Submodule.mem_bot] at h'
    exact hn (by rw [h', zero_vecMul])
  let A := Matrix.of fun i j => v (Sum.inl (i, j))
  let B := Matrix.of fun r s => v (Sum.inr (r, s))
  have hv : v = hgpBlockWord A B := by funext q; cases q <;> rfl
  have hAB := (hgpHZ_mulVec_blockWord H K A B).mp (hv ▸ hc)
  rcases line_or_bend (hd.trans (xDistance_hgp_le_right H K hH)) hAB hu hn
    (hv ▸ hw) with ha | ⟨D, hA, hB⟩
  · exact .inl ha
  · exact .inr ⟨D, by rw [hv, hA, hB]⟩

end HGP
