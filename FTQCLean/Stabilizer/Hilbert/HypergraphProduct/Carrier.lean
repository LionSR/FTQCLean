/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.Sectors
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.BinaryLine

/-!
# Critical supports of hypergraph product codes

On at most one qubit above a distance lower bound, failure of erasure
correction is equivalent to containing one of the following in some
sector: an active line supporting a nonzero classical word, or the
two segments and the joint of a single bend.
-/

open Finset Matrix CSSCode

namespace CSSCode

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- An uncorrectable CSS region supports a pure X or pure Z logical. -/
theorem not_avoiding_iff (C : CSSCode Q) (W : Finset Q) :
    ¬ C.toStabCode.codeSpace.logicalRegions.Avoiding W ↔
      (∃ v, (v ∈ C.C_Z.dual ∧ v ∉ C.C_X) ∧ ∀ q, v q ≠ 0 → q ∈ W) ∨
      (∃ v, (v ∈ C.C_X.dual ∧ v ∉ C.C_Z) ∧ ∀ q, v q ≠ 0 → q ∈ W) := by
  rw [StabCode.avoiding_iff_no_logical]
  constructor
  · intro h
    push Not at h
    obtain ⟨v, hv, hs, hn⟩ := h
    obtain ⟨hx, hz⟩ := mem_dual_hat_toStabCode.mp hv
    rw [mem_hat_toStabCode] at hn
    rcases not_and_or.mp hn with h | h
    · exact .inl ⟨_, ⟨hx, h⟩, fun _ h => hs (Symp.mem_support.mpr (.inl h))⟩
    · exact .inr ⟨_, ⟨hz, h⟩, fun _ h => hs (Symp.mem_support.mpr (.inr h))⟩
  · rintro (⟨v, ⟨hv, hn⟩, hs⟩ | ⟨v, ⟨hv, hn⟩, hs⟩) h
    · apply hn
      refine (mem_hat_toStabCode.mp (h (Symp.mk v 0)
        (mem_dual_hat_toStabCode.mpr ⟨hv, C.C_X.dual.zero_mem⟩) ?_)).1
      intro q hq
      exact hs q (by simpa using hq)
    · apply hn
      refine (mem_hat_toStabCode.mp (h (Symp.mk 0 v)
        (mem_dual_hat_toStabCode.mpr ⟨C.C_Z.dual.zero_mem, hv⟩) ?_)).2
      intro q hq
      exact hs q (by simpa using hq)

end CSSCode

namespace HGP

variable {R I S J : Type} {H : Matrix R I F2} {K : Matrix S J F2} {d : ℕ}
variable {Q : Type} {e : ((I × J) ⊕ (R × S)) ≃ Q} {W : Finset Q}
variable [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]

/-- The region contains a classical word on an active line in this orientation. -/
def LineIn (H : Matrix R I F2) (K : Matrix S J F2)
    (e : ((I × J) ⊕ (R × S)) ≃ Q) (W : Finset Q) : Prop :=
  ∃ i ∈ H.activeSites, ∃ c, K *ᵥ c = 0 ∧ c ≠ 0 ∧
    ∀ j, c j ≠ 0 → e (Sum.inl (i, j)) ∈ W

/-- The region contains a single bend in this orientation. -/
def BendIn (H : Matrix R I F2) (K : Matrix S J F2) (d : ℕ)
    (e : ((I × J) ⊕ (R × S)) ≃ Q) (W : Finset Q) : Prop :=
  ∃ D : Bend H K d, ∀ q, hgpBlockWord D.segments D.joint q ≠ 0 → e q ∈ W

theorem sector_in_iff (hd : (d : ℕ∞) ≤ (hgp H K).xDistance) (hw : W.card ≤ d + 1) :
    (∃ v, Sector H K (v ∘ e) ∧ ∀ q, v q ≠ 0 → q ∈ W) ↔
      LineIn H K e W ∨ BendIn H K d e W := by
  let := Fintype.ofEquiv _ e
  constructor
  · rintro ⟨v, hv, hs⟩
    have hwt : hammingNorm (v ∘ e) ≤ d + 1 := by
      rw [hammingNorm_comp_equiv]
      exact (card_le_card (fun q h => hs q (mem_filter.mp h).2)).trans hw
    rcases hv.shape hd hwt with ⟨i, u, hu, hi, hc, hn⟩ | ⟨D, hD⟩
    · exact .inl ⟨i, mem_activeSites.mpr ⟨u, hu, hi⟩, _, hc, hn, fun _ => hs _⟩
    · exact .inr ⟨D, fun q h => hs _ (by rwa [← hD] at h)⟩
  · have lift (v : (I × J) ⊕ (R × S) → F2) (hv : Sector H K v)
        (hs : ∀ q, v q ≠ 0 → e q ∈ W) :
        ∃ y, Sector H K (y ∘ e) ∧ ∀ q, y q ≠ 0 → q ∈ W := by
      refine ⟨v ∘ e.symm, by simpa [Function.comp_assoc] using hv, fun q h => ?_⟩
      simpa using hs (e.symm q) h
    rintro (⟨i, hi, c, hc, hn, hs⟩ | ⟨D, hs⟩)
    · obtain ⟨u, hu, h⟩ := mem_activeSites.mp hi
      apply lift _ (sector_line hu h hc hn)
      rintro (⟨a, j⟩ | p) hq
      · by_cases ha : a = i
        · subst a
          exact hs j (by simpa [hgpLogicalX] using hq)
        · simp [hgpLogicalX, ha] at hq
      · exact (hq rfl).elim
    · exact lift _ ⟨D.logical.1, D.contraction⟩ hs

variable {W' : Finset ((I × J) ⊕ (R × S))}

/-- **Complete short-region test** for all ranks and both blocks. -/
theorem short_region_iff (hd : (hgp H K).toStabCode.DistGE d) (hw : W'.card ≤ d + 1) :
    ¬ (hgp H K).toStabCode.codeSpace.logicalRegions.Avoiding W' ↔
      ((LineIn H K (Equiv.refl _) W' ∨ BendIn H K d (Equiv.refl _) W') ∨
        (LineIn Kᵀ Hᵀ (reverseBlocks R I S J) W' ∨ BendIn Kᵀ Hᵀ d (reverseBlocks R I S J) W')) ∨
      ((LineIn K H (hgpSwapEquiv S J R I) W' ∨ BendIn K H d (hgpSwapEquiv S J R I) W') ∨
        (LineIn Hᵀ Kᵀ (Equiv.sumComm _ _) W' ∨ BendIn Hᵀ Kᵀ d (Equiv.sumComm _ _) W')) := by
  obtain ⟨hx, hz⟩ := distGE_toStabCode_iff.mp hd
  rw [← le_xDistance_iff] at hx
  rw [← le_zDistance_iff, zDistance_hgp_eq_xDistance_swap] at hz
  have hx' := hx
  have hz' := hz
  rw [xDistance_hgp_transpose] at hx' hz'
  rw [not_avoiding_iff, ← sector_in_iff hx hw, ← sector_in_iff hx' hw,
    ← sector_in_iff hz hw, ← sector_in_iff hz' hw]
  simp only [logicalX_iff, logicalZ_iff, or_and_right, exists_or]
  rfl

end HGP
