/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BitFlips
import Mathlib.Data.Finset.Sum

/-!
# Independent error sectors

When a conflict of a compound fault implies a conflict in one
component, the two critical counts add. The lower bound tests only
pure component faults. At weight at most `t`, an excluded component
already uses the entire fault budget. The resulting decoder competes
even with joint quantum recovery.
-/

open Finset

namespace StabCode

variable {ι L R : Type} [Fintype ι] [Fintype L] [Fintype R] {S : StabCode ι}
  {A : Finset L → Pauli ι} {B : Finset R → Pauli ι}
  {P : Finset (L ⊕ R) → Pauli ι} {t a b : ℕ}

/-- Add two certificates on separate fault locations, even when they
act on the same physical qubits. -/
theorem CriticalLoss.disjSum (ha : S.CriticalLoss A t a) (hb : S.CriticalLoss B t b)
    (hl : ∀ X, P (X.disjSum ∅) = A X) (hr : ∀ X, P ((∅ : Finset L).disjSum X) = B X)
    (he : (P ∅).support = ∅)
    (hc : ∀ X Y, S.Conflict P X Y →
      S.Conflict A X.toLeft Y.toLeft ∨ S.Conflict B X.toRight Y.toRight) :
    S.CriticalLoss P t (a + b) := by
  classical
  let l (X : Finset L) := X.disjSum (∅ : Finset R)
  let r (Y : Finset R) := (∅ : Finset L).disjSum Y
  constructor
  · intro w hw
    let D := (univ.filter fun X : Finset L => X.card ≤ t).image l
    let E := (univ.filter fun Y : Finset R => Y.card ≤ t).image r
    have hi : Function.Injective l := by
      intro X Y h
      simpa only [l, toLeft_disjSum] using congrArg Finset.toLeft h
    have hj : Function.Injective r := by
      intro X Y h
      simpa only [r, toRight_disjSum] using congrArg Finset.toRight h
    have h₁ : (a : ℝ) ≤ ∑ X ∈ D, w (P X) := by
      unfold D
      rw [sum_image hi.injOn]
      simpa only [l, hl] using ha.lower w hw
    have h₂ : (b : ℝ) ≤ ∑ X ∈ E, w (P X) := by
      unfold E
      rw [sum_image hj.injOn]
      simpa only [r, hr] using hb.lower w hw
    have h₀ : ∑ X ∈ D ∩ E, w (P X) = 0 := by
      refine sum_eq_zero fun X hx => ?_
      obtain ⟨hD, hE⟩ := mem_inter.mp hx
      obtain ⟨Y, _, rfl⟩ := mem_image.mp hD
      obtain ⟨Z, _, hZ⟩ := mem_image.mp hE
      have hY : Y = ∅ := by simpa only [l, r, toLeft_disjSum] using congrArg toLeft hZ.symm
      have h : l Y = ∅ := by simp [hY, l]
      rw [h]
      exact hw.empty _ he
    rw [Nat.cast_add]
    refine (add_le_add h₁ h₂).trans ?_
    rw [← sum_union_inter, h₀, add_zero]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hw.nonneg _
    intro X hx
    rcases mem_union.mp hx with h | h <;> obtain ⟨Y, hy, rfl⟩ := mem_image.mp h
    · exact mem_filter.mpr ⟨mem_univ _, by simpa [l] using (mem_filter.mp hy).2⟩
    · exact mem_filter.mpr ⟨mem_univ _, by simpa [r] using (mem_filter.mp hy).2⟩
  · obtain ⟨F, hf, hs, hx⟩ := ha.blocks
    obtain ⟨G, hg, ht, hy⟩ := hb.blocks
    have hL (X : Finset (L ⊕ R)) (h : X.card ≤ t) (hX : X.toLeft ∈ F) : X ∈ F.image l := by
      refine mem_image.mpr ⟨_, hX, disjSum_eq_iff.mpr ⟨rfl, ?_⟩⟩
      have he : X.toLeft.card + X.toRight.card = X.card := card_toLeft_add_card_toRight
      have := hs _ hX
      exact (card_eq_zero.mp (by omega)).symm
    have hR (X : Finset (L ⊕ R)) (h : X.card ≤ t) (hX : X.toRight ∈ G) : X ∈ G.image r := by
      refine mem_image.mpr ⟨_, hX, disjSum_eq_iff.mpr ⟨?_, rfl⟩⟩
      have he : X.toLeft.card + X.toRight.card = X.card := card_toLeft_add_card_toRight
      have := ht _ hX
      exact (card_eq_zero.mp (by omega)).symm
    refine ⟨F.image l ∪ G.image r, (card_union_le ..).trans
      (Nat.add_le_add (card_image_le.trans hf) (card_image_le.trans hg)), ?_, ?_⟩
    · intro X h
      rcases mem_union.mp h with h | h <;> obtain ⟨Y, hY, rfl⟩ := mem_image.mp h
      · simp [l, hs Y hY]
      · simp [r, ht Y hY]
    · intro X Y hX hY h
      rcases hc _ _ h with h | h
      · exact (hx _ _ (card_toLeft_le.trans hX) (card_toLeft_le.trans hY) h).imp
          (fun k => mem_union_left _ (hL X hX k)) (fun k => mem_union_left _ (hL Y hY k))
      · exact (hy _ _ (card_toRight_le.trans hX) (card_toRight_le.trans hY) h).imp
          (fun k => mem_union_right _ (hR X hX k)) (fun k => mem_union_right _ (hR Y hY k))

end StabCode

namespace Pauli

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Independent X and Z locations. A double fault acts as Y up to phase. -/
def bitPhase (X : Finset (ι ⊕ ι)) : Pauli ι := bitFlip X.toLeft * phaseFlip X.toRight

end Pauli

namespace CSSCode

open Pauli

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : CSSCode ι} {t a b : ℕ}

/-- No joint recovery can improve the leading sum of the two sector losses. -/
theorem criticalLoss_bitPhase (ha : C.toStabCode.CriticalLoss bitFlip t a)
    (hb : C.toStabCode.CriticalLoss phaseFlip t b) :
    C.toStabCode.CriticalLoss bitPhase t (a + b) := by
  have hz : F2.indicator (∅ : Finset ι) = 0 := by ext; simp [F2.indicator]
  refine ha.disjSum hb ?_ ?_ ?_ ?_
  · intro X
    simp only [bitPhase, toLeft_disjSum, toRight_disjSum, phaseFlip, hz, GenPauli.ofZ_zero,
      mul_one]
  · intro X
    simp only [bitPhase, toLeft_disjSum, toRight_disjSum, bitFlip, hz, GenPauli.ofX_zero,
      one_mul]
  · have hl : (∅ : Finset (ι ⊕ ι)).toLeft = ∅ := by ext; simp
    have hr : (∅ : Finset (ι ⊕ ι)).toRight = ∅ := by ext; simp
    simp [bitPhase, bitFlip, phaseFlip, hz, hl, hr, GenPauli.support_def]
  · intro X Y h
    rw [StabCode.Conflict, mem_normalizer_toStabCode, mem_hat_toStabCode] at h
    rw [bitFlip_conflict_iff, phaseFlip_conflict_iff]
    simp only [bitPhase, bitFlip, phaseFlip, GenPauli.mul_x, GenPauli.mul_z, GenPauli.inv_x,
      GenPauli.inv_z, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofZ_x, GenPauli.ofZ_z,
      GenPauli.x_toSymp, GenPauli.z_toSymp, add_zero, zero_add] at h
    rw [sub_eq_neg_add, sub_eq_neg_add]
    exact (not_and_or.mp h.2).imp (fun k => ⟨h.1.1, k⟩) (fun k => ⟨h.1.2, k⟩)

end CSSCode
