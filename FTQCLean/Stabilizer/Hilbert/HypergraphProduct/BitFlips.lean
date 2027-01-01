/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.Layer
import FTQCLean.Stabilizer.Hilbert.Recovery.CriticalLoss

/-!
# Pure X and pure Z errors on hypergraph products

Each sector uses only two of the four orientations. On an off-line
critical split of a bent word the masks partition the word, so the
corresponding single-sector errors themselves are rivals.
-/

open Finset Matrix CSSCode Edmonds

namespace Pauli

variable {Q : Type} [DecidableEq Q]

variable [Fintype Q]

/-- Apply X to exactly the sites of the pattern. -/
def bitFlip (X : Finset Q) : Pauli Q := ofX (F2.indicator X)

@[simp] theorem support_bitFlip (X : Finset Q) : (bitFlip X).support = X := by
  ext q
  simp [bitFlip, F2.indicator]

@[simp] theorem bitFlip_support_ofX (x : Q → F2) : bitFlip (ofX x : Pauli Q).support =
    ofX x := by
  unfold bitFlip
  congr 1
  funext q
  rcases F2.eq_zero_or_eq_one (x q) with h | h <;> simp [F2.indicator, h]

theorem bitFlip_conflict_iff {C : CSSCode Q} {X Y : Finset Q} :
    C.toStabCode.Conflict bitFlip X Y ↔
      F2.indicator Y - F2.indicator X ∈ C.C_Z.dual ∧ F2.indicator Y - F2.indicator X ∉ C.C_X := by
  rw [StabCode.Conflict, bitFlip, bitFlip, GenPauli.ofX_inv, ← GenPauli.ofX_add,
    add_comm (-F2.indicator X), ← sub_eq_add_neg, ofX_mem_normalizer_toStabCode_iff,
    mem_hat_toStabCode]
  simp

/-- Apply Z to exactly the sites of the pattern. -/
def phaseFlip (X : Finset Q) : Pauli Q := ofZ (F2.indicator X)

@[simp] theorem support_phaseFlip (X : Finset Q) : (phaseFlip X).support = X := by
  ext q
  simp [phaseFlip, F2.indicator]

@[simp] theorem phaseFlip_support_ofZ (x : Q → F2) : phaseFlip (ofZ x : Pauli Q).support =
    ofZ x := by
  unfold phaseFlip
  congr 1
  funext q
  rcases F2.eq_zero_or_eq_one (x q) with h | h <;> simp [F2.indicator, h]

theorem phaseFlip_conflict_iff {C : CSSCode Q} {X Y : Finset Q} :
    C.toStabCode.Conflict phaseFlip X Y ↔
      F2.indicator Y - F2.indicator X ∈ C.C_X.dual ∧ F2.indicator Y - F2.indicator X ∉ C.C_Z := by
  rw [StabCode.Conflict, phaseFlip, phaseFlip, GenPauli.ofZ_inv, ← GenPauli.ofZ_add,
    add_comm (-F2.indicator X), ← sub_eq_add_neg, ofZ_mem_normalizer_toStabCode_iff,
    mem_hat_toStabCode]
  simp

end Pauli

namespace HGP

open Pauli

variable {R I S J : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
  {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {X Y : Finset ((I × J) ⊕ (R × S))}

section

variable {M N U V : Type} [DecidableEq M] [DecidableEq N] [DecidableEq U] [DecidableEq V]
  {e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))}
  {A B : Finset ((U × V) ⊕ (M × N))}

omit [DecidableEq J] in
theorem sector_of_split (ht : 2 * t ≤ d + 1) (ha : A.card ≤ t) (hb : B.card ≤ t)
    (h : BendIn H K d e (A ∪ B)) : Sector H K ((F2.indicator B - F2.indicator A) ∘ e) := by
  classical
  obtain ⟨D, hD⟩ := h
  obtain ⟨_, _, _, hd, he⟩ := D.partition ht ha hb (D.path_subset_iff.mpr hD)
  have hv : (F2.indicator B - F2.indicator A) ∘ e = hgpBlockWord D.segments D.joint := by
    funext q
    have hm : hgpBlockWord D.segments D.joint q ≠ 0 ↔ e q ∈ A ∪ B := by
      rw [← he]
      simp [Bend.path]
    by_cases hA : e q ∈ A
    · have hB := disjoint_left.mp hd hA
      have hq := F2.eq_one_of_ne_zero (hm.mpr (mem_union_left _ hA))
      simp [F2.indicator, hA, hB, hq, CharTwo.sub_eq_add]
    by_cases hB : e q ∈ B
    · have hq := F2.eq_one_of_ne_zero (hm.mpr (mem_union_right _ hB))
      simp [F2.indicator, hA, hB, hq]
    · have hq := not_ne_iff.mp (mt hm.mp (by simp [hA, hB]))
      simp [F2.indicator, hA, hB, hq]
  rw [hv]
  exact ⟨D.logical.1, D.contraction⟩

end

section

variable {M N U V : Type} [Fintype M] [Fintype N] [Fintype U] [Fintype V]
  [DecidableEq M] [DecidableEq N] [DecidableEq U] [DecidableEq V]

/-- The two residual orientations of a single Pauli sector. -/
noncomputable def sectorGraph (H : Matrix R I F2) (K : Matrix S J F2)
    (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N)))
    (f : ((S × R) ⊕ (J × I)) ≃ ((U × V) ⊕ (M × N))) (d t : ℕ) :=
  acrossGraph (fun W => BendIn H K d e W ∨ BendIn Kᵀ Hᵀ d f W) t

theorem mem_sectorGraph {A B : Finset ((U × V) ⊕ (M × N))}
    {e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))}
    {f : ((S × R) ⊕ (J × I)) ≃ ((U × V) ⊕ (M × N))} :
    s(A, B) ∈ sectorGraph H K e f d t ↔ Across A B t ∧
      (BendIn H K d e (A ∪ B) ∨ BendIn Kᵀ Hᵀ d f (A ∪ B)) :=
  mem_acrossGraph

end

/-- Single-sector graphs in the physical coordinates. -/
noncomputable def bitFlipGraph (H : Matrix R I F2) (K : Matrix S J F2) (d t : ℕ) :=
  sectorGraph H K (Equiv.refl _) (reverseBlocks R I S J) d t

noncomputable def phaseFlipGraph (H : Matrix R I F2) (K : Matrix S J F2) (d t : ℕ) :=
  sectorGraph K H (hgpSwapEquiv S J R I) (Equiv.sumComm _ _) d t

end HGP
