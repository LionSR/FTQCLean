/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BitFlipLoss
import FTQCLean.Stabilizer.Hilbert.Recovery.IndependentSectors
import FTQCLean.Stabilizer.Hilbert.Surface.MatchingLoss

/-!
# Exact independent fault coefficient on an open surface code

For each direction the contribution is a count of straight masks
plus the number of canonical pure masks spanning two adjacent rows.
The two directions add with independent X and Z locations, even on
the distance-three square.
-/

open Finset Matrix CSSCode

namespace HGP.OpenPatch

open Edmonds Pauli

variable {m n a b d t : ℕ}
  {e : Qubit m n ≃ Qubit a b} {X Y W : Finset (Qubit a b)}

private theorem sector_matching (ht : 2 ≤ t) (he : GridMap e)
    (f : ((Fin n × Fin m) ⊕ (Fin (n + 1) × Fin (m + 1))) ≃ Qubit a b) :
    matchingNumber (sectorGraph (openRepCheck m) (openRepCheck n) e f (2 * t - 1) t) =
      (if n + 1 = 2 * t - 1 then 2 * m * (t - 1) else 0) * (2 * t - 1).choose t := by
  let E := sectorGraph (openRepCheck m) (openRepCheck n) e f (2 * t - 1) t
  have hl : Loopless E := (bipartite_acrossGraph _ _).loopless
  have hm (X Y) : s(X, Y) ∈ E ↔ Across X Y t ∧ n + 1 = 2 * t - 1 ∧
      ∃ T : Turn m n, T.path e ⊆ X ∪ Y := by
    rw [mem_sectorGraph, or_iff_left no_transpose_bend, Turn.bendIn_iff (by omega)]
  change matchingNumber E = _
  by_cases h : n + 1 = 2 * t - 1
  · rw [ite_eq_left h, ← h, ← card_pick, ← card_univ]
    refine le_antisymm (le_trans ?_ (card_image_le
      (s := (univ : Finset (Pick m n t))) (f := fun P => P.plain e))) ?_
    · apply matchingNumber_le_cover hl
      intro X Y hxy
      obtain ⟨ha, _, T, hT⟩ := (hm X Y).mp hxy
      obtain ⟨P, hh⟩ := Turn.covers ht he h ha hT
      exact hh.imp (fun h => mem_image.mpr ⟨P, mem_univ _, h⟩)
        (fun h => mem_image.mpr ⟨P, mem_univ _, h⟩)
    · refine le_matchingNumber_of_pairs univ (fun P => P.plain e) (fun P => P.mixed e)
        (Pick.plain_injective e).injOn (Pick.mixed_injective e (by omega)).injOn ?_ ?_
      · intro P _ Q _ heq
        exact P.plain_nonsplit he (heq.symm ▸ Q.mixed_split he (by omega))
      · exact fun P _ => (hm _ _).mpr
          ⟨P.across he ht h, h, P.turn, (P.union_masks _).ge⟩
  · rw [ite_eq_right h, zero_mul]
    refine Nat.eq_zero_of_le_zero ((matchingNumber_le_cover (F := ∅) hl ?_).trans_eq card_empty)
    intro X Y hxy
    exact (h ((hm X Y).mp hxy).2.1).elim

/-- Contribution for faults along a length-`n+1` chain in an open
patch with `m+1` parallel chains. -/
def sectorCount (m n t : ℕ) : ℕ :=
  ((if n + 1 ≤ 2 * t then m + 1 else 0) +
    (if n + 1 = 2 * t - 1 then 2 * m * (t - 1) else 0)) * (2 * t - 1).choose t

private theorem total (ht : 2 ≤ t) (hn : 2 * t ≤ n + 2) (he : GridMap e)
    (f : ((Fin n × Fin m) ⊕ (Fin (n + 1) × Fin (m + 1))) ≃ Qubit a b) :
    xLineLoss (openRepCheck m) (openRepCheck n) t +
      matchingNumber (sectorGraph (openRepCheck m) (openRepCheck n) e f (2 * t - 1) t) =
        sectorCount m n t := by
  have hn' : 2 * t ≤ Fintype.card (Fin (n + 1)) + 1 := by simpa
  rw [sector_matching ht he, sectorCount, add_mul, xLineLoss, inactive, active, card_empty,
    zero_mul, add_zero, card_univ, syndromeDeficit_repetition (ofCheck_openRepCheck_eq_span n)
      (by omega) hn', Fintype.card_fin, Fintype.card_fin]
  split_ifs <;> simp

theorem critical_bitFlip (ht : 2 ≤ t) (hm : 2 * t ≤ m + 2) (hn : 2 * t ≤ n + 2) :
    (code m n).CriticalLoss bitFlip t (sectorCount m n t) := by
  have h := criticalLoss_bitFlip (t := t) (distance_layer hm hn) (by omega) ht
  rw [xCount_bitFlipGraph (distance_layer hm hn) (by omega) ht, bitFlipGraph,
    total ht hn grid_refl] at h
  exact h

theorem critical_phaseFlip (ht : 2 ≤ t) (hm : 2 * t ≤ m + 2) (hn : 2 * t ≤ n + 2) :
    (code m n).CriticalLoss phaseFlip t (sectorCount n m t) := by
  have h := criticalLoss_phaseFlip (t := t) (distance_layer hm hn) (by omega) ht
  rw [xCount_phaseFlipGraph (distance_layer hm hn) (by omega) ht, phaseFlipGraph,
    total ht hm grid_swap] at h
  exact h

theorem critical_bitPhase (ht : 2 ≤ t) (hm : 2 * t ≤ m + 2) (hn : 2 * t ≤ n + 2) :
    (code m n).CriticalLoss bitPhase t (sectorCount m n t + sectorCount n m t) :=
  CSSCode.criticalLoss_bitPhase (critical_bitFlip ht hm hn) (critical_phaseFlip ht hm hn)

theorem count_odd (ht : 2 ≤ t) (hd : m + 1 = 2 * t - 1) :
    sectorCount m m t = (m + 1 + m ^ 2) * (2 * t - 1).choose t := by
  rw [sectorCount, ite_eq_left (show m + 1 ≤ 2 * t by omega), ite_eq_left hd]
  rw [show m = 2 * (t - 1) by omega]
  ring

end HGP.OpenPatch

/-- **Odd unrotated surface code, independent bit flips.** There are
`m+1` straight contributions and `m²` contributions from turns. -/
theorem criticalLoss_surfaceCode_bitFlip {m t : ℕ} (ht : 2 ≤ t) (hd : m + 1 = 2 * t - 1) :
    (surfaceCode m).toStabCode.CriticalLoss Pauli.bitFlip t
      ((m + 1 + m ^ 2) * (2 * t - 1).choose t) := by
  rw [← HGP.OpenPatch.count_odd ht hd]
  exact HGP.OpenPatch.critical_bitFlip ht (by omega) (by omega)
