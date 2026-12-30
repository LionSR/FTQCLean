/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.ToricLeadingRisk

/-!
# Straight-line contribution on an open rectangular patch

The two lengths are `m + 1` and `n + 1`. Open repetition checks have
zero transpose kernels, so only the first block supplies straight
lines or segment pairs. We isolate the exact straight contribution.
-/

open Finset Matrix CSSCode

namespace HGP.OpenPatch

abbrev Qubit (m n : ℕ) := (Fin (m + 1) × Fin (n + 1)) ⊕ (Fin m × Fin n)

abbrev code (m n : ℕ) : StabCode (Qubit m n) :=
  (hgp (openRepCheck m) (openRepCheck n)).toStabCode

variable {m n t : ℕ}

theorem active (m : ℕ) : (openRepCheck m).activeSites = univ :=
  activeSites_of_repetition (ofCheck_openRepCheck_eq_span m)

theorem inactive (m : ℕ) : (openRepCheck m)ᵀ.activeSites = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun i h => ?_
  obtain ⟨u, hu, hi⟩ := mem_activeSites.mp h
  rw [← LinearCode.mem_ofCheck, ofCheck_openRepCheck_transpose_eq_bot, Submodule.mem_bot] at hu
  exact hi (congrFun hu i)

theorem distance_layer (hm : 2 * t ≤ m + 2) (hn : 2 * t ≤ n + 2) :
    (code m n).DistGE (2 * t - 1) := by
  apply StabCode.le_distance_iff.mp
  refine le_trans ?_ (min_minDist_le_distance_hgp (openRepCheck m) (openRepCheck n))
  simp only [ofCheck_openRepCheck_transpose_eq_bot, minDist_ofCheck_openRepCheck,
    LinearCode.minDist_bot, le_min_iff, le_top, Nat.cast_le, and_self, and_true]
  constructor <;> omega

theorem straight_loss (ht : 2 ≤ t) (hm : 2 * t ≤ m + 2) (hn : 2 * t ≤ n + 2) :
    lineLoss (openRepCheck m) (openRepCheck n) t =
      rectangularMultiplicity (m + 1) (n + 1) t * (2 * t - 1).choose t := by
  have hu : 1 ≤ t := by omega
  have hm' : 2 * t ≤ Fintype.card (Fin (m + 1)) + 1 := by simpa
  have hn' : 2 * t ≤ Fintype.card (Fin (n + 1)) + 1 := by simpa
  simp only [lineLoss, active, inactive, card_univ, card_empty,
    syndromeDeficit_repetition (ofCheck_openRepCheck_eq_span m) hu hm',
    syndromeDeficit_repetition (ofCheck_openRepCheck_eq_span n) hu hn',
    Fintype.card_fin, rectangularMultiplicity]
  split_ifs <;> ring

theorem no_transpose_bend {Q : Type}
    {e : ((Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1))) ≃ Q} {W : Finset Q} {d : ℕ} :
    ¬ BendIn (openRepCheck m)ᵀ (openRepCheck n)ᵀ d e W := by
  rintro ⟨D, _⟩
  have h : D.a ∈ (openRepCheck m)ᵀ.activeSites := mem_activeSites.mpr D.active
  simp [inactive] at h

/-- In an open patch all off-line ambiguities have segments in the first block. -/
theorem edge_iff (ht : 2 ≤ t) (hm : 2 * t ≤ m + 2) (hn : 2 * t ≤ n + 2)
    {X Y : Finset (Qubit m n)} :
    s(X, Y) ∈ bendGraph (code m n) t ↔ Across X Y t ∧
      (BendIn (openRepCheck m) (openRepCheck n) (2 * t - 1) (Equiv.refl _) (X ∪ Y) ∨
       BendIn (openRepCheck n) (openRepCheck m) (2 * t - 1)
        (hgpSwapEquiv (Fin n) (Fin (n + 1)) (Fin m) (Fin (m + 1))) (X ∪ Y)) := by
  rw [code, HGP.edge_iff (distance_layer hm hn) (by omega), BendsIn,
    or_iff_left no_transpose_bend, or_iff_left no_transpose_bend]

end HGP.OpenPatch

/-- The square open code of even distance `2t` has no bend correction. -/
theorem leadingRisk_surfaceCode_even {m t : ℕ} (ht : 2 ≤ t) (hd : m + 1 = 2 * t) :
    (surfaceCode m).toStabCode.leadingRisk t =
      ((2 * (m + 1) * (2 * t - 1).choose t : ℕ) : ℝ) := by
  have h : (surfaceCode m).toStabCode.DistGE (m + 1) :=
    StabCode.le_distance_iff.mp (distance_surfaceCode m).ge
  unfold surfaceCode at h ⊢
  rw [HGP.leadingRisk_eq_lineLoss h (by omega) ht (fun h => by omega),
    HGP.OpenPatch.straight_loss ht (by omega) (by omega)]
  congr 1
  rw [HGP.rectangularMultiplicity, ite_eq_left hd.le, two_mul (m + 1)]
