/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BendGap
import FTQCLean.Stabilizer.Hilbert.Repetition.Deficit

/-!
# Exact leading minimax coefficient on a rectangular torus

The bend joint would require a unit syndrome. In a cyclic repetition
check, and in its transpose, that is impossible. Each direction
contributes through the first two possible lengths, with the same
central binomial factor at either length.
-/

open Finset Matrix CSSCode

namespace HGP

variable {R I S J : Type} {H : Matrix R I F2} {K : Matrix S J F2} {d : ℕ}

variable [Fintype I] [Fintype J] [Fintype S] [DecidableEq S]

variable [Fintype R] [DecidableEq I] [DecidableEq R] [DecidableEq J]

theorem no_bend_of_full_support (hh : H.activeSites = univ) (hk : K.activeSites = univ)
    (hh' : Hᵀ.activeSites = univ) (hk' : Kᵀ.activeSites = univ) : ¬ HasBend H K d := by
  intro h
  rcases h with (h | h) | (h | h) <;> obtain ⟨D⟩ := h <;>
    exact D.inactive (by simp [hh, hk, hh', hk'])

/-- Each family of lines contributes its transverse length exactly while
the line itself has length at most `2t`. -/
def rectangularMultiplicity (L M t : ℕ) : ℕ :=
  (if M ≤ 2 * t then L else 0) + (if L ≤ 2 * t then M else 0)

variable {L M t : ℕ}

/-- Exact low-rate coefficient of a rectangular cyclic product, allowing
different side lengths and either parity. -/
theorem leadingRisk_ring_product (hL : 2 ≤ L) (hM : 2 ≤ M) (ht : 2 ≤ t)
    (hl : 2 * t ≤ L + 1) (hm : 2 * t ≤ M + 1) :
    (hgp (ringRepCheck L hL) (ringRepCheck M hM)).toStabCode.leadingRisk t =
      ((2 * rectangularMultiplicity L M t * (2 * t - 1).choose t : ℕ) : ℝ) := by
  let A := ringRepCheck L hL
  let B := ringRepCheck M hM
  have ha := ofCheck_ringRepCheck_eq_span L hL
  have hb := ofCheck_ringRepCheck_eq_span M hM
  have ha' := (ofCheck_ringRepCheck_transpose_eq L hL).trans ha
  have hb' := (ofCheck_ringRepCheck_transpose_eq M hM).trans hb
  have hd : (hgp A B).toStabCode.DistGE (2 * t - 1) := by
    apply StabCode.le_distance_iff.mp
    refine le_trans ?_ (min_minDist_le_distance_hgp A B)
    simp only [A, B, ofCheck_ringRepCheck_transpose_eq, minDist_ofCheck_ringRepCheck,
      le_min_iff, Nat.cast_le]
    omega
  have h₀ := activeSites_of_repetition ha
  have h₁ := activeSites_of_repetition hb
  have h₂ := activeSites_of_repetition ha'
  have h₃ := activeSites_of_repetition hb'
  have hu : 1 ≤ t := by omega
  have hl' : 2 * t ≤ Fintype.card (Fin L) + 1 := by simpa
  have hm' : 2 * t ≤ Fintype.card (Fin M) + 1 := by simpa
  rw [leadingRisk_eq_lineLoss hd (by omega) ht (fun h =>
    no_bend_of_full_support h₀ h₁ h₂ h₃ h.2)]
  unfold A B
  congr 1
  simp only [lineLoss, h₀, h₁, h₂, h₃, card_univ, syndromeDeficit_repetition ha hu hl',
    syndromeDeficit_repetition hb hu hm', syndromeDeficit_repetition ha' hu hl',
    syndromeDeficit_repetition hb' hu hm', Fintype.card_fin, rectangularMultiplicity]
  split_ifs <;> ring

end HGP

/-- Square toric code of side `L ≥ 3`, at its first possible error order. -/
theorem leadingRisk_toricCode (L : ℕ) (hL : 3 ≤ L) :
    let t := (L + 1) / 2
    (toricCode L (by omega)).toStabCode.leadingRisk t =
      ((4 * L * (2 * t - 1).choose t : ℕ) : ℝ) := by
  let t := (L + 1) / 2
  have h : L ≤ 2 * t := by omega
  change (hgp _ _).toStabCode.leadingRisk t = _
  rw [HGP.leadingRisk_ring_product _ _ (by omega) (by omega) (by omega)]
  congr 1
  simp only [HGP.rectangularMultiplicity, ite_eq_left h]
  ring
