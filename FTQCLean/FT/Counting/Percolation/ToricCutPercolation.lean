/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.CutMatching
import FTQCLean.FT.Counting.Percolation.ToricPercolation

/-!
# Percolation rooted at a transverse cut

For each direction separately, a winding cycle can be rooted at one
of only `L` labels. The resulting bound improves the prefactor in
`Toric.Percolation.wrapBound` by a factor of `4 L`.
-/

open Finset LabelledCycles MatchingDecoder Filter Topology

namespace Toric.Percolation

variable {L : ℕ} {r : ℝ}

/-- A probability bound for percolation in a specified direction. -/
noncomputable def cutWrapBound (L : ℕ) (r : ℝ) : ℝ :=
  L / 3 * (3 * r) ^ L / (1 - 3 * r)

theorem wrapBound_eq (L : ℕ) (r : ℝ) :
    wrapBound L r = 4 * L * cutWrapBound L r := by
  unfold wrapBound cutWrapBound
  ring

theorem cutWrapBound_nonneg (L : ℕ) (hr0 : 0 ≤ r) (hr : r < 1 / 3) :
    0 ≤ cutWrapBound L r := by
  have hr' : 0 < 1 - 3 * r := by linarith
  unfold cutWrapBound
  positivity

theorem tendsto_cutWrapBound (hr0 : 0 ≤ r) (hr : r < 1 / 3) :
    Tendsto (fun L : ℕ => cutWrapBound L r) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (r := 3 * r) (by positivity)
    (by linarith)).const_mul (1 / 3 / (1 - 3 * r))
  rw [mul_zero] at h
  refine h.congr fun L => ?_
  unfold cutWrapBound
  ring

private def line (o : Bool) (cut : Site L) (i : Fin L) : Edge L :=
  if o then .inl (cut.1,i) else .inr (i,cut.2)

private theorem on_line (o : Bool) (cut : Site L) (e : Edge L)
    (hne : windingAlong o cut (Pi.single e 1) ≠ 0) : e ∈ univ.image (line o cut) := by
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · cases o with
    | false => simp [windingAlong, winding] at hne
    | true =>
      have h : x = cut.1 := by
        by_contra hn
        simp [windingAlong, winding, Ne.symm hn] at hne
      exact mem_image.mpr ⟨y,mem_univ _,by rw [h]; rfl⟩
  · cases o with
    | true => simp [windingAlong, winding] at hne
    | false =>
      have h : y = cut.2 := by
        by_contra hn
        simp [windingAlong, winding, Ne.symm hn] at hne
      exact mem_image.mpr ⟨x,mem_univ _,by rw [h]; rfl⟩

private theorem windingAlong_sum (o : Bool) (cut : Site L) (S : Finset (Edge L)) :
    (∑ i ∈ S, windingAlong o cut (Pi.single i 1)) = windingAlong o cut (F2.indicator S) := by
  rw [← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- **Finite cut percolation bound.** A whole winding cycle has to be
marked. Count its nonbacktracking continuation starting from one cut. -/
theorem prob_wraps_le_cut (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ}
    (h : IsLocalStochastic w (fun _ => r)) (hr : r < 1 / 3) (o : Bool) :
    eventProb w (Wraps o) ≤ cutWrapBound L r := by
  classical
  have : NeZero L := ⟨by omega⟩
  let cut : Site L := (0,0)
  have hr0 : 0 ≤ r := h.rate_nonneg (.inl cut)
  rw [← sum_filter_eq_eventProb]
  refine le_trans (prob_marked_cycle_le edgeEnds (edgeEnds_ne hL)
    (D := 3) (d := L) (by decide) (by omega) degreeIn_edgeEnds_le_four
    (fun e => windingAlong o cut (Pi.single e 1)) _ (on_line o cut) ?_ hr0 h
    (by norm_num; linarith) (Wraps o) ?_) ?_
  · intro C hC hn
    rw [windingAlong_sum] at hn
    refine card_le_of_winding hL cut (by rwa [boundary_indicator]) fun hw => hn ?_
    simp [windingAlong, hw]
  · rintro F ⟨C,sub,-,hc,hw⟩
    exact ⟨C,sub,by rwa [← boundary_indicator], by rw [windingAlong_sum,hw]; exact one_ne_zero⟩
  · have c : (univ.image (line o cut)).card ≤ L := card_image_le.trans (by simp)
    norm_num [cutWrapBound]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr c) (by norm_num)) (by positivity))
      (by linarith)

/-- A small density of unmarked edges guarantees wrapping in each
specified direction at the improved finite-size rate. -/
theorem prob_not_wraps_le_cut (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ}
    (h : IsLocalStochastic (fun F => w Fᶜ) (fun _ => r)) (hr : r < 1 / 3) (o : Bool) :
    eventProb w (fun F => ¬ Wraps o F) ≤ cutWrapBound L r := by
  have hw (F : Finset (Edge L)) : 0 ≤ w F := by simpa using h.nonneg Fᶜ
  exact (eventProb_mono hw fun _ hF => wraps_dualEdges_of_not_wraps hL hF).trans
    (prob_dual_wraps_le h o fun _ h' => prob_wraps_le_cut hL h' hr o)

end Toric.Percolation
