/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.PlaneThreshold
import FTQCLean.FT.Counting.Toric.VoteConverse
import FTQCLean.FT.Noise.Models.Pushforward

/-!
# A cut bound for final-syndrome matching

New finite-size variant of the two-dimensional Dennis–Kitaev–Landahl–Preskill
§5.3 argument. Root at a winding cut, retaining the integer ceiling for odd
side lengths. In the repeated experiment this yields a short-time bound
which is uniform even at completely random readout. All noisy readings can
be discarded in this regime.
-/

open Finset MatchingDecoder LabelledCycles IsLocalStochastic
open scoped symmDiff

namespace Toric

variable {L T : ℕ} {p q : ℝ}

private def line (cut : Site L) (x : Bool × Fin L) : Edge L :=
  if x.1 then .inl (cut.1,x.2) else .inr (x.2,cut.2)

private theorem on_line (cut : Site L) (i : Edge L)
    (h : winding cut (Pi.single i 1) ≠ 0) : i ∈ univ.image (line cut) := by
  rcases i with ⟨x,y⟩ | ⟨x,y⟩
  · have hx : x = cut.1 := by
      by_contra hn
      apply h
      simp [winding, Ne.symm hn]
    subst x
    exact mem_image.mpr ⟨(true,y),mem_univ _,rfl⟩
  · have hy : y = cut.2 := by
      by_contra hn
      apply h
      simp [winding, Ne.symm hn]
    subst y
    exact mem_image.mpr ⟨(false,x),mem_univ _,rfl⟩

private theorem winding_sum (cut : Site L) (C : Finset (Edge L)) :
    winding cut (F2.indicator C) = ∑ i ∈ C, winding cut (Pi.single i 1) := by
  rw [← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- Match the syndrome on the physical two-dimensional torus. -/
noncomputable def planeRepair (d : Site L → F2) : Edge L → F2 :=
  F2.indicator (closedDecode edgeEnds d)

open Classical in
/-- **Two-dimensional cut bound.** Only `2 L` possible roots. This applies
to the correction output by matching, including on an empty syndrome. -/
theorem prob_planeRepair_le (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ}
    (noise : IsLocalStochastic w (fun _ => p)) (hp : 0 ≤ p) (hr : 36 * p < 1) :
    ∑ S with F2.indicator S + planeRepair (boundary (F2.indicator S)) ∉
        (toricCode L hL).C_Z, w S ≤
      L * (36 * p) ^ ((L + 1) / 2) / (1 - 36 * p) := by
  classical
  have inst : NeZero L := ⟨by omega⟩
  let cut : Site L := (0,0)
  have h := prob_closedDecode_le edgeEnds (edgeEnds_ne hL) (D := 3) (d := L)
    (by decide) (by omega) degreeIn_edgeEnds_le_four (fun i => winding cut (Pi.single i 1))
    _ (on_line cut) (by
      intro C hC hw
      rw [← winding_sum] at hw
      exact card_le_of_winding hL cut (by rwa [boundary_indicator]) hw)
    hp noise (by norm_num; exact hr)
  refine le_trans ?_ (h.trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => noise.nonneg S
    intro S hS
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro he
    rw [← winding_sum, F2.indicator_symmDiff, map_add, CharTwo.add_eq_zero] at he
    apply (mem_filter.mp hS).2
    rw [planeRepair, boundary_indicator, correction_iff hL cut, boundary_indicator,
      boundary_indicator, (closedDecode_spec edgeEnds S).1]
    exact ⟨rfl,he⟩
  · have c : (univ.image (line cut)).card ≤ 2 * L :=
      card_image_le.trans (by simp)
    have b := cutBound_le_geometric (A := (univ.image (line cut)).card) (D := 3)
      (c := (L : ℝ)) L (by decide) hp (by norm_num; exact hr) (by
        have c' : ((univ.image (line cut)).card : ℝ) ≤ 2 * L := by exact_mod_cast c
        norm_num
        linarith)
    norm_num at b
    exact b

namespace Spacetime.Vote

/-- Use the perfect terminal sample alone. -/
noncomputable def terminal (r : Fin (T + 2) → Site L → F2) : Edge L → F2 :=
  planeRepair (r (Fin.last (T + 1)))

private def tag : Location L T → Option (Edge L)
  | .inl (_,e) => some e
  | .inr _ => none

private theorem tag_rate (p q : ℝ) (e : Edge L) :
    linkRate (tag (T := T)) (Sum.elim (fun _ => p) fun _ => q) e = T * p := by
  have eq : (univ.filter fun x : Location L T => tag x = some e) =
      univ.image (fun t : Fin T => (Sum.inl (t,e) : Location L T)) := by
    ext x
    rcases x with ⟨t,d⟩ | v <;> simp [tag, eq_comm]
  rw [linkRate, eq, sum_image (by intro t _ u _ h; simpa using h)]
  simp

/-- Parity cancellation cannot increase a specified-set probability.
Repeated data faults on one qubit cost at most the sum of its input rates.
There is no condition at all on the readout rate. -/
theorem project_noise {w : Finset (Location L T) → ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) fun _ => q)) :
    IsLocalStochastic (fiberWeight (fun S => F2.support (project (ofSet S))) w)
      (fun _ => T * p) where
  nonneg _ := sum_nonneg fun S _ => noise.nonneg S
  sum_eq_one := by rw [sum_fiberWeight, noise.sum_eq_one]
  sum_superset_le R := by
    rw [sum_fiberWeight_filter]
    have h := (noise.pushWeight tag).sum_superset_le R
    rw [sum_pushWeight] at h
    simp only [tag_rate] at h
    refine le_trans ?_ h
    refine sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => noise.nonneg S
    intro S hS
    rw [mem_filter]
    refine ⟨mem_univ _, fun e he => mem_labelSet.mpr ?_⟩
    have hn := F2.mem_support.mp ((mem_filter.mp hS).2 he)
    rw [project_eq, Finset.sum_apply] at hn
    obtain ⟨⟨t,d⟩,hd,hv⟩ := exists_ne_zero_of_sum_ne_zero hn
    have heq : e = d := by
      by_contra ne
      exact hv (Pi.single_eq_of_ne ne _)
    subst d
    exact ⟨.inl (t,e), mem_toLeft.mp hd, rfl⟩

theorem failure_terminal_le (hL : 2 ≤ L) {w : Finset (Location L T) → ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) fun _ => q))
    (hp : 0 ≤ p) (hr : 36 * (T * p) < 1) :
    failure hL terminal w ≤ L * (36 * (T * p)) ^ ((L + 1) / 2) / (1 - 36 * (T * p)) := by
  classical
  have h := prob_planeRepair_le hL (project_noise noise) (by positivity) hr
  rw [sum_fiberWeight_filter] at h
  refine le_trans (le_of_eq (sum_congr (filter_congr ?_) fun _ _ => rfl)) h
  intro F _
  rw [terminal, record_final, F2.indicator_support]

end Spacetime.Vote
end Toric
