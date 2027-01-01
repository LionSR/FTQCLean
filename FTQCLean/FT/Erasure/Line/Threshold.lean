/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Windows
import FTQCLean.FT.Noise.TailBounds.RunAvoidance

/-!
# Exact pairing threshold for sliding loss windows

Two copies of the iid triggers can avoid erasing any common site
on arbitrarily long open lines exactly when 2wp ≤ 1.

Above the threshold, a chain of triggers with successive gaps at
most 2w − 1 blocks every possible trigger in the other copy. The
probability of such chains eventually exceeds the probability of
the empty configuration, contradicting the two marginal constraints.

This characterizes the coupling hypothesis in the capacity proof.
It does not compute capacity above the threshold.
-/

open Finset Filter RunAvoidance

namespace HazardLoss.Line

variable {n w : ℕ} {p : ℝ}

private theorem blocks (hw : 0 < w) {A : Finset (Fin (n + 1 - w))}
    (hA : Chain (2 * w - 1) (n + 1 - w) (A.map Fin.valEmbedding))
    (j : Fin (n + 1 - w)) : ∃ k ∈ A, k ∈ conflicts (window n w) j := by
  by_cases hj : j.val < w
  · obtain ⟨k, hk, he⟩ := mem_map.1 hA.2.1
    rw [Fin.valEmbedding_apply] at he
    exact ⟨k, hk, mem_conflicts.2 (by omega)⟩
  obtain ⟨b, hb, hlo, hhi⟩ := hA.2.2 (j.val + 1 - w) (by omega)
  obtain ⟨k, hk, he⟩ := mem_map.1 hb
  rw [Fin.valEmbedding_apply] at he
  exact ⟨k, hk, mem_conflicts.2 (by omega)⟩

open Classical in
private theorem chains_le (hw : 0 < w)
    (Q : ErasurePairing (lost (window n w)) (faultWeight (fun _ => p))) :
    ∑ A : Finset (Fin (n + 1 - w)) with Chain (2 * w - 1) (n + 1 - w)
      (A.map Fin.valEmbedding), faultWeight (fun _ => p) A ≤
      faultWeight (fun _ => p) (∅ : Finset (Fin (n + 1 - w))) := by
  rw [← Q.right]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun A : Finset (Fin (n + 1 - w)) => Chain (2 * w - 1) (n + 1 - w)
      (A.map Fin.valEmbedding)) univ)
    (fun A _ _ => Q.nonneg A ∅))
  refine sum_le_sum fun A hA => le_of_eq ?_
  rw [← Q.left A]
  refine sum_eq_single_of_mem ∅ (mem_univ _) fun C _ hc => ?_
  by_contra h
  obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.1 hc
  obtain ⟨k, hk, hconf⟩ := blocks hw (mem_filter.1 hA).2 j
  obtain ⟨i, hi, hi'⟩ := (mem_touching _).1 hconf
  exact disjoint_left.1 (Q.disjoint A C h) ((mem_lost _).2 ⟨k, hk, hi'⟩)
    ((mem_lost _).2 ⟨j, hj, hi⟩)

private theorem edge_le_half (hw : 0 < w) (hn : w ≤ n)
    (Q : ErasurePairing (lost (window n w)) (faultWeight (fun _ => p))) : p ≤ 1 / 2 := by
  let i : Fin n := ⟨0, by omega⟩
  have he : incident (window n w) i = {⟨0, by omega⟩} := by
    ext j
    rw [mem_incident, mem_window, mem_singleton, Fin.ext_iff]
    dsimp [i]
    omega
  have h := Q.siteRate_le_half (sum_faultWeight _) i
  rw [siteRate, loss_prob, rate, he, prod_singleton] at h
  linarith

/-- For all sufficiently large lengths, pairing is feasible exactly up
to the inclusive threshold. Below it the construction works at every length. -/
theorem eventually_paired_iff (hw : 0 < w) (hp : 0 ≤ p) :
    ∀ᶠ n : ℕ in atTop,
      Nonempty (ErasurePairing (lost (window n w)) (faultWeight (fun _ => p))) ↔
        2 * w * p ≤ 1 := by
  by_cases h : 2 * w * p ≤ 1
  · exact Eventually.of_forall fun n => iff_of_true ⟨(paired n hw hp h).choose⟩ h
  have h₀ : 0 < p := hp.lt_of_ne fun he => h (by rw [← he, mul_zero]; norm_num)
  by_cases h₁ : p < 1
  · have hs : 1 < (((2 * w - 1 : ℕ) : ℝ) + 1) * p := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * w)]
      push_cast
      simpa using lt_of_not_ge h
    obtain ⟨m, hm⟩ := eventually_atTop.1
      (eventually_prob_gt_empty (by omega : 0 < 2 * w - 1) h₀ h₁ hs)
    filter_upwards [eventually_ge_atTop (m + w)] with n hn
    exact iff_of_false (fun ⟨Q⟩ =>
      (not_lt_of_ge (chains_le hw Q)) (hm (n + 1 - w) (by omega))) h
  filter_upwards [eventually_ge_atTop w] with n hn
  exact iff_of_false (fun ⟨Q⟩ => h₁ ((edge_le_half hw hn Q).trans_lt (by norm_num))) h

end HazardLoss.Line
