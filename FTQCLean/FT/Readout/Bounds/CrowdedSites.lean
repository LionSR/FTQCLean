/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Schedule
import FTQCLean.Stabilizer.CheckCost.Layouts.StepLower

/-!
# Load tails and expansion of nearly complete lists of checks

Consider the incidence graph of a one-error syndrome assignment.
Every subset of data sites has a lower bound on total load, since
the corresponding binary labels are distinct. Apply it to the
complement to count the very busiest data qubits. Apply it to
omitted sites to prove expansion even after deleting entries.
-/

open Finset F2.WeightFloor Symp.Checks

namespace PauliReadout

variable {n r w c s d z B : ℕ} {M : Fin r → Pauli (Fin n)}

/-- Sites on which at least `d` rows have to be measured. -/
def crowded (M : Fin r → Pauli (Fin n)) (d : ℕ) :=
  univ.filter fun i => d ≤ #(rows M i)

/-- Every subset must have enough incidences for all its labels. -/
theorem local_work (hm : Separate (fun j => (M j).toSymp))
    (Y : Finset (Fin n)) (s : ℕ) :
    (3 * #Y + 1) * s ≤ 2 * ∑ i ∈ Y, #(rows M i) + saving r s := by
  let g := fun j => (M j).toSymp
  let f := fun i : Fin n => ∑ t, (s - hammingNorm (columns g (i, t)))
  have hs : (∑ i ∈ Y, f i) + s ≤ saving r s := by
    have he := hm.deficit s
    rw [Fintype.sum_prod_type, Fintype.card_fin] at he
    exact (Nat.add_le_add_right (sum_le_univ_sum_of_nonneg (s := Y)
      (fun i => Nat.zero_le (f i))) _).trans he
  have hu (i : Fin n) : 3 * s ≤ 2 * #(rows M i) + f i := by
    change _ ≤ 2 * Symp.Checks.siteLoad g i + _
    rw [← local_weight]
    unfold f
    rw [← sum_add_distrib, show 3 * s = ∑ _t : Fin 3, s by simp]
    exact sum_le_sum fun _ _ => by omega
  have hh := sum_le_sum (s := Y) fun i _ => hu i
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at hh
  linarith

/-- A numerical certificate for the upper tail. The auxiliary
integer `s` is a freely chosen binary weight threshold. -/
def TailCap (n r w d s z : ℕ) : Prop :=
  3 * s < 2 * d ∧
    2 * (r * w) + saving r s ≤ (3 * n + 1) * s + (2 * d - 3 * s) * z

theorem TailCap.bound (h : TailCap n r w d s z)
    (hm : Separate (fun j => (M j).toSymp)) (hw : ∀ j, (M j).weight = w) :
    #(crowded M d) ≤ z := by
  let Y := crowded M d
  have hl := local_work hm Yᶜ s
  have he : ∑ i ∈ Y, #(rows M i) + ∑ i ∈ Yᶜ, #(rows M i) = r * w := by
    rw [sum_add_sum_compl, ← sum_rows]
    simp [hw]
  have hd : #Y * d ≤ ∑ i ∈ Y, #(rows M i) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hi => (mem_filter.mp hi).2
  have hc := card_add_card_compl Y
  rw [Fintype.card_fin] at hc
  obtain ⟨hp, hh⟩ := h
  have ht := Nat.sub_add_cancel hp.le
  change #Y ≤ z
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp)
  linarith only [hl, he, hd, hh, congrArg (· * s) hc, congrArg (· * #Y) ht]

/-- Uniform expansion test when at most `B` entries per row
are missing. Up to `r-4` rows, any one row suffices. Larger
subfamilies omit at most three rows. Their unseen sites would
violate the local work bound. -/
structure Broad (n r w c B s : ℕ) : Prop where
  total : r * c ≤ n
  single : (r - 4) * c + B ≤ w
  slope : 6 < 3 * s
  union : let y := n - r * c
          2 * (r * B + 3 * y) + saving r s ≤ (3 * y + 1) * s

/-- Minimum incidence count on any set of missing sites. -/
private theorem unseen {V : Fin r → Finset (Fin n)} (J : Finset (Fin r))
    (hJ : #(Jᶜ) ≤ 3) (hv : ∀ j, #((M j).support \ V j) ≤ B) :
    ∑ i ∈ (J.biUnion V)ᶜ, #(rows M i) ≤ r * B + 3 * #(J.biUnion V)ᶜ := by
  let Y := (J.biUnion V)ᶜ
  let f := fun j => #(Y.filter fun i => i ∈ (M j).support)
  have hh : ∑ i ∈ Y, #(rows M i) = ∑ j, f j := by
    simp only [rows, f, card_filter]
    rw [sum_comm]
  have h₁ (j : Fin r) (hj : j ∈ J) : f j ≤ B := by
    refine le_trans (card_le_card ?_) (hv j)
    intro i hi
    obtain ⟨hi, hs⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hs, fun he => mem_compl.mp hi (mem_biUnion.mpr ⟨j, hj, he⟩)⟩
  rw [hh, ← sum_add_sum_compl J]
  refine Nat.add_le_add ?_ ?_
  · have := card_le_univ J
    rw [Fintype.card_fin] at this
    simpa only [smul_eq_mul] using (sum_le_card_nsmul J f B h₁).trans (Nat.mul_le_mul_right B this)
  exact (sum_le_card_nsmul _ f #Y (fun _ _ => card_filter_le _ _)).trans
    (Nat.mul_le_mul_right _ hJ)

/-- Every row subfamily can be assigned disjoint quotas even
when an arbitrary `B` sites have been deleted from each row. -/
theorem Broad.hall (h : Broad n r w c B s)
    (hm : Separate (fun j => (M j).toSymp)) (hw : ∀ j, (M j).weight = w)
    {V : Fin r → Finset (Fin n)} (hv : ∀ j, #((M j).support \ V j) ≤ B)
    (J : Finset (Fin r)) : #J * c ≤ #(J.biUnion V) := by
  rcases J.eq_empty_or_nonempty with he | ⟨j, hj⟩
  · simp [he]
  by_cases ht : #J ≤ r - 4
  · have hh := (Nat.add_le_add_right (Nat.mul_le_mul_right c ht) B).trans h.single
    have hu := card_le_card_sdiff_add_card (s := (M j).support) (t := V j)
    rw [← GenPauli.weight_eq_card_support, hw] at hu
    have := hv j
    exact le_trans (by omega : #J * c ≤ #(V j)) (card_le_card (subset_biUnion_of_mem V hj))
  have hj' : #Jᶜ ≤ 3 := by rw [card_compl, Fintype.card_fin]; omega
  have hu := unseen J hj' hv
  have hh := local_work hm (J.biUnion V)ᶜ s
  have hl := h.union
  dsimp only at hl
  by_contra! he
  have hcard := card_add_card_compl (J.biUnion V)
  have hj'' := card_le_univ J
  rw [Fintype.card_fin] at hcard hj''
  have := Nat.mul_le_mul_right c hj''
  have hy : n - r * c < #(J.biUnion V)ᶜ := by
    have := h.total
    omega
  nlinarith only [hu, hh, hl, h.slope, hy]

end PauliReadout
