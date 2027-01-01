/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.FaultWeightMarginal
import FTQCLean.FT.Noise.Models.ForcedFaults

/-!
# Thinning independent fault paths

Keeping each fault at `i` independently with probability `v i` multiplies its rate by `v i`.
For a normalized increasing supermodular function of the fault set, thinning with retention
rates at most `t` multiplies the expectation by at most `t`. This gives a finite coupling
proof of the rank comparison used in erasure converses.
-/

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem faultWeight_inter (v : α → ℝ) (U E : Finset α) :
    ∑ V : Finset α, faultWeight v V * (if U ∩ V = E then 1 else 0) =
      faultWeight (fun i => if i ∈ U then v i else 0) E := by
  let h : α → Bool → ℝ := fun i b => (if b then v i else 1 - v i) *
    if (i ∈ U ∧ b = true ↔ i ∈ E) then 1 else 0
  have hV (V : Finset α) : faultWeight v V * (if U ∩ V = E then 1 else 0) =
      ∏ i, h i (decide (i ∈ V)) := by
    simp only [h, prod_mul_distrib, decide_eq_true_eq, faultWeight_eq_prod]
    congr 1
    · split_ifs with he
      · subst E
        simp
      · obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.ext he)
        exact (prod_eq_zero (mem_univ i) (by simpa only [mem_inter] using
          (ite_eq_right hi : (if i ∈ U ∩ V ↔ i ∈ E then (1 : ℝ) else 0) = 0))).symm
  simp_rw [hV]
  rw [sum_prod_mem, faultWeight_eq_prod]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ U <;> by_cases hj : i ∈ E <;> simp [h, hi, hj]

/-- Intersecting two independent random sets multiplies their inclusion rates. -/
theorem sum_faultWeight_inter (u v : α → ℝ) (f : Finset α → ℝ) :
    ∑ U, faultWeight u U * ∑ V, faultWeight v V * f (U ∩ V) =
      ∑ E, faultWeight (fun i => u i * v i) E * f E := by
  have hin (U : Finset α) : ∑ V, faultWeight v V * f (U ∩ V) =
      ∑ E, faultWeight (fun i => if i ∈ U then v i else 0) E * f E := by
    simp_rw [← faultWeight_inter, sum_mul]
    rw [sum_comm (s := univ) (t := univ) (f := fun E V =>
      faultWeight v V * (if U ∩ V = E then 1 else 0) * f E)]
    simp
  simp_rw [hin, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun E _ => ?_
  rw [← sum_mul]
  congr 1
  let h : α → Bool → ℝ := fun i b => (if b then u i else 1 - u i) *
    (if i ∈ E then (if b then v i else 0) else 1 - (if b then v i else 0))
  have hU (U : Finset α) : faultWeight u U *
      faultWeight (fun i => if i ∈ U then v i else 0) E = ∏ i, h i (decide (i ∈ U)) := by
    rw [faultWeight_eq_prod, faultWeight_eq_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ U <;> simp [h, hi]
  simp_rw [hU]
  rw [sum_prod_mem, faultWeight_eq_prod]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ E <;> simp [h, hi]
  ring

omit [Fintype α] in
/-- A supermodular function of a random subset lies below the chord
from the empty set to U. Only an upper bound on each inclusion mass is
needed. The weights need neither independence nor normalization. -/
theorem sum_inter_supermodular_le {Ω : Type*} [Fintype Ω] {f : Finset α → ℝ}
    (hm : Monotone f) (hs : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B))
    (A : Ω → Finset α) {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) {t : ℝ}
    (U : Finset α) (ht : ∀ i ∈ U, (∑ x with i ∈ A x, w x) ≤ t) :
    ∑ x, w x * f (U ∩ A x) ≤ ((∑ x, w x) - t) * f ∅ + t * f U := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [empty_inter, ← sum_mul]
    exact le_of_eq (by ring)
  | @insert i U hi ih =>
    let d := f (insert i U) - f U
    have hd : 0 ≤ d := sub_nonneg.mpr (hm (subset_insert i U))
    have hstep (V : Finset α) :
        f (insert i U ∩ V) ≤ f (U ∩ V) + (if i ∈ V then d else 0) := by
      by_cases hv : i ∈ V
      · have hu : (insert i U ∩ V) ∪ U = insert i U := by
          ext a
          by_cases ha : a = i <;> simp [ha, hv]
        have hk : (insert i U ∩ V) ∩ U = U ∩ V := by
          ext a
          simp only [mem_inter, mem_insert]
          tauto
        have h := hs (insert i U ∩ V) U
        rw [hu, hk] at h
        rw [ite_eq_left hv]
        unfold d
        linarith
      · have h : insert i U ∩ V = U ∩ V := by
          ext a
          by_cases ha : a = i <;> simp [ha, hv]
        simp [h, hv]
    calc
      _ ≤ ∑ x, w x * (f (U ∩ A x) + if i ∈ A x then d else 0) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep (A x)) (hw x)
      _ = (∑ x, w x * f (U ∩ A x)) + (∑ x with i ∈ A x, w x) * d := by
        simp_rw [mul_add, mul_ite, mul_zero, sum_add_distrib, ← sum_filter, ← sum_mul]
      _ ≤ ((∑ x, w x) - t) * f ∅ + t * f U + t * d :=
        add_le_add (ih fun j hj => ht j (mem_insert_of_mem hj))
          (mul_le_mul_of_nonneg_right (ht i (mem_insert_self _ _)) hd)
      _ = ((∑ x, w x) - t) * f ∅ + t * f (insert i U) := by unfold d; ring

/-- A random subset of a fixed set `U` contributes at most the chord between the empty
and full values when every inclusion rate is at most `t`. -/
theorem sum_faultWeight_inter_supermodular_le {f : Finset α → ℝ} (hm : Monotone f)
    (hs : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B))
    {v : α → ℝ} (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1)
    {t : ℝ} (U : Finset α) (ht : ∀ i ∈ U, v i ≤ t) :
    ∑ V, faultWeight v V * f (U ∩ V) ≤ (1 - t) * f ∅ + t * f U := by
  have h (i : α) : ∑ V : Finset α with i ∈ V, faultWeight v V = v i := by
    simpa only [singleton_subset_iff, prod_singleton] using sum_faultWeight_superset v {i}
  simpa only [sum_faultWeight, id] using
    sum_inter_supermodular_le hm hs id (faultWeight_nonneg hv hv') U
      (t := t) (fun i hi => (h i).trans_le (ht i hi))

/-- **Supermodular thinning inequality.** The random sets are independent across locations.
The function may have arbitrary positive complementarities between locations. -/
theorem sum_faultWeight_mul_supermodular_le {f : Finset α → ℝ} (hz : f ∅ = 0)
    (hm : Monotone f) (hs : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B))
    {u v : α → ℝ} (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1) {t : ℝ} (ht : ∀ i, v i ≤ t) :
    ∑ E, faultWeight (fun i => u i * v i) E * f E ≤ t * ∑ E, faultWeight u E * f E := by
  rw [← sum_faultWeight_inter, mul_sum]
  refine sum_le_sum fun U _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (faultWeight_nonneg hu hu' U)
  simpa only [hz, mul_zero, zero_add] using
    sum_faultWeight_inter_supermodular_le hm hs hv hv' U (fun i _ => ht i)

/-- Complementing every location replaces the rates by their complements. -/
theorem sum_faultWeight_compl (p : α → ℝ) (f : Finset α → ℝ) :
    ∑ E, faultWeight p E * f Eᶜ = ∑ E, faultWeight (fun i => 1 - p i) E * f E := by
  refine sum_bij' (fun E _ => Eᶜ) (fun E _ => Eᶜ) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  intro E _
  simp [faultWeight, mul_comm]

/-- **Complement comparison.** If every location fails with probability at most `p ≤ 1/2`,
the expected value on the fault set is at most `p / (1 - p)` times the expected value on
the surviving set. The sites may have different rates. -/
theorem sum_faultWeight_supermodular_le_compl {f : Finset α → ℝ} (hz : f ∅ = 0)
    (hm : Monotone f) (hs : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B))
    {r : α → ℝ} (hr : ∀ i, 0 ≤ r i) {p : ℝ} (hp : p ≤ 1 / 2) (hr' : ∀ i, r i ≤ p) :
    ∑ E, faultWeight r E * f E ≤ p / (1 - p) * ∑ E, faultWeight r E * f Eᶜ := by
  let u (i : α) := 1 - r i
  let v (i : α) := r i / (1 - r i)
  have h (i : α) : 0 < 1 - r i := by linarith [hr' i]
  have huv : (fun i => u i * v i) = r := by
    funext i
    exact mul_div_cancel₀ _ (h i).ne'
  have ht (i : α) : v i ≤ p / (1 - p) := by
    apply (div_le_div_iff₀ (h i) (by linarith : 0 < 1 - p)).2
    linarith [hr' i]
  rw [sum_faultWeight_compl]
  have hb := sum_faultWeight_mul_supermodular_le hz hm hs (u := u) (v := v)
    (fun i => (h i).le) (fun i => sub_le_self _ (hr i))
    (fun i => div_nonneg (hr i) (h i).le)
    (fun i => (div_le_one (h i)).2 (by linarith [hr' i])) ht
  rwa [huv] at hb
