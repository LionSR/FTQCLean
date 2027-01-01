/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.Thinning

/-!
# Supermodular comparison for events with shared locations

Given sets of locations `D i`, keep row `i` if all locations in `D i` are fault-free.
For any increasing supermodular score of the surviving rows, replacing every shared
fault flag by independent copies can only decrease the mean. The comparison preserves
the individual row probabilities. In particular, the expected excess of the number of
survivors over a fixed threshold is bounded below by the independent model.
-/

open Finset

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Split a product expectation according to one Bernoulli coordinate. -/
theorem sum_faultWeight_split (r : β → ℝ) (j : β) (f : Finset β → ℝ) :
    ∑ E, faultWeight r E * f E =
      r j * (∑ E, faultWeight (force r {j} ∅) E * f (insert j E)) +
      (1 - r j) * ∑ E, faultWeight (force r ∅ {j}) E * f (E.erase j) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun E _ => ?_
  have h₁ := faultWeight_forced r (show Disjoint ({j} : Finset β) ∅ by simp) E
  have h₀ := faultWeight_forced r (show Disjoint (∅ : Finset β) {j} by simp) E
  simp only [singleton_subset_iff, prod_singleton, prod_empty, mul_one, one_mul,
    empty_subset, true_and, disjoint_singleton_left] at h₁ h₀
  rw [← mul_assoc, ← mul_assoc, ← h₁, ← h₀]
  by_cases hj : j ∈ E <;> simp [hj]

private theorem shared_flag {f : Finset α → ℝ} (hm : Monotone f)
    (hs : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B))
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (P : α → Prop) [DecidablePred P] (A : Finset α) :
    ∑ V, faultWeight (fun i => if P i then 1 - p else 1) V * f (A ∩ V) ≤
      p * f (A.filter fun i => ¬P i) + (1 - p) * f A := by
  let B := A.filter fun i => ¬P i
  let C := A.filter P
  let v (i : α) := if P i then 1 - p else 1
  have hv (i : α) : 0 ≤ v i := by unfold v; split <;> linarith
  have hv' (i : α) : v i ≤ 1 := by unfold v; split <;> linarith
  have hbc : B ∪ C = A := by
    ext i
    simp only [B, C, mem_union, mem_filter]
    tauto
  have hm' : Monotone fun V => f (B ∪ V) := fun _ _ h => hm (union_subset_union_right h)
  have hs' (U V : Finset α) :
      f (B ∪ U) + f (B ∪ V) ≤ f (B ∪ (U ∪ V)) + f (B ∪ (U ∩ V)) := by
    rw [union_union_distrib_left, union_inter_distrib_left]
    exact hs (B ∪ U) (B ∪ V)
  have h := sum_faultWeight_inter_supermodular_le hm' hs' hv hv' C
    (t := 1 - p) (fun i hi => le_of_eq (ite_eq_left (mem_filter.1 hi).2))
  simp only [union_empty, hbc, sub_sub_cancel] at h
  refine le_trans (sum_le_sum fun V _ => mul_le_mul_of_nonneg_left (hm ?_)
    (faultWeight_nonneg hv hv' V)) h
  intro i hi
  obtain ⟨ha, hv⟩ := mem_inter.1 hi
  by_cases hi : P i
  · exact mem_union_right _ (mem_inter.2 ⟨mem_filter.2 ⟨ha, hi⟩, hv⟩)
  · exact mem_union_left _ (mem_filter.2 ⟨ha, hi⟩)

private theorem sum_shared_step {f : Finset α → ℝ} (hm : Monotone f)
    (hs : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B))
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (P : α → Prop) [DecidablePred P]
    {u : α → ℝ} (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1) (A : Finset α) :
    ∑ V, faultWeight (fun i => u i * (if P i then 1 - p else 1)) V * f (A ∩ V) ≤
      p * (∑ V, faultWeight u V * f ((A.filter fun i => ¬P i) ∩ V)) +
        (1 - p) * ∑ V, faultWeight u V * f (A ∩ V) := by
  rw [← sum_faultWeight_inter u (fun i => if P i then 1 - p else 1) (fun V => f (A ∩ V)),
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun V _ => ?_
  simp only [← inter_assoc]
  rw [mul_left_comm p, mul_left_comm (1 - p), ← mul_add]
  have h : (A.filter fun i => ¬P i) ∩ V = (A ∩ V).filter fun i => ¬P i := by
    ext
    simp only [mem_inter, mem_filter]
    tauto
  rw [h]
  exact mul_le_mul_of_nonneg_left (shared_flag hm hs hp hp' P (A ∩ V))
    (faultWeight_nonneg hu hu' V)

/-- **Shared-event comparison.** The rows in `A` each require all locations in `D i` to be
fault-free. Treating those events as independent gives a lower bound for every increasing
supermodular score of the surviving rows. -/
theorem sum_faultWeight_shared_ge {f : Finset α → ℝ} (hm : Monotone f)
    (hs : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B))
    {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (D : α → Finset β) (A : Finset α) :
    ∑ V, faultWeight (fun i => ∏ j ∈ D i, (1 - r j)) V * f (A ∩ V) ≤
      ∑ E, faultWeight r E * f (A.filter fun i => Disjoint (D i) E) := by
  suffices ∀ S : Finset β, (∀ i, D i ⊆ S) →
      ∑ V, faultWeight (fun i => ∏ j ∈ D i, (1 - r j)) V * f (A ∩ V) ≤
        ∑ E, faultWeight r E * f (A.filter fun i => Disjoint (D i) E) from
    this univ (fun _ => subset_univ _)
  intro S
  induction S using Finset.induction_on generalizing D A r with
  | empty =>
    intro h
    have hD (i : α) : D i = ∅ := subset_empty.1 (h i)
    simp only [hD, prod_empty, disjoint_empty_left, filter_true, ← sum_mul,
      sum_faultWeight, one_mul]
    have h₁ : (∑ V, faultWeight (fun _ : α => 1) V * f (A ∩ V)) ≤
        ∑ V, faultWeight (fun _ : α => 1) V * f A :=
      sum_le_sum fun V _ => mul_le_mul_of_nonneg_left (hm inter_subset_left)
        (faultWeight_nonneg (fun _ => zero_le_one) (fun _ => le_rfl) V)
    rwa [← sum_mul, sum_faultWeight, one_mul] at h₁
  | @insert j S hj ih =>
    intro h
    let D' (i : α) := (D i).erase j
    let u (i : α) := ∏ k ∈ D' i, (1 - r k)
    have hu (i : α) : 0 ≤ u i := prod_nonneg fun k _ => sub_nonneg.2 (hr' k)
    have hu' (i : α) : u i ≤ 1 := prod_le_one₀ (fun k _ => sub_nonneg.2 (hr' k))
      (fun k _ => sub_le_self _ (hr k))
    have hD' (i : α) : D' i ⊆ S := by
      intro k hk
      exact (mem_insert.1 (h i (mem_erase.1 hk).2)).resolve_left (mem_erase.1 hk).1
    have huv (i : α) : ∏ k ∈ D i, (1 - r k) = u i * (if j ∈ D i then 1 - r j else 1) := by
      by_cases hi : j ∈ D i
      · rw [ite_eq_left hi]
        exact (prod_erase_mul _ _ hi).symm
      · simp [u, D', hi]
    let B := A.filter fun i => j ∉ D i
    have hforce (U Z : Finset β) (hU : U ⊆ {j}) (hZ : Z ⊆ {j}) (C : Finset α) :
        (∑ V, faultWeight u V * f (C ∩ V)) ≤
          ∑ E, faultWeight (force r U Z) E * f (C.filter fun i => Disjoint (D' i) E) := by
      have he : (fun i => ∏ k ∈ D' i, (1 - force r U Z k)) = u := by
        funext i
        refine prod_congr rfl fun k hk => ?_
        have hne := (mem_erase.1 hk).1
        have hU' : k ∉ U := fun h => hne (mem_singleton.1 (hU h))
        have hZ' : k ∉ Z := fun h => hne (mem_singleton.1 (hZ h))
        simp [force, hU', hZ']
      rw [← he]
      exact ih (r := force r U Z) (fun k => by simp only [force]; split_ifs <;> simp [hr])
        (fun k => by simp only [force]; split_ifs <;> simp [hr']) D' C hD'
    have h₁ (E : Finset β) : (A.filter fun i => Disjoint (D i) (insert j E)) =
        B.filter fun i => Disjoint (D' i) E := by
      ext i
      simp only [B, D', mem_filter, disjoint_left, mem_erase, mem_insert]
      grind
    have h₀ (E : Finset β) : (A.filter fun i => Disjoint (D i) (E.erase j)) =
        A.filter fun i => Disjoint (D' i) E := by
      ext i
      simp only [D', mem_filter, disjoint_left, mem_erase]
      grind
    simp_rw [huv]
    apply (sum_shared_step hm hs (hr j) (hr' j) (fun i => j ∈ D i) hu hu' A).trans
    rw [sum_faultWeight_split r j (fun E => f (A.filter fun i => Disjoint (D i) E))]
    simp_rw [h₁, h₀]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hforce {j} ∅ Subset.rfl (empty_subset _) B) (hr j))
      (mul_le_mul_of_nonneg_left (hforce ∅ {j} (empty_subset _) Subset.rfl A)
        (sub_nonneg.2 (hr' j)))

/-- **Exact loss classes.** Group rows with exactly the same faulty locations `D`.
The flags in `D` have to occur once, after which independent row survival on the
remaining locations gives a lower bound for an increasing supermodular score. -/
theorem sum_faultWeight_exact_inter_ge {f : Finset α → ℝ} (hz : f ∅ = 0) (hm : Monotone f)
    (hs : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B))
    {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (H : α → Finset β) (D : Finset β) :
    (∏ j ∈ D, r j) * (∑ V, faultWeight (fun i => ∏ j ∈ H i \ D, (1 - r j)) V *
      f ((univ.filter fun i => D ⊆ H i) ∩ V)) ≤
        ∑ E, faultWeight r E * f (univ.filter fun i => H i ∩ E = D) := by
  let A := univ.filter fun i => D ⊆ H i
  let G (i : α) := H i \ D
  let r' := force r D ∅
  have hr₀ (j : β) : 0 ≤ r' j := by simp only [r', force]; split_ifs <;> simp [hr]
  have hr₁ (j : β) : r' j ≤ 1 := by simp only [r', force]; split_ifs <;> simp [hr']
  have hrate (i : α) : ∏ j ∈ G i, (1 - r' j) = ∏ j ∈ H i \ D, (1 - r j) := by
    refine prod_congr rfl fun j hj => ?_
    simp [r', force, (mem_sdiff.1 hj).2]
  have h := sum_faultWeight_shared_ge hm hs hr₀ hr₁ G A
  simp_rw [hrate] at h
  refine (mul_le_mul_of_nonneg_left h (prod_nonneg fun j _ => hr j)).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun E _ => ?_
  have hE := faultWeight_forced r (show Disjoint D (∅ : Finset β) by simp) E
  simp only [disjoint_empty_left, and_true, prod_empty, mul_one] at hE
  rw [← mul_assoc, ← hE]
  split_ifs with hd
  · have ha : (A.filter fun i => Disjoint (G i) E) =
        univ.filter fun i => H i ∩ E = D := by
      ext i
      simp only [A, G, mem_filter, mem_univ, true_and, disjoint_left, mem_sdiff,
        Finset.ext_iff, mem_inter]
      grind
    rw [ha]
  · have ha : (univ.filter fun i => H i ∩ E = D) = ∅ := by
      apply filter_eq_empty_iff.2
      exact fun i _ he => hd (he ▸ inter_subset_right (s₁ := H i))
    rw [ha, hz, mul_zero, zero_mul]
