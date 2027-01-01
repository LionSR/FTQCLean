/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.Thinning

/-!
# Expected excess over a fixed threshold

Write `B(d,a,z) = E[(X-a)₊]` for `X` binomial with parameters `d,z`. This profile is
convex as a function of the number of trials. Its slopes lie in `[0,z]`. The estimates
below allow heterogeneous independent trials with success probabilities at least `z`.
-/

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Coupling by thinning gives stochastic comparison for increasing functions. -/
theorem sum_faultWeight_mono {f : Finset α → ℝ} (hm : Monotone f)
    {r u : α → ℝ} (hr : ∀ i, 0 ≤ r i) (hru : ∀ i, r i ≤ u i) (hu : ∀ i, u i ≤ 1) :
    ∑ V, faultWeight r V * f V ≤ ∑ V, faultWeight u V * f V := by
  let v (i : α) := r i / u i
  have hu₀ (i : α) : 0 ≤ u i := (hr i).trans (hru i)
  have hv (i : α) : 0 ≤ v i := div_nonneg (hr i) (hu₀ i)
  have hv' (i : α) : v i ≤ 1 := by
    rcases (hu₀ i).eq_or_lt with h | h
    · simp [v, ← h]
    · exact (div_le_one h).2 (hru i)
  have he : (fun i => u i * v i) = r := by
    funext i
    rcases (hu₀ i).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact (hru i |>.trans_eq h.symm).antisymm (hr i) |>.symm
    · exact mul_div_cancel₀ _ h.ne'
  rw [← he, ← sum_faultWeight_inter]
  refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_ (faultWeight_nonneg hu₀ hu U)
  calc
    _ ≤ ∑ V, faultWeight v V * f U := sum_le_sum fun V _ =>
      mul_le_mul_of_nonneg_left (hm inter_subset_left) (faultWeight_nonneg hv hv' V)
    _ = f U := by rw [← sum_mul, sum_faultWeight, one_mul]

/-- Expected number of successes beyond the first `a`, in `d` independent trials of rate
`z`. Subtraction inside the cast is truncated. -/
noncomputable def binomialExcess (d a : ℕ) (z : ℝ) : ℝ :=
  ∑ V : Finset (Fin d), faultWeight (fun _ => z) V * ((V.card - a : ℕ) : ℝ)

namespace binomialExcess

/-- A single sum of `d+1` terms suffices to evaluate the profile. -/
theorem eq_sum (d a : ℕ) (z : ℝ) :
    binomialExcess d a z = ∑ k ∈ range (d + 1),
      d.choose k * (z ^ k * (1 - z) ^ (d - k) * ((k - a : ℕ) : ℝ)) := by
  have hm (V : Finset (Fin d)) (_ : V ∈ univ) : V.card ∈ range (d + 1) :=
    mem_range.2 (Nat.lt_succ_of_le (by simpa using V.card_le_univ))
  rw [binomialExcess, ← sum_fiberwise_of_maps_to (g := Finset.card) hm]
  refine sum_congr rfl fun k _ => ?_
  have hh : (univ.filter fun V : Finset (Fin d) => V.card = k) = powersetCard k univ := by
    ext
    simp
  rw [hh]
  calc
    _ = ∑ _V ∈ powersetCard k (univ : Finset (Fin d)),
        (z ^ k * (1 - z) ^ (d - k) * ((k - a : ℕ) : ℝ)) := by
      refine sum_congr rfl fun V hV => ?_
      rw [faultWeight_eq_pow, (mem_powersetCard.1 hV).2, Fintype.card_fin]
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]

private theorem subset_marginal (A : Finset α) (a : ℕ) (u : α → ℝ) :
    ∑ V, faultWeight u V * (((A ∩ V).card - a : ℕ) : ℝ) =
      ∑ V, faultWeight (fun i => u (A.equivFin.symm i)) V * ((V.card - a : ℕ) : ℝ) := by
  let e : Fin A.card ↪ α := (A.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  have hc (V : Finset α) : (univ.filter fun i => e i ∈ V).card = (A ∩ V).card := by
    rw [← card_map e]
    congr 1
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_inter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(A.equivFin.symm j).property, hj⟩
    · rintro ⟨hi, hv⟩
      exact ⟨A.equivFin ⟨i, hi⟩, by simpa [e], by simp [e]⟩
  have h := sum_faultWeight_comp e u (fun V => ((V.card - a : ℕ) : ℝ))
  simp_rw [hc] at h
  exact h

/-- Restricting to a fixed set of independent trials gives the profile at its size. -/
theorem eq_subset (A : Finset α) (a : ℕ) (z : ℝ) :
    binomialExcess A.card a z =
      ∑ V, faultWeight (fun _ => z) V * (((A ∩ V).card - a : ℕ) : ℝ) :=
  (subset_marginal A a (fun _ => z)).symm

/-- Independent trials with rates at least `z` on `A` have at least this expected excess. -/
theorem le_of_rates (A : Finset α) (a : ℕ) {z : ℝ} (hz : 0 ≤ z)
    {u : α → ℝ} (hu' : ∀ i, u i ≤ 1) (h : ∀ i ∈ A, z ≤ u i) :
    binomialExcess A.card a z ≤
      ∑ V, faultWeight u V * (((A ∩ V).card - a : ℕ) : ℝ) := by
  rw [subset_marginal]
  exact sum_faultWeight_mono (fun _ _ h => Nat.cast_le.2 (Nat.sub_le_sub_right
    (card_le_card h) _)) (fun _ => hz) (fun i => h _ (A.equivFin.symm i).property)
    (fun i => hu' (A.equivFin.symm i))

/-- The expected increment supplied by one more trial. -/
noncomputable def slope (k a : ℕ) (z : ℝ) : ℝ :=
  binomialExcess (k + 1) a z - binomialExcess k a z

private theorem slope_eq (A : Finset α) {i : α} (hi : i ∉ A) (a : ℕ) (z : ℝ) :
    slope A.card a z = ∑ V, faultWeight (fun _ => z) V *
      (if i ∈ V ∧ a ≤ (A ∩ V).card then 1 else 0) := by
  rw [slope, ← card_insert_of_notMem hi, eq_subset, eq_subset, ← sum_sub_distrib]
  refine sum_congr rfl fun V _ => ?_
  rw [← mul_sub]
  congr 1
  by_cases hv : i ∈ V
  · have hi' : i ∉ A ∩ V := fun h => hi (mem_inter.1 h).1
    have he : insert i A ∩ V = insert i (A ∩ V) := by
      ext j
      by_cases h : j = i <;> simp [h, hv]
    rw [he, card_insert_of_notMem hi']
    by_cases h : a ≤ (A ∩ V).card
    · rw [ite_eq_left ⟨hv, h⟩, show (A ∩ V).card + 1 - a = (A ∩ V).card - a + 1 by omega,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    · rw [ite_eq_right (fun h' => h h'.2), Nat.sub_eq_zero_of_le (by omega),
        Nat.sub_eq_zero_of_le (by omega)]
      simp
  · have he : insert i A ∩ V = A ∩ V := by
      ext j
      by_cases h : j = i <;> simp [h, hv]
    simp [he, hv]

variable {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)

include hz hz' in
/-- A new trial can increase the excess only if it succeeds. -/
theorem slope_mem (k a : ℕ) : 0 ≤ slope k a z ∧ slope k a z ≤ z := by
  let i : Fin (k + 1) := 0
  let A := (univ : Finset (Fin (k + 1))).erase i
  have ha : A.card = k := by simp [A]
  have h := slope_eq A (i := i) (by simp [A]) a z
  rw [ha] at h
  rw [h]
  have hp := faultWeight_nonneg (p := fun _ : Fin (k + 1) => z) (fun _ => hz) (fun _ => hz')
  constructor
  · exact sum_nonneg fun V _ => mul_nonneg (hp V) (by split <;> simp)
  · calc
      _ ≤ ∑ V : Finset (Fin (k + 1)), faultWeight (fun _ => z) V *
          (if i ∈ V then 1 else 0) := by
        refine sum_le_sum fun V _ => mul_le_mul_of_nonneg_left ?_ (hp V)
        by_cases hv : i ∈ V <;> simp [hv]
        split <;> simp
      _ = z := by
        simp_rw [mul_ite, mul_one, mul_zero, ← sum_filter]
        simpa only [singleton_subset_iff, prod_singleton] using
          sum_faultWeight_superset (fun _ => z) {i}

include hz hz' in
/-- Reducing the rank threshold by u dominates giving the count u more
trials, since at most u of the additional trials can succeed. -/
theorem shift_le {a b u : ℕ} (h : b + u ≤ a) (d : ℕ) :
    binomialExcess (d + u) a z ≤ binomialExcess d b z := by
  let B := (univ : Finset (Fin (d + u)))
  have hB : B.card = d + u := by simp [B]
  obtain ⟨A, hA, ha⟩ := exists_subset_card_eq (show d ≤ B.card by omega)
  have hu : (B \ A).card = u := by
    have := card_sdiff_add_card_eq_card hA
    omega
  refine (show binomialExcess (d + u) a z = binomialExcess B.card a z by rw [hB]).le.trans ?_
  refine le_trans ?_ (show binomialExcess A.card b z = binomialExcess d b z by rw [ha]).le
  rw [eq_subset, eq_subset]
  refine sum_le_sum fun V _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_)
    (faultWeight_nonneg (fun _ => hz) (fun _ => hz') V)
  have hs : B ∩ V ⊆ (A ∩ V) ∪ (B \ A) := by
    intro i hi
    by_cases hi' : i ∈ A
    · exact mem_union_left _ (mem_inter.2 ⟨hi', (mem_inter.1 hi).2⟩)
    exact mem_union_right _ (mem_sdiff.2 ⟨(mem_inter.1 hi).1, hi'⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  omega

include hz hz' in
/-- **Discrete convexity.** The marginal value increases with the number of trials. -/
theorem slope_mono (a : ℕ) : Monotone fun k => slope k a z := by
  apply monotone_nat_of_le_succ
  intro k
  let i : Fin (k + 2) := 0
  let B := (univ : Finset (Fin (k + 2))).erase i
  have hb : B.card = k + 1 := by simp [B]
  obtain ⟨A, hab, ha⟩ := exists_subset_card_eq (show k ≤ B.card by omega)
  have hi : i ∉ B := by simp [B]
  have h₁ := slope_eq A (i := i) (fun h => hi (hab h)) a z
  have h₂ := slope_eq B hi a z
  rw [ha] at h₁
  rw [hb] at h₂
  rw [h₁, h₂]
  refine sum_le_sum fun V _ => mul_le_mul_of_nonneg_left ?_
    (faultWeight_nonneg (fun _ => hz) (fun _ => hz') V)
  have hcard : (A ∩ V).card ≤ (B ∩ V).card :=
    card_le_card (inter_subset_inter hab Subset.rfl)
  by_cases h : i ∈ V ∧ a ≤ (A ∩ V).card
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.trans hcard⟩]
  · rw [ite_eq_right h]
    split <;> simp

include hz hz' in
/-- Every forward difference gives a supporting line valid at all integer degrees. -/
theorem tangent (k d a : ℕ) :
    binomialExcess k a z + slope k a z * ((d : ℝ) - k) ≤ binomialExcess d a z := by
  rcases le_total k d with h | h
  · induction d, h using Nat.le_induction with
    | base => simp
    | succ d h ih =>
      have h' : slope k a z ≤ binomialExcess (d + 1) a z - binomialExcess d a z :=
        slope_mono hz hz' a h
      rw [Nat.cast_succ]
      linarith
  · induction k, h using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      have h' := mul_le_mul_of_nonpos_right
        (show slope k a z ≤ slope (k + 1) a z from slope_mono hz hz' a k.le_succ)
        (sub_nonpos.2 (Nat.cast_le.2 h : (d : ℝ) ≤ k))
      rw [Nat.cast_succ]
      have hs : slope k a z = binomialExcess (k + 1) a z - binomialExcess k a z := rfl
      have hm : slope k a z ≤ slope (k + 1) a z := slope_mono hz hz' a k.le_succ
      linarith

theorem eq_zero_of_le {d a : ℕ} (h : d ≤ a) (z : ℝ) : binomialExcess d a z = 0 := by
  apply sum_eq_zero
  intro V _
  have hl : V.card ≤ d := by simpa using V.card_le_univ
  simp [Nat.sub_eq_zero_of_le (hl.trans h)]

@[simp] theorem threshold (a : ℕ) (z : ℝ) : binomialExcess a a z = 0 :=
  eq_zero_of_le le_rfl z

@[simp] theorem slope_threshold (a : ℕ) (z : ℝ) : slope a a z = z ^ (a + 1) := by
  rw [slope, threshold, sub_zero, binomialExcess, sum_eq_single_of_mem univ (mem_univ _)]
  · simp [faultWeight_eq_pow]
  · intro V _ hv
    have h₁ := card_lt_card (ssubset_univ_iff.2 hv)
    have h₂ : V.card ≤ a := by simpa only [card_univ, Fintype.card_fin, Nat.lt_succ_iff] using h₁
    simp [Nat.sub_eq_zero_of_le h₂]

end binomialExcess
