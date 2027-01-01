/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.MaskContraction

/-!
# The cost of preserving noncommuting pairs with small failure probability

There are two cases on an information set of the X projection.
A large set loses many dimensions in expectation. On a small set,
simultaneously hitting a few designated sites drops the pair count
below the target. Both losses can be charged to the same moment.
-/

open Real Finset Module KrausFamily

namespace Symp

variable {A : Type} [Fintype A] [DecidableEq A] {p b : ℝ}

local notation "Space" => Submodule F2 (Symp A F2)

/-- Moment for hits on `S`, restricted to masks hitting all of `H`. -/
private theorem forced (p b : ℝ) {H S : Finset A} (hs : H ⊆ S) :
    (∑ j : A → F2, if ∀ i ∈ H, j i ≠ 0 then
      phaseLaw (fun _ => p) j / b ^ (S.filter fun i => j i ≠ 0).card else 0) =
        (1 - p + p / b) ^ (S.card - H.card) * (p / b) ^ H.card := by
  let f := fun i (x : F2) =>
    if x = 0 then (if i ∈ H then 0 else 1 - p) else (if i ∈ S then p / b else p)
  have h (i : A) : ∑ x : F2, f i x =
      if i ∈ S then (if i ∈ H then p / b else 1 - p + p / b) else 1 := by
    rw [show (∑ x : F2, f i x) = f i 0 + f i 1 from Fin.sum_univ_two _]
    by_cases hi : i ∈ S
    · by_cases hj : i ∈ H <;> simp [f, hi, hj]
    simp [f, hi, mt (@hs i) hi]
  have ht (j : A → F2) :
      (if ∀ i ∈ H, j i ≠ 0 then
        phaseLaw (fun _ => p) j / b ^ (S.filter fun i => j i ≠ 0).card else 0) =
        ∏ i, f i (j i) := by
    split
    next hj =>
      have hd : b ^ (S.filter fun i => j i ≠ 0).card =
          ∏ i, if i ∈ S then (if j i ≠ 0 then b else 1) else 1 := by
        rw [← prod_filter, filter_mem_eq_inter, univ_inter, ← prod_filter, prod_const]
      rw [hd, phaseLaw, ← prod_div_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : j i = 0
      · have he : i ∉ H := fun hm => hj i hm hi
        simp [f, hi, he]
      by_cases he : i ∈ S <;> simp [f, hi, he]
    next hj =>
      push Not at hj
      obtain ⟨i, hi, he⟩ := hj
      exact (prod_eq_zero (mem_univ i) (by simp [f, hi, he])).symm
  simp_rw [ht]
  rw [← Fintype.prod_sum]
  simp_rw [h]
  rw [← prod_filter, filter_mem_eq_inter, univ_inter, ← prod_sdiff hs]
  congr 1
  · rw [prod_ite_of_false (fun i hi => (mem_sdiff.mp hi).2), prod_const,
      card_sdiff_of_subset hs]
  rw [prod_ite_of_true (fun _ hi => hi), prod_const]

/-- Cost from `g` demanded pairs and a margin of `h` independent hit sites. -/
noncomputable def maskCost (p b : ℝ) (g h : ℕ) : ℝ :=
  let u := p * (1 - 1 / b)
  g * u + min (h * u) ((p / b) ^ h)

private theorem truncated (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 1 ≤ b)
    {g : ℕ} (hg : 0 < g) (h : ℕ) (S : Finset A) :
    (∑ j : A → F2, if g ≤ (S.filter fun i => j i = 0).card then
      phaseLaw (fun _ => p) j / b ^ (S.filter fun i => j i ≠ 0).card else 0) ≤
        exp (-maskCost p b g h) := by
  have hb' := zero_lt_one.trans_le hb
  let d := 1 - p + p / b
  let u := p * (1 - 1 / b)
  have hd : 0 ≤ d := add_nonneg (by linarith) (by positivity)
  have hd' : d ≤ 1 := by unfold d; linarith only [div_le_self hp hb]
  have hu : 0 ≤ u := mul_nonneg hp (sub_nonneg.mpr (div_le_self zero_le_one hb))
  have he (r : ℕ) : d ^ r ≤ exp (-(r * u)) := by
    rw [← mul_neg, exp_natCast_mul]
    refine pow_le_pow_left₀ hd (le_trans (le_of_eq ?_) (add_one_le_exp (-u))) _
    unfold d u
    ring
  let w := fun j : A → F2 => phaseLaw (fun _ => p) j / b ^ (S.filter fun i => j i ≠ 0).card
  have hw (j) : 0 ≤ w j := div_nonneg
    (phaseLaw_nonneg (fun _ => hp) (fun _ => hp') j) (by positivity)
  have ht : ∑ j, w j = d ^ S.card := by
    simpa only [w, d, notMem_empty, false_implies, implies_true, ↓reduceIte, card_empty,
      Nat.sub_zero, pow_zero, mul_one] using forced p b (empty_subset S)
  rcases le_or_gt (g + h) S.card with hh | hh
  · refine le_trans (b := ∑ j, w j) (sum_le_sum fun j _ => ?_) ?_
    · split
      · exact le_rfl
      exact hw j
    rw [ht]
    refine (pow_le_pow_of_le_one hd hd' hh).trans ((he _).trans (exp_le_exp.mpr ?_))
    rw [Nat.cast_add, add_mul]
    exact neg_le_neg (add_le_add le_rfl (min_le_left _ _))
  by_cases hr : g ≤ S.card
  · obtain ⟨H, hH, hcard⟩ := exists_subset_card_eq (show S.card + 1 - g ≤ S.card by omega)
    let bad := fun j : A → F2 => if ∀ i ∈ H, j i ≠ 0 then w j else 0
    refine le_trans (b := ∑ j, (w j - bad j)) (sum_le_sum fun j _ => ?_) ?_
    · by_cases hj : ∀ i ∈ H, j i ≠ 0
      · have hc := card_le_card (show H ⊆ S.filter fun i => ¬j i = 0 from
          fun i hi => mem_filter.mpr ⟨hH hi, hj i hi⟩)
        have hs := card_filter_add_card_filter_not (s := S) (fun i => j i = 0)
        have hm : ¬g ≤ (S.filter fun i => j i = 0).card := by omega
        rw [show bad j = w j from ite_eq_left hj, ite_eq_right hm, sub_self]
      rw [show bad j = 0 from ite_eq_right hj, sub_zero]
      split
      · exact le_rfl
      exact hw j
    rw [sum_sub_distrib, ht, show ∑ j, bad j = d ^ (S.card - H.card) * (p / b) ^ H.card
      from forced p b hH]
    have hq := (div_le_self hp hb).trans hp'
    have hz := mul_le_mul (pow_le_pow_of_le_one hd hd' (Nat.sub_le S.card H.card))
      (pow_le_pow_of_le_one (by positivity) hq (show H.card ≤ h by omega))
      (by positivity) (pow_nonneg hd _)
    refine (sub_le_sub_left hz _).trans ?_
    rw [← mul_one (d ^ S.card), mul_assoc, one_mul, ← mul_sub]
    refine (mul_le_mul ((pow_le_pow_of_le_one hd hd' hr).trans (he g))
      (show 1 - (p / b) ^ h ≤ exp (-((p / b) ^ h)) by
        linarith only [add_one_le_exp (-((p / b) ^ h))])
      (sub_nonneg.mpr (pow_le_one₀ (by positivity) hq)) (exp_pos _).le).trans ?_
    rw [← exp_add, ← neg_add]
    exact exp_le_exp.mpr (neg_le_neg (add_le_add le_rfl (min_le_right _ _)))
  refine (le_of_eq (sum_eq_zero fun j _ => ?_)).trans (exp_pos _).le
  exact ite_eq_right fun hh => hr (hh.trans (card_filter_le _ _))

/-- **Rare complete losses.** With `p` the probability of a complete
dephasing, the exponent includes a cost from the chance that all
the requisite information is hit. No assumption on the geometry of
the surviving space is necessary. -/
theorem mask_survival (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 1 ≤ b)
    {g : ℕ} (hg : 0 < g) (h : ℕ) (V : Space) :
    ∑ j, phaseLaw (fun _ => p) j * pairWeight b g (dephase j V) ≤
      exp (-maskCost p b g h) * pairWeight b g V := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨S, hS⟩ := dephase_information V
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (truncated hp hp' hb hg h S)
    (pairWeight_nonneg hb _ _))
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hq := phaseLaw_nonneg (fun _ => hp) (fun _ => hp') j
  by_cases hj : g ≤ pairCount (dephase j V)
  · rw [ite_eq_left (hj.trans (hS j).2), pairWeight, ite_eq_left hj, pairWeight,
      ite_eq_left (hj.trans (pairCount_mono (dephase_le j V))), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (hS j).1) hq
  rw [pairWeight, ite_eq_right hj, mul_zero]
  exact mul_nonneg (ite_nonneg (by positivity) le_rfl) (pairWeight_nonneg hb _ _)

end Symp
