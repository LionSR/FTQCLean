/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.IndependentSampling
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
# Conditional point masses and random compatible tests

Suppose each word has probability at most a fraction `1/K` of the event
of matching that word on any compatible subset of coordinates. We bound
the probability of matching a fixed target on a random such subset.
The cost is independent of the number of coordinates.

The key is a maximal compatible subset of the *disagreements* with the
target. A random compatible sample contains this subset with probability
at least `(3D)⁻¹` per selected site. Once it does, all other disagreements
lie in the neighborhoods of observed disagreements. Weighting a word
geometrically in the number of disagreements pays for both steps.
-/

open Finset

namespace Finset.CompatibleSampling

variable {ι X : Type*} [DecidableEq ι] {D q : ℕ} {R : ι → ι → Prop}
    {N : ι → Finset ι}

private theorem exists_cover (hi : ∀ i, i ∈ N i)
    (hs : ∀ i j, j ∉ N i → R i j ∧ R j i) (F : Finset ι) :
    ∃ T ⊆ F, (T : Set ι).Pairwise R ∧ F ⊆ T.biUnion N := by
  classical
  let B := F.powerset.filter fun T : Finset ι => (T : Set ι).Pairwise R
  obtain ⟨T, ht, hmax⟩ := exists_maximal (s := B) ⟨∅, by simp [B]⟩
  obtain ⟨htf, hp⟩ := mem_filter.1 ht
  refine ⟨T, mem_powerset.1 htf, hp, ?_⟩
  intro i hif
  by_contra hn
  have hti : i ∉ T := fun h => hn (mem_biUnion.2 ⟨i, h, hi i⟩)
  apply hti
  apply hmax _ (subset_insert i T) (mem_insert_self i T)
  refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hif (mem_powerset.1 htf)), ?_⟩
  rw [coe_insert, Set.pairwise_insert]
  exact ⟨hp, fun j hj _ => (hs j i fun h => hn (mem_biUnion.2 ⟨j, hj, h⟩)).symm⟩

private noncomputable def charge (D : ℕ) (N : ι → Finset ι) (F I : Finset ι) : ℝ :=
  if F ⊆ (F ∩ I).biUnion N then (3 * (D : ℝ)) ^ (F ∩ I).card else 0

private theorem charge_nonneg (F I : Finset ι) : 0 ≤ charge D N F I := by
  unfold charge
  split <;> positivity

variable [Fintype ι] {w : Finset ι → ℝ}

private theorem expected_charge (h : CompatibleSampling univ R D w) (hd : 0 < D)
    (hi : ∀ i, i ∈ N i) (hs : ∀ i j, j ∉ N i → R i j ∧ R j i) (F : Finset ι) :
    1 ≤ ∑ I ∈ (univ : Finset ι).powerset, w I * charge D N F I := by
  obtain ⟨T, ht, hp, hcover⟩ := exists_cover hi hs F
  refine (h.hit T (subset_univ _) hp).trans ?_
  rw [mul_comm, sum_mul, sum_filter]
  refine sum_le_sum fun I _ => ?_
  split
  next hti =>
    have hle : T ⊆ F ∩ I := subset_inter ht hti
    have hc : F ⊆ (F ∩ I).biUnion N :=
      hcover.trans (biUnion_subset_biUnion_of_subset_left N hle)
    rw [charge, ite_eq_left hc]
    have hd' : 1 ≤ (D : ℝ) := by exact_mod_cast hd
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (card_le_card hle))
      (h.nonneg I)
  next => exact mul_nonneg (h.nonneg _) (charge_nonneg _ _)

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_powerset_le (hd : 0 < D) (hq : 2 ≤ q)
    (C T : Finset ι) (hc : C.card ≤ D * T.card)
    {a : ℝ} (ha : 0 ≤ a) (hq' : 3 * (D : ℝ) * q * a ≤ 1) :
    ∑ J ∈ C.powerset, (3 * (D : ℝ) * a) ^ T.card * (q * a) ^ J.card ≤ 1 := by
  have he : (1 + q * a) ^ D ≤ 2 := by
    have hle : (q : ℝ) * a ≤ ((3 * D : ℕ) : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      push_cast
      linarith
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num)
    rw [← pow_mul, Nat.mul_comm]
    exact (pow_le_pow_left₀ (by positivity) (add_le_add_right hle 1) _).trans
      ((Real.one_add_inv_natCast_pow_le_three (by positivity)).trans (by norm_num))
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 3 * (D : ℝ) * a * 2 ≤ 1 := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) ha).trans hq'
  have hpow : ∑ J ∈ C.powerset, (q * a) ^ J.card = (1 + q * a) ^ C.card := by
    simpa only [prod_const] using (prod_one_add (f := fun _ => q * a) C).symm
  rw [← Finset.mul_sum, hpow]
  have hb := pow_le_pow_right₀ (a := 1 + q * a) (le_add_of_nonneg_right (by positivity)) hc
  rw [pow_mul] at hb
  refine (mul_le_mul_of_nonneg_left (hb.trans (pow_le_pow_left₀ (by positivity) he T.card))
    (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) h1

variable [Fintype X] [DecidableEq X]

private def failures (x y : ι → X) : Finset ι := univ.filter fun i => y i ≠ x i

private theorem charge_sum_le (x z : ι → X) (I : Finset ι) (hd : 0 < D)
    (hn : ∀ i, (N i).card ≤ D) (hX : Fintype.card X ≤ q) (hq : 2 ≤ q)
    {a : ℝ} (ha : 0 ≤ a) (hq' : 3 * (D : ℝ) * q * a ≤ 1) :
    ∑ y with ∀ i ∈ I, z i = y i, charge D N (failures x y) I * a ^ hammingDist y x ≤ 1 := by
  let T := failures x z ∩ I
  let C := T.biUnion N
  let S := univ.filter fun y : ι → X => ∀ i ∈ I, z i = y i
  let W := S.filter fun y => failures x y ⊆ C
  let f (y : ι → X) := failures x y \ T
  have hT (y : ι → X) (hy : y ∈ S) : failures x y ∩ I = T := by
    ext i
    by_cases hi : i ∈ I
    · simp [T, failures, hi, (mem_filter.1 hy).2 i hi]
    · simp [T, hi]
  have hC : C.card ≤ D * T.card := by
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => hn i).trans ?_)
    rw [sum_const, smul_eq_mul, mul_comm]
  have hmap (y : ι → X) (hy : y ∈ W) : f y ∈ C.powerset :=
    mem_powerset.2 (sdiff_subset.trans (mem_filter.1 hy).2)
  refine le_trans ?_ (sum_powerset_le hd hq C T hC ha hq')
  rw [← sum_filter_of_ne (s := S) (p := fun y => failures x y ⊆ C) (fun y hy hne => by
    by_contra he
    rw [charge, hT y hy, ite_eq_right he, zero_mul] at hne
    exact hne rfl), ← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun J _ => ?_
  let Y := W.filter fun y => f y = J
  have hcard : Y.card ≤ q ^ J.card := by
    let r (y : ι → X) (j : ↥J) := y j
    have fixed (y : ι → X) (hy : y ∈ Y) (i : ι) (hi : i ∉ J) :
        y i = if i ∈ I then z i else x i := by
      obtain ⟨hy', he⟩ := mem_filter.1 hy
      split
      next h => exact ((mem_filter.1 (mem_filter.1 hy').1).2 i h).symm
      next h =>
        by_contra hne
        apply hi
        rw [← he]
        exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hne⟩, fun ht => h (mem_inter.1 ht).2⟩
    have hinj : Set.InjOn r (Y : Set (ι → X)) := by
      intro y hy u hu he
      funext i
      by_cases hi : i ∈ J
      · exact congrFun he ⟨i, hi⟩
      · exact (fixed y hy i hi).trans (fixed u hu i hi).symm
    have hh := card_le_card_of_injOn (t := univ) r (fun _ _ => mem_univ _) hinj
    rw [card_univ, Fintype.card_fun, Fintype.card_coe] at hh
    exact hh.trans (Nat.pow_le_pow_left hX _)
  calc
    _ = ∑ _y ∈ Y, (3 * (D : ℝ) * a) ^ T.card * a ^ J.card := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy', he⟩ := mem_filter.1 hy
      obtain ⟨hys, hyc⟩ := mem_filter.1 hy'
      have hsub : T ⊆ failures x y := (hT y hys).symm ▸ inter_subset_left
      have hdist : hammingDist y x = T.card + J.card := by
        change (failures x y).card = _
        rw [← he, show f y = failures x y \ T from rfl, card_sdiff_of_subset hsub,
          Nat.add_sub_of_le (card_le_card hsub)]
      rw [charge, hT y hys, ite_eq_left hyc, hdist, pow_add,
        mul_pow (3 * (D : ℝ)) a, mul_assoc]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_pow (q : ℝ), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hcard) (by positivity)) (by positivity)

variable {μ : (ι → X) → ℝ} {K : ℝ}

/-- A conditional point-mass bound on compatible observations gives a
geometric moment estimate without a factor depending on the word length.
The measure need not be normalized. -/
theorem mul_failure_moment_le (h : CompatibleSampling univ R D w) (hd : 0 < D)
    (hi : ∀ i, i ∈ N i) (hn : ∀ i, (N i).card ≤ D)
    (hs : ∀ i j, j ∉ N i → R i j ∧ R j i) (hX : Fintype.card X ≤ q) (hq : 2 ≤ q)
    (hk : 0 ≤ K) (hμ : ∀ y, 0 ≤ μ y)
    (hc : ∀ I : Finset ι, (I : Set ι).Pairwise R → ∀ y, K * μ y ≤
      ∑ z with ∀ i ∈ I, z i = y i, μ z)
    (x : ι → X) {a : ℝ} (ha : 0 ≤ a) (hq' : 3 * (D : ℝ) * q * a ≤ 1) :
    K * (∑ y, μ y * a ^ hammingDist y x) ≤ ∑ y, μ y := by
  let f (y : ι → X) (I : Finset ι) := charge D N (failures x y) I * a ^ hammingDist y x
  have hf (y : ι → X) (I : Finset ι) : 0 ≤ f y I :=
    mul_nonneg (charge_nonneg _ _) (by positivity)
  have hle (I : Finset ι) (hp : (I : Set ι).Pairwise R) :
      ∑ y, K * μ y * f y I ≤ ∑ y, μ y := by
    calc
      _ ≤ ∑ y, (∑ z with ∀ i ∈ I, z i = y i, μ z) * f y I :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hc I hp y) (hf y I)
      _ = ∑ z, μ z * (∑ y with ∀ i ∈ I, z i = y i, f y I) := by
        simp only [sum_filter, sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
        rw [sum_comm]
      _ ≤ _ := sum_le_sum fun z _ => mul_le_of_le_one_right (hμ z)
        (charge_sum_le x z I hd hn hX hq ha hq')
  calc
    _ ≤ ∑ y, (∑ I ∈ (univ : Finset ι).powerset, w I * (K * μ y * f y I)) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun y _ => ?_
      have hy := mul_le_mul_of_nonneg_left (h.expected_charge hd hi hs (failures x y))
        (mul_nonneg hk (mul_nonneg (hμ y) (pow_nonneg ha (hammingDist y x))))
      rw [mul_one, Finset.mul_sum] at hy
      exact hy.trans (sum_le_sum fun I _ => le_of_eq (by unfold f; ring))
    _ ≤ ∑ I ∈ (univ : Finset ι).powerset, w I * ∑ y, μ y := by
      rw [sum_comm]
      refine sum_le_sum fun I _ => ?_
      rw [← Finset.mul_sum]
      by_cases hw : w I = 0
      · simp [hw]
      · exact mul_le_mul_of_nonneg_left (hle I (h.pairwise I hw)) (h.nonneg I)
    _ = _ := by rw [← sum_mul, h.total, one_mul]

/-- The probability that a sample sees no disagreement. -/
noncomputable def matchProb (w : Finset ι → ℝ) (x y : ι → X) : ℝ :=
  ∑ I ∈ (univ : Finset ι).powerset with ∀ i ∈ I, y i = x i, w I

omit [Fintype X] in
theorem matchProb_nonneg (h : CompatibleSampling univ R D w) (x y : ι → X) :
    0 ≤ matchProb w x y := sum_nonneg fun I _ => h.nonneg I

omit [Fintype X] in
theorem matchProb_self (h : CompatibleSampling univ R D w) (x : ι → X) :
    matchProb w x x = 1 := by
  rw [matchProb, filter_true_of_mem (fun _ _ _ _ => rfl), h.total]

omit [Fintype X] in
theorem matchProb_pow_le (h : CompatibleSampling univ R D w) (hd : 0 < D)
    (x y : ι → X) (p : ℕ) :
    matchProb w x y ^ (3 * D * p) ≤ ((2 : ℝ) ^ p)⁻¹ ^ hammingDist y x := by
  let S := univ.filter fun i => y i = x i
  have he : (univ.powerset.filter fun I : Finset ι => ∀ i ∈ I, y i = x i) = S.powerset := by
    ext I
    simp [S, Finset.subset_iff]
  have hs : (univ : Finset ι).card - S.card = hammingDist y x := by
    have hc : S.card + hammingDist y x = (univ : Finset ι).card :=
      card_filter_add_card_filter_not (fun i => y i = x i)
    omega
  have hv := h.avoid S (subset_univ _)
  rw [hs, ← he] at hv
  have hc : (2 : ℝ) ^ p ≤ (1 + (3 * (D : ℝ))⁻¹) ^ (3 * D * p) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (two_le_sampling_pow hd) p
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _)
    (pow_nonneg (h.matchProb_nonneg x y) _)).trans ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) (h.matchProb_nonneg x y)) hv

/-- **Length-free sampling bound.** A point-mass bound relative to each
compatible observation controls the success probability of the same
tests on average. A sufficient exponent is `3D ⌈log₂(3Dq)⌉`. -/
theorem mul_matchProb_pow_le (h : CompatibleSampling univ R D w) (hd : 0 < D)
    (hi : ∀ i, i ∈ N i) (hn : ∀ i, (N i).card ≤ D)
    (hs : ∀ i j, j ∉ N i → R i j ∧ R j i) (hX : Fintype.card X ≤ q) (hq : 2 ≤ q)
    (hk : 0 ≤ K) (hμ : ∀ y, 0 ≤ μ y) (h1 : ∑ y, μ y = 1)
    (hc : ∀ I : Finset ι, (I : Set ι).Pairwise R → ∀ y, K * μ y ≤
      ∑ z with ∀ i ∈ I, z i = y i, μ z)
    (x : ι → X) {p : ℕ} (hp : 3 * D * q ≤ 2 ^ p) :
    K * (∑ y, μ y * matchProb w x y) ^ (3 * D * p) ≤ 1 := by
  have hh := h.mul_failure_moment_le hd hi hn hs hX hq hk hμ hc x
    (inv_nonneg.2 (by positivity : 0 ≤ (2 : ℝ) ^ p)) (by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast hp)
  rw [h1] at hh
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hk) hh
  have hj := (convexOn_pow (𝕜 := ℝ) (3 * D * p)).map_sum_le
    (fun y _ => hμ y) h1 (fun y _ => h.matchProb_nonneg x y)
  exact hj.trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (h.matchProb_pow_le hd x y p) (hμ y))

end Finset.CompatibleSampling
