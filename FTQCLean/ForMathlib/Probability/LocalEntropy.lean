/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.HammingConcentration
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binary min-entropy costs only logarithmically many bits per error

For locally dependent binary outcomes, condition on the success of the
reliable tests. The local lemma controls both the cost of this event and
the change in the error rate of every other test. On this event, guess
the remaining bits with a bias toward success. This gives a lower bound
on the largest atom exponential in the expected number of errors, with
a logarithmic dependence on the neighborhood size.

This order of dependence on the neighborhood size cannot be improved
from local dependence alone. A uniform word of weight one on a clique
of size `D` has one expected error and `log₂ D` bits of min-entropy.
-/

open Finset Real

namespace Finset.LocalAvoidance

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {μ : (ι → X) → ℝ} {z : ι → X} {N : ι → Finset ι} {p : ι → ℝ} {D : ℕ}

/-- The exponential tangent inequality for a finite, possibly unnormalized
measure. It also allows the entire measure to vanish. -/
theorem _root_.Finset.mul_exp_le_sum_mul_exp {α : Type*} (S : Finset α)
    (m f : α → ℝ) (hm : ∀ i ∈ S, 0 ≤ m i) (c : ℝ)
    (hc : (∑ i ∈ S, m i) * c ≤ ∑ i ∈ S, m i * f i) :
    (∑ i ∈ S, m i) * Real.exp c ≤ ∑ i ∈ S, m i * Real.exp (f i) := by
  calc
    _ ≤ ((∑ i ∈ S, m i * f i) - (∑ i ∈ S, m i) * c + ∑ i ∈ S, m i) * exp c :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sub_nonneg.2 hc)) (exp_pos _).le
    _ ≤ _ := by
      rw [sum_mul, ← sum_sub_distrib, ← sum_add_distrib, sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [show m i * f i - m i * c + m i = m i * (f i - c + 1) by ring, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hm i hi)
      exact (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (f i - c)) (exp_pos _).le).trans_eq
        (by rw [← exp_add, sub_add_cancel])

private theorem reliable_exp_cost (h : LocalAvoidance (agreementMass μ z) N p)
    (h0 : ∑ y, μ y = 1) (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (L : Finset ι)
    (hl : ∀ i ∈ L, 4 * (D : ℝ) * (1 - p i) ≤ 1) :
    exp (-(4 * ∑ i ∈ L, (1 - p i))) ≤ agreementMass μ z L := by
  have hm := (agreementMass_empty μ z).trans h0
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (exp_pos _), Finset.mul_sum, Real.exp_sum]
  refine (h.reliable_cost hm hd hn L hl).trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ ?_ ?_) (h.nonneg _))
  · intro i _
    linarith [(h.marginal_mem hm i).2]
  · intro i _
    rw [add_comm]
    exact Real.add_one_le_exp _

private theorem conditional_mean (h : LocalAvoidance (agreementMass μ z) N p)
    (h0 : ∑ y, μ y = 1) (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (L : Finset ι)
    (hl : ∀ i ∈ L, 4 * (D : ℝ) * (1 - p i) ≤ 1) :
    (∑ y with ∀ i ∈ L, z i = y i, μ y * (hammingDist z y : ℝ)) ≤
      2 * (∑ i ∈ Lᶜ, (1 - p i)) * agreementMass μ z L := by
  have hm := (agreementMass_empty μ z).trans h0
  let F := agreementMass μ z
  have he (i : ι) :
      ∑ y with ∀ j ∈ L, z j = y j, μ y * (if z i ≠ y i then 1 else 0) =
        F L - F (insert i L) := by
    simp only [F, agreementMass, sum_filter, ← sum_sub_distrib, forall_mem_insert]
    refine sum_congr rfl fun y _ => ?_
    by_cases h1 : z i = y i <;> by_cases h2 : ∀ j ∈ L, z j = y j <;> simp [h1, h2]
  simp only [hammingDist, ← sum_boole, Finset.mul_sum]
  rw [sum_comm, ← sum_add_sum_compl L, sum_mul]
  simp_rw [he]
  have hz : ∑ i ∈ L, (F L - F (insert i L)) = 0 := sum_eq_zero fun i hi => by
    rw [insert_eq_of_mem hi, sub_self]
  rw [hz, zero_add]
  exact sum_le_sum fun i _ => h.conditional_le hm hd hn hl L Subset.rfl i

private theorem sum_weight_le (z : ι → X) (L : Finset ι) (hX : Fintype.card X ≤ 2)
    (u : ℝ) (hu : 0 ≤ u) :
    (∑ y with ∀ i ∈ L, z i = y i, u ^ hammingDist z y) ≤ (1 + u) ^ Lᶜ.card := by
  let f (i : ι) (x : X) := if z i = x then (1 : ℝ) else if i ∈ L then 0 else u
  have hf (i : ι) (x : X) : 0 ≤ f i x := by unfold f; split_ifs <;> positivity
  have hi (i : ι) : ∑ x, f i x ≤ if i ∈ Lᶜ then 1 + u else 1 := by
    rw [← sum_erase_add _ _ (mem_univ (z i))]
    have he (x : X) (hx : x ∈ univ.erase (z i)) : f i x = if i ∈ L then 0 else u := by
      unfold f
      rw [ite_eq_right (mem_erase.1 hx).1.symm]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, show f i (z i) = 1 by simp [f]]
    have hc : ((univ.erase (z i)).card : ℝ) ≤ 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
      exact_mod_cast (by omega : Fintype.card X - 1 ≤ 1)
    by_cases h : i ∈ L
    · simp [h]
    · simp only [mem_compl, h, not_false_eq_true, ↓reduceIte]
      linarith [mul_le_mul_of_nonneg_right hc hu]
  have hprod (y : ι → X) : (if ∀ i ∈ L, z i = y i then u ^ hammingDist z y else 0) =
      ∏ i, f i (y i) := by
    split
    next hy =>
      rw [hammingDist, ← prod_const, prod_filter]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi' : i ∈ L
      · simp [f, hy i hi']
      · by_cases he : z i = y i <;> simp [f, hi', he]
    next hy =>
      push Not at hy
      obtain ⟨i, hi', he⟩ := hy
      exact (prod_eq_zero (mem_univ i) (show f i (y i) = 0 by simp [f, he, hi'])).symm
  rw [sum_filter, sum_congr rfl (fun y _ => hprod y), ← Fintype.prod_sum f]
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun x _ => hf i x) (fun i _ => hi i)).trans_eq ?_
  rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

/-- A lower bound on some full outcome. The cost is a logarithm of the
neighborhood size per expected error, independent of the word length. -/
theorem exists_mass_ge_exp (h : LocalAvoidance (agreementMass μ z) N p)
    (hX : Fintype.card X ≤ 2) (hμ : ∀ y, 0 ≤ μ y) (h0 : ∑ y, μ y = 1)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) :
    ∃ y, exp (-(2 * log (8 * D) * ∑ u, μ u * (hammingDist z u : ℝ))) ≤ μ y := by
  let L := univ.filter fun i => 4 * (D : ℝ) * (1 - p i) ≤ 1
  let A := ∑ i ∈ L, (1 - p i)
  let B := ∑ i ∈ Lᶜ, (1 - p i)
  let S := univ.filter fun y : ι → X => ∀ i ∈ L, z i = y i
  let c := log (2 * D)
  have hl (i : ι) (hi : i ∈ L) : 4 * (D : ℝ) * (1 - p i) ≤ 1 := (mem_filter.1 hi).2
  have hm := (agreementMass_empty μ z).trans h0
  have hf (i : ι) : 0 ≤ 1 - p i := sub_nonneg.2 (h.marginal_mem hm i).2
  have ha : 0 ≤ A := sum_nonneg fun i _ => hf i
  have hb : 0 ≤ B := sum_nonneg fun i _ => hf i
  have hD : 1 ≤ (D : ℝ) := by exact_mod_cast hd
  have hc : 0 ≤ c := log_nonneg (by linarith)
  have hsize : (Lᶜ.card : ℝ) ≤ 4 * (D : ℝ) * B := by
    unfold B
    rw [Finset.mul_sum]
    calc
      _ = ∑ _i ∈ Lᶜ, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i hi => le_of_not_ge fun hle => ?_
        exact (mem_compl.1 hi) (mem_filter.2 ⟨mem_univ _, hle⟩)
  have hlo : exp (-(4 * A) - 2 * B * c) ≤
      ∑ y ∈ S, μ y * exp ((hammingDist z y : ℝ) * -c) := by
    rw [sub_eq_add_neg, exp_add]
    refine (mul_le_mul_of_nonneg_right (h.reliable_exp_cost h0 hd hn L hl) (exp_pos _).le).trans ?_
    refine mul_exp_le_sum_mul_exp S μ _ (fun y _ => hμ y) _ ?_
    have hh := mul_le_mul_of_nonpos_right (h.conditional_mean h0 hd hn L hl) (neg_nonpos.2 hc)
    simp only [← mul_assoc, ← sum_mul]
    refine le_trans (le_of_eq ?_) hh
    change (∑ y ∈ S, μ y) * -(2 * B * c) = 2 * B * (∑ y ∈ S, μ y) * -c
    ring
  obtain ⟨y, _, hmax⟩ := exists_max_image univ μ ⟨z, mem_univ _⟩
  have hhi : (∑ u ∈ S, μ u * exp ((hammingDist z u : ℝ) * -c)) ≤ μ y * exp (2 * B) := by
    calc
      _ ≤ ∑ u ∈ S, μ y * exp (-c) ^ hammingDist z u := by
        refine sum_le_sum fun u _ => ?_
        rw [Real.exp_natCast_mul]
        exact mul_le_mul_of_nonneg_right (hmax u (mem_univ _)) (by positivity)
      _ ≤ μ y * (1 + exp (-c)) ^ Lᶜ.card := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_weight_le z L hX _ (exp_pos _).le) (hμ _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (hμ _)
        have he := Real.add_one_le_exp (exp (-c))
        rw [add_comm] at he
        refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
        rw [← Real.exp_natCast_mul, Real.exp_le_exp, exp_neg, show exp c = 2 * D from
          exp_log (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
  refine ⟨y, ?_⟩
  have h8 : 2 ≤ log (8 * D) := by
    rw [log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9, log_nonneg hD]
  have hc' : c + 1 ≤ log (8 * D) := by
    rw [show (8 : ℝ) * D = (2 * D) * 2 ^ 2 by ring,
      log_mul (by positivity) (by positivity), Real.log_pow]
    unfold c
    norm_num
    linarith [Real.log_two_gt_d9]
  rw [h.sum_hammingDist_eq h0, ← sum_add_sum_compl L]
  apply (mul_le_mul_iff_left₀ (exp_pos (2 * B))).1
  refine le_trans ?_ (hlo.trans hhi)
  rw [← exp_add, Real.exp_le_exp]
  change -(2 * log (8 * D) * (A + B)) + 2 * B ≤ _
  linarith [mul_le_mul_of_nonneg_right h8 ha, mul_le_mul_of_nonneg_right hc' hb]

/-- **Min-entropy to mean error count.** A uniform bound of `2^(-k/a)`
on the mass of a full outcome forces at least `k / (2ab)` expected errors,
where `b` can be the ceiling of the base-two logarithm of `8D`. -/
theorem bits_le_mean (h : LocalAvoidance (agreementMass μ z) N p)
    (hX : Fintype.card X ≤ 2) (hμ : ∀ y, 0 ≤ μ y) (h0 : ∑ y, μ y = 1)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) {k a b : ℕ}
    (hmax : ∀ y, 2 ^ k * μ y ^ a ≤ 1) (hb : 8 * D ≤ 2 ^ b) :
    (k : ℝ) ≤ 2 * a * b * ∑ y, μ y * (hammingDist z y : ℝ) := by
  obtain ⟨y, hy⟩ := h.exists_mass_ge_exp hX hμ h0 hd hn
  have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hy a)
    (by positivity : 0 ≤ (2 : ℝ) ^ k)).trans (hmax y)
  rw [← Real.exp_natCast_mul, show (2 : ℝ) ^ k = exp (k * log 2) by
    rw [exp_natCast_mul, exp_log (by norm_num)], ← exp_add, exp_le_one_iff] at he
  have hle := Real.log_le_log (by positivity) (show (8 : ℝ) * D ≤ 2 ^ b by exact_mod_cast hb)
  rw [Real.log_pow] at hle
  have hs : 0 ≤ ∑ u, μ u * (hammingDist z u : ℝ) :=
    sum_nonneg fun u _ => mul_nonneg (hμ _) (Nat.cast_nonneg _)
  apply (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).1
  linarith [mul_le_mul_of_nonneg_right hle (mul_nonneg (Nat.cast_nonneg a) hs)]

end Finset.LocalAvoidance
