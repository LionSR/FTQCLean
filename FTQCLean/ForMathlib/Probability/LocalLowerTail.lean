/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.LocalEntropy

/-!
# Lower tails from directed local dependence

A directed neighborhood need only make one test independent of joint
success away from that neighborhood. Given any event, choose coordinates
greedily according to the decrease in their failure probabilities after
conditioning on the event. On the chosen coordinates the generating
function factors exactly.

In particular, if the mean number of errors is `E`, the probability `P`
of seeing at most `b` errors satisfies `P^D exp(E/2) ≤ 2^b` for closed
neighborhoods of size at most `D`. The radius is paid once, independently
of the neighborhood size.
-/

open Finset Real

namespace Finset.LocalAvoidance

variable {ι X : Type*} [DecidableEq ι] {F : Finset ι → ℝ}
    {N : ι → Finset ι} {p : ι → ℝ} {D : ℕ}

private theorem exists_packing (h : LocalAvoidance F N p) (h0 : F ∅ = 1)
    (hn : ∀ i, (N i).card ≤ D) (hi : ∀ i, i ∈ N i) (c : ι → ℝ) (S : Finset ι) :
    ∃ I : Finset ι, (∑ i ∈ S, c i) ≤ D * ∑ i ∈ I, c i ∧
      halfMoment F I ≤ exp (-((∑ i ∈ I, (1 - p i)) / 2)) ∧ I ⊆ S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hle : ∑ i ∈ S, c i ≤ 0
    · exact ⟨∅, by simpa using hle, by simp [halfMoment, h0], empty_subset _⟩
    have hp : ∃ j ∈ S, 0 < c j := by
      by_contra! he
      exact hle (sum_nonpos he)
    obtain ⟨j, hj, hjp⟩ := hp
    obtain ⟨i, hiS, hmax⟩ := exists_max_image S c ⟨j, hj⟩
    have hpos := hjp.trans_le (hmax j hj)
    let T := S \ N i
    let B := S ∩ N i
    have ht : T ⊂ S := ⟨sdiff_subset, fun he => (mem_sdiff.1 (he hiS)).2 (hi i)⟩
    obtain ⟨I, hI, hm, hsub⟩ := ih T ht
    have hdis : Disjoint I (N i) := sdiff_disjoint.mono_left hsub
    have hni : i ∉ I := fun he => disjoint_left.1 hdis he (hi i)
    refine ⟨insert i I, ?_, ?_, insert_subset hiS (hsub.trans ht.1)⟩
    · have hb : ∑ k ∈ B, c k ≤ D * c i := by
        have hc : (B.card : ℝ) ≤ D := by
          exact_mod_cast (card_le_card (inter_subset_right (s₁ := S))).trans (hn i)
        calc
          _ ≤ ∑ _k ∈ B, c i := sum_le_sum fun k hk => hmax k (mem_inter.1 hk).1
          _ = B.card * c i := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hc hpos.le
      have hs : (∑ k ∈ T, c k) + (∑ k ∈ B, c k) = ∑ k ∈ S, c k := by
        rw [← sum_union (sdiff_disjoint.mono_right inter_subset_right : Disjoint T B),
          show T ∪ B = S from sdiff_union_inter _ _]
      rw [sum_insert hni]
      linarith
    · have he : (1 + p i) / 2 ≤ exp (-((1 - p i) / 2)) := by
        linarith [Real.add_one_le_exp (-((1 - p i) / 2))]
      rw [h.halfMoment_remote i I hni hdis, sum_insert hni, add_div (1 - p i), neg_add,
        exp_add]
      have hp := (h.marginal_mem h0 i).1
      exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (1 + p i) / 2)).trans
        (mul_le_mul_of_nonneg_right he (exp_pos _).le)

variable [Fintype ι] [Fintype X] [DecidableEq X] {μ : (ι → X) → ℝ} {z : ι → X}

/-- **A lower-tail estimate at the mean scale.** The mean and the ball
radius enter without a neighborhood factor. Only the negative logarithm
of the tail probability is multiplied by the dependency bound. -/
theorem log_hammingBall_add_mean_le (h : LocalAvoidance (agreementMass μ z) N p)
    (hμ : ∀ y, 0 ≤ μ y) (h0 : ∑ y, μ y = 1)
    (hn : ∀ i, (N i).card ≤ D) (hi : ∀ i, i ∈ N i) (b : ℕ)
    (hm : 0 < ∑ y with hammingDist z y ≤ b, μ y) :
    D * log (∑ y with hammingDist z y ≤ b, μ y) +
      (∑ y, μ y * (hammingDist z y : ℝ)) / 2 ≤ b * log 2 := by
  let A := univ.filter fun y => hammingDist z y ≤ b
  let m := ∑ y ∈ A, μ y
  let e (i : ι) := (∑ y ∈ A, μ y * (if z i ≠ y i then 1 else 0)) / m
  let c (i : ι) := (1 - p i) / 2 - e i * log 2
  let n (I : Finset ι) (y : ι → X) := #{i ∈ I | z i ≠ y i}
  have he (I : Finset ι) :
      m * (∑ i ∈ I, e i) = ∑ y ∈ A, μ y * (n I y : ℝ) := by
    unfold e
    rw [← Finset.sum_div, mul_div_cancel₀ _ hm.ne', sum_comm]
    simp only [n, ← sum_boole, Finset.mul_sum]
  have hb : (∑ i, e i) ≤ b := by
    apply (mul_le_mul_iff_right₀ hm).1
    rw [he]
    change _ ≤ (∑ y ∈ A, μ y) * (b : ℝ)
    rw [sum_mul]
    exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
      (by exact_mod_cast (mem_filter.1 hy).2) (hμ y)
  obtain ⟨I, hI, hpack, _⟩ := h.exists_packing ((agreementMass_empty μ z).trans h0)
    hn hi c univ
  have hl : m * exp ((∑ i ∈ I, e i) * -log 2) ≤ halfMoment (agreementMass μ z) I := by
    rw [halfMoment_agreementMass_on]
    have hj : m * ((∑ i ∈ I, e i) * -log 2) = ∑ y ∈ A, μ y * ((n I y : ℝ) * -log 2) := by
      rw [← mul_assoc, he, sum_mul]
      simp only [mul_assoc]
    refine (mul_exp_le_sum_mul_exp A μ _ (fun y _ => hμ y) _ hj.le).trans ?_
    simp only [Real.exp_natCast_mul, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2),
      inv_pow, ← div_eq_mul_inv]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
      div_nonneg (hμ _) (by positivity)
  have hlog := Real.log_le_log (mul_pos hm (exp_pos _)) (hl.trans hpack)
  rw [Real.log_mul hm.ne' (exp_pos _).ne', log_exp, log_exp] at hlog
  have hc (J : Finset ι) :
      (∑ i ∈ J, c i) = (∑ i ∈ J, (1 - p i)) / 2 - (∑ i ∈ J, e i) * log 2 := by
    unfold c
    rw [sum_sub_distrib, Finset.sum_div, sum_mul]
  rw [hc, hc] at hI
  rw [h.sum_hammingDist_eq h0]
  change D * log m + _ ≤ _
  have hl' : (∑ i ∈ I, (1 - p i)) / 2 - (∑ i ∈ I, e i) * log 2 ≤ -log m := by
    change log m + _ ≤ _ at hlog
    linarith
  linarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg D),
    mul_le_mul_of_nonneg_right hb (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]

/-- For a uniform bound `2^(-k/a)` on the atoms and `8D ≤ 2^u`, the
probability of at most `b` errors is at most `2^(-r)` if
`3 a u (D r + b) ≤ k`. The radius can be on the scale of the guaranteed
mean, even if the neighborhood size grows. -/
theorem mul_hammingBall_le_of_bits (h : LocalAvoidance (agreementMass μ z) N p)
    (hX : Fintype.card X ≤ 2) (hμ : ∀ y, 0 ≤ μ y) (h0 : ∑ y, μ y = 1)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (hi : ∀ i, i ∈ N i)
    {k a u : ℕ} (ha : 0 < a) (hmax : ∀ y, 2 ^ k * μ y ^ a ≤ 1)
    (hu : 8 * D ≤ 2 ^ u) (r b : ℕ) (hk : 3 * a * u * (D * r + b) ≤ k) :
    2 ^ r * (∑ y with hammingDist z y ≤ b, μ y) ≤ 1 := by
  let m := ∑ y with hammingDist z y ≤ b, μ y
  have hm : 0 ≤ m := sum_nonneg fun y _ => hμ _
  rcases hm.eq_or_lt with he | hm'
  · change 2 ^ r * m ≤ 1
    rw [← he, mul_zero]
    exact zero_le_one
  have hu' : 0 < u := Nat.pos_of_ne_zero fun he => by
    rw [he, pow_zero] at hu
    omega
  have he := h.bits_le_mean hX hμ h0 hd hn hmax hu
  let E := ∑ y, μ y * (hammingDist z y : ℝ)
  have hE : 3 * ((D : ℝ) * r + b) ≤ 2 * E := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < a * (u : ℝ) by positivity)).1
    have hk' : 3 * (a : ℝ) * u * ((D : ℝ) * r + b) ≤ k := by exact_mod_cast hk
    change (k : ℝ) ≤ 2 * a * u * E at he
    linarith
  have hb := h.log_hammingBall_add_mean_le hμ h0 hn hi b hm'
  change (D : ℝ) * log m + E / 2 ≤ _ at hb
  have hle : (r : ℝ) * log 2 + log m ≤ 0 := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < D by positivity)).1
    have hh := mul_le_mul_of_nonneg_left (show log 2 ≤ 3 / 4 by
      linarith [Real.log_two_lt_d9]) (by positivity : 0 ≤ (D : ℝ) * r + b)
    linarith
  have ht := Real.exp_le_one_iff.2 hle
  rwa [exp_add, Real.exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2),
    exp_log hm'] at ht

end Finset.LocalAvoidance
