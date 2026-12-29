/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.LocalAvoidance
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Ring

/-!
# A dimension-free lower tail from local dependence and small atoms

Suppose the probability of every binary string is at most `R^(-1/a)`
and every coordinate is independent of the coordinates outside a closed
neighborhood of at most `D` sites. For the Hamming distance `B` to any
target string we bound both its mean and its lower tail.

* Rare errors can be avoided at cost proportional to their probability
  by the local lemma. Each remaining coordinate costs at most a factor
  two to guess. Thus `R ≤ (∏ i, (1 + 4D Pr[error i]))^a`.
* Packing independent coordinates greedily gives a product estimate for
  the moment `E[2^(-B)]`. Combining the two estimates removes the length
  of the string from the lower-tail bound.

The atom condition is used only on cylinders. All statements are finite.
-/

open Finset

namespace Finset.LocalAvoidance

variable {ι : Type*} [DecidableEq ι]
    {F : Finset ι → ℝ} {N : ι → Finset ι} {p : ι → ℝ} {D : ℕ}

theorem marginal_mem (h : LocalAvoidance F N p) (h0 : F ∅ = 1) (i : ι) :
    0 ≤ p i ∧ p i ≤ 1 := by
  have he := h.remote i ∅ (by simp)
  rw [h0, mul_one] at he
  rw [← he, ← h0]
  exact ⟨h.nonneg _, h.antitone (empty_subset _)⟩

/-- The joint cost of requiring all reliable tests, charged according
to their individual failure rates. -/
theorem reliable_cost (h : LocalAvoidance F N p) (h0 : F ∅ = 1)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (S : Finset ι)
    (hl : ∀ i ∈ S, 4 * (D : ℝ) * (1 - p i) ≤ 1) :
    1 ≤ F S * ∏ i ∈ S, (1 + 4 * (1 - p i)) := by
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hp (i : ι) : 0 ≤ 1 - p i := sub_nonneg.2 (h.marginal_mem h0 i).2
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | insert i S hi ih =>
    have hs := subset_insert i S
    have hf := h.conditional_le h0 hd hn hl S hs i
    have hle : 4 * (1 - p i) ≤ 1 := by
      linarith [hl i (mem_insert_self _ _), mul_le_mul_of_nonneg_right hD (hp i)]
    have he : F S ≤ F (insert i S) * (1 + 4 * (1 - p i)) := by
      have h1 := mul_le_mul_of_nonneg_left hf
        (show 0 ≤ 1 + 4 * (1 - p i) by linarith [hp i])
      have h2 := mul_le_mul_of_nonneg_right hle
        (mul_nonneg (hp i) (h.nonneg S))
      linarith
    rw [prod_insert hi, ← mul_assoc]
    exact (ih (fun j hj => hl j (hs hj))).trans (mul_le_mul_of_nonneg_right he
      (prod_nonneg fun j _ => by linarith [hp j]))

/-- There is a collection of reliable coordinates on which joint success,
followed by uniform guessing of all other coordinates, costs at most the
displayed product. -/
theorem exists_mul_prod_ge (h : LocalAvoidance F N p) (h0 : F ∅ = 1)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (S : Finset ι) :
    ∃ L ⊆ S, 2 ^ (S.card - L.card) ≤ F L * ∏ i ∈ S, (1 + 4 * (D : ℝ) * (1 - p i)) := by
  let c (i : ι) := 1 + 4 * (D : ℝ) * (1 - p i)
  let L := S.filter fun i => 4 * (D : ℝ) * (1 - p i) ≤ 1
  have hL : L ⊆ S := filter_subset _ _
  have hl (i : ι) (hi : i ∈ L) : 4 * (D : ℝ) * (1 - p i) ≤ 1 := (mem_filter.1 hi).2
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hc (i : ι) : 0 ≤ c i := by
    have hp := sub_nonneg.2 (h.marginal_mem h0 i).2
    unfold c
    positivity
  have aux : 1 ≤ F L * ∏ i ∈ L, c i := by
    refine (h.reliable_cost h0 hd hn L hl).trans (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ ?_ ?_) (h.nonneg _))
    · intro i _
      linarith [(h.marginal_mem h0 i).2]
    · intro i _
      unfold c
      linarith [mul_le_mul_of_nonneg_right hD (sub_nonneg.2 (h.marginal_mem h0 i).2)]
  have high : 2 ^ (S.card - L.card) ≤ ∏ i ∈ S \ L, c i := by
    rw [← card_sdiff_of_subset hL, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by norm_num) fun i hi => ?_
    have hn' := (mem_sdiff.1 hi).2
    have hg : 1 < 4 * (D : ℝ) * (1 - p i) :=
      lt_of_not_ge fun he => hn' (mem_filter.2 ⟨(mem_sdiff.1 hi).1, he⟩)
    unfold c
    linarith
  refine ⟨L, hL, ?_⟩
  calc
    _ ≤ (∏ i ∈ S \ L, c i) * (F L * ∏ i ∈ L, c i) :=
      high.trans (le_mul_of_one_le_right (prod_nonneg fun i _ => hc i) aux)
    _ = _ := by rw [mul_left_comm, prod_sdiff hL]

/-- Small cylinder probabilities force a large aggregate error cost. For
binary strings the cylinder bound follows by counting its full extensions. -/
theorem le_prod_pow (h : LocalAvoidance F N p) (h0 : F ∅ = 1)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (S : Finset ι)
    {R : ℝ} {a : ℕ}
    (hmax : ∀ L ⊆ S, R * F L ^ a ≤ ((2 : ℝ) ^ (S.card - L.card)) ^ a) :
    R ≤ (∏ i ∈ S, (1 + 4 * (D : ℝ) * (1 - p i))) ^ a := by
  obtain ⟨L, hl, hle⟩ := h.exists_mul_prod_ge h0 hd hn S
  let c := ∏ i ∈ S, (1 + 4 * (D : ℝ) * (1 - p i))
  have hpos : 0 < F L := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) hle)
    (prod_nonneg fun i _ => by
      have := sub_nonneg.2 (h.marginal_mem h0 i).2
      positivity)
  apply (mul_le_mul_iff_left₀ (pow_pos hpos a)).mp
  refine (hmax L hl).trans ?_
  rw [← mul_pow, mul_comm c]
  exact pow_le_pow_left₀ (by positivity) hle _

/-- Average joint success over uniformly sampled subsets. For binary outcomes
this is the generating function of the number of failures evaluated at `1/2`. -/
noncomputable def halfMoment (F : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  (∑ T ∈ S.powerset, F T) / 2 ^ S.card

private theorem halfMoment_nonneg (h : LocalAvoidance F N p) (S : Finset ι) :
    0 ≤ halfMoment F S :=
  div_nonneg (sum_nonneg fun _ _ => h.nonneg _) (by positivity)

private theorem halfMoment_antitone (h : LocalAvoidance F N p) : Antitone (halfMoment F) := by
  refine antitone_iff_forall_insert_le.2 fun S i hi => ?_
  have hle : (∑ T ∈ S.powerset, F (insert i T)) ≤ ∑ T ∈ S.powerset, F T :=
    sum_le_sum fun T _ => h.antitone (subset_insert _ _)
  rw [halfMoment, halfMoment, sum_powerset_insert hi, card_insert_of_notMem hi, pow_succ,
    div_le_iff₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  linarith

theorem halfMoment_remote (h : LocalAvoidance F N p)
    (i : ι) (S : Finset ι) (hi : i ∉ S) (hs : Disjoint S (N i)) :
    halfMoment F (insert i S) = (1 + p i) / 2 * halfMoment F S := by
  have he (T : Finset ι) (ht : T ∈ S.powerset) : F (insert i T) = p i * F T :=
    h.remote i T (hs.mono_left (mem_powerset.1 ht))
  rw [halfMoment, halfMoment, sum_powerset_insert hi, card_insert_of_notMem hi, pow_succ,
    sum_congr rfl he, ← Finset.mul_sum]
  ring

/-- Greedy product bound. Select a least likely coordinate and charge its
factor to the at most `D` coordinates in its closed neighborhood. -/
theorem halfMoment_pow_le_prod (h : LocalAvoidance F N p) (h0 : F ∅ = 1)
    (hn : ∀ i, (N i).card ≤ D) (hi : ∀ i, i ∈ N i) (S : Finset ι) :
    halfMoment F S ^ D ≤ ∏ i ∈ S, ((1 + p i) / 2) := by
  let q (i : ι) := (1 + p i) / 2
  have hp (i : ι) : 0 ≤ q i ∧ q i ≤ 1 := by
    obtain ⟨ha, hb⟩ := h.marginal_mem h0 i
    unfold q
    constructor <;> linarith
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [halfMoment, h0]
    obtain ⟨i, hiS, hmin⟩ := exists_min_image S q hs
    let T := S \ N i
    let B := S ∩ N i
    have hT : T ⊂ S := ⟨sdiff_subset, fun h' => (mem_sdiff.1 (h' hiS)).2 (hi i)⟩
    have hit : i ∉ T := fun ht => (mem_sdiff.1 ht).2 (hi i)
    have ht := h.halfMoment_antitone (show insert i T ⊆ S from insert_subset hiS hT.1)
    rw [h.halfMoment_remote i T hit sdiff_disjoint] at ht
    have hb : q i ^ D ≤ ∏ j ∈ B, q j := by
      have hb' : B.card ≤ D := (card_le_card inter_subset_right).trans (hn i)
      refine (pow_le_pow_of_le_one (hp i).1 (hp i).2 hb').trans ?_
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => (hp i).1) fun j hj => hmin j (mem_inter.1 hj).1
    calc
      _ ≤ (q i * halfMoment F T) ^ D := pow_le_pow_left₀ (h.halfMoment_nonneg _) ht _
      _ = q i ^ D * halfMoment F T ^ D := mul_pow _ _ _
      _ ≤ (∏ j ∈ B, q j) * ∏ j ∈ T, q j := mul_le_mul hb (ih T hT)
        (pow_nonneg (h.halfMoment_nonneg _) _) (prod_nonneg fun j _ => (hp j).1)
      _ = _ := by
        have hd : Disjoint T B := sdiff_disjoint.mono_right inter_subset_right
        rw [mul_comm, ← prod_union hd, show T ∪ B = S from sdiff_union_inter _ _]

private theorem charge_mul_pow_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (D : ℕ) :
    (1 + 4 * (D : ℝ) * (1 - u)) * ((1 + u) / 2) ^ (8 * D) ≤ 1 := by
  have hb := one_add_mul_le_pow (a := (1 - u) / 2) (by linarith) (8 * D)
  push_cast at hb
  have hle : 1 + 4 * (D : ℝ) * (1 - u) ≤ (1 + (1 - u) / 2) ^ (8 * D) := by linarith
  refine (mul_le_mul_of_nonneg_right hle (pow_nonneg (by positivity) _)).trans ?_
  rw [← mul_pow]
  apply pow_le_one₀
  · have := sub_nonneg.2 hu'
    positivity
  · nlinarith [sq_nonneg (1 - u)]

/-- **Length-free anti-concentration.** A bound on cylinder probabilities
implies a bound on the whole lower tail through its generating function. -/
theorem mul_halfMoment_pow_le (h : LocalAvoidance F N p) (h0 : F ∅ = 1)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (hi : ∀ i, i ∈ N i)
    (S : Finset ι) {R : ℝ} {a : ℕ}
    (hmax : ∀ L ⊆ S, R * F L ^ a ≤ ((2 : ℝ) ^ (S.card - L.card)) ^ a) :
    R * halfMoment F S ^ (D * (8 * D) * a) ≤ 1 := by
  let c (i : ι) := 1 + 4 * (D : ℝ) * (1 - p i)
  have hc (i : ι) : 0 ≤ c i := by
    have := sub_nonneg.2 (h.marginal_mem h0 i).2
    unfold c
    positivity
  let q (i : ι) := (1 + p i) / 2
  have hq (i : ι) : 0 ≤ q i := by
    have := (h.marginal_mem h0 i).1
    unfold q
    positivity
  have hm : (∏ i ∈ S, c i) * halfMoment F S ^ (D * (8 * D)) ≤ 1 := by
    rw [pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (pow_nonneg (h.halfMoment_nonneg _) _) (h.halfMoment_pow_le_prod h0 hn hi S) _)
      (prod_nonneg fun i _ => hc i)).trans ?_
    rw [← prod_pow, ← prod_mul_distrib]
    exact prod_le_one₀ (fun i _ => mul_nonneg (hc i) (pow_nonneg (hq i) _))
      fun i _ => charge_mul_pow_le (h.marginal_mem h0 i).1 (h.marginal_mem h0 i).2 D
  rw [pow_mul]
  refine (mul_le_mul_of_nonneg_right (h.le_prod_pow h0 hd hn S hmax)
    (pow_nonneg (pow_nonneg (h.halfMoment_nonneg _) _) _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (prod_nonneg fun i _ => hc i)
    (pow_nonneg (h.halfMoment_nonneg _) _)) hm

end Finset.LocalAvoidance
