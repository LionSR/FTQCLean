/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Cuts.Interpolation
import Mathlib.Data.Finset.Interval

/-!
# Averaging over the suppressed gates in the next layer

The squared norms of the coefficients form a nonnegative measure w.
A family of estimates for subsets of the next layer implies an exponential
moment for the difference between the two adjacent degrees. The constants
use only the two bounds on the degrees of the incidence graph.
-/

namespace Reliability

open Finset Real

variable {G : Type*} [DecidableEq G] {k : ℕ}

/-- Vertices of A all of whose successors lie in T. -/
def exposed (N : G → Finset G) (A T : Finset G) : Finset G :=
  A.filter fun v ↦ N v ⊆ T

/-- At most k times the size of B predecessors can have a successor in B. -/
theorem exposed_lower {N : G → Finset G} {A V : Finset G}
    (hV : ∀ i ∈ A, N i ⊆ V) (hin : ∀ v ∈ V, (A.filter fun i ↦ v ∈ N i).card ≤ k)
    {B : Finset G} (hB : B ⊆ V) :
    (A.card : ℝ) - k * (B.card : ℝ) ≤ ((exposed N A (V \ B)).card : ℝ) := by
  let pre := fun v ↦ A.filter fun i ↦ v ∈ N i
  have hc : A ⊆ exposed N A (V \ B) ∪ B.biUnion pre := by
    intro i hi
    by_cases h : Disjoint (N i) B
    · exact mem_union_left _ (mem_filter.mpr ⟨hi, subset_sdiff.mpr ⟨hV i hi, h⟩⟩)
    · obtain ⟨v, hvi, hvb⟩ := not_disjoint_iff.mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨v, hvb, mem_filter.mpr ⟨hi, hvi⟩⟩)
  have he : (B.biUnion pre).card ≤ k * B.card := calc
    _ ≤ ∑ v ∈ B, (pre v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ B, k := sum_le_sum fun v hv ↦ hin v (hB hv)
    _ = _ := by simp [Nat.mul_comm]
  have hh := (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add_left he _))
  rw [sub_le_iff_le_add]
  exact_mod_cast hh

/-- Average lower bound for the number of enclosed neighborhoods when each
available vertex of U is selected by an independent fair coin. -/
theorem exposed_mean {N : G → Finset G} {A : Finset G}
    (hout : ∀ i ∈ A, (N i).card ≤ k) (U : Finset G) :
    ((exposed N A U).card : ℝ) / 2 ^ k ≤
      (∑ T ∈ U.powerset, ((exposed N A T).card : ℝ)) / 2 ^ U.card := by
  let A₀ := exposed N A U
  have h (i : G) (hi : i ∈ A₀) :
      (2 : ℝ) ^ U.card / 2 ^ k ≤ ∑ T ∈ U.powerset, if N i ⊆ T then (1 : ℝ) else 0 := by
    obtain ⟨ha, hu⟩ := mem_filter.mp hi
    have hf : (U.powerset.filter fun T ↦ N i ⊆ T) = Icc (N i) U := by
      ext T
      simp only [mem_filter, mem_powerset, mem_Icc, and_comm]
    rw [sum_boole, hf, card_Icc_finset hu, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_le_iff₀ (by positivity), ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have hcard := card_le_card hu
    have hk := hout i ha
    omega
  have hm := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, sum_comm] at hm
  have hsub : (∑ T ∈ U.powerset, ∑ i ∈ A₀, if N i ⊆ T then (1 : ℝ) else 0) ≤
      ∑ T ∈ U.powerset, ((exposed N A T).card : ℝ) := by
    refine sum_le_sum fun T _ ↦ ?_
    rw [sum_boole]
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, mul_div_assoc]
  exact hm.trans hsub

/-- The average of the exponential of the number of exposed vertices, before
any vertices are excluded. -/
private theorem exposure_jensen {N : G → Finset G} {A : Finset G} {c : ℝ}
    (hc : 0 ≤ c) (hout : ∀ i ∈ A, (N i).card ≤ k) (U : Finset G) :
    (2 : ℝ) ^ U.card * exp ((c / 2 ^ k) * (exposed N A U).card) ≤
      ∑ T ∈ U.powerset, exp (c * (exposed N A T).card) := by
  let w := fun _ : Finset G ↦ 1 / (2 : ℝ) ^ U.card
  have hsum : ∑ T ∈ U.powerset, w T = 1 := by
    rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hj := convexOn_exp.map_sum_le (w := w) (t := U.powerset)
    (p := fun T ↦ c * (exposed N A T).card) (fun _ _ ↦ by unfold w; positivity) hsum
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, w, one_div, inv_mul_eq_div, ← sum_div, ← mul_sum] at hj
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  refine le_trans (exp_le_exp.mpr ?_) hj
  convert mul_le_mul_of_nonneg_left (exposed_mean hout U) hc using 1 <;> ring

/-- A fixed coefficient with support A on the first layer and support B on
the second. Suppression can be used only on the complement of B. -/
theorem exposure_lower {N : G → Finset G} {A V B : Finset G} {c : ℝ} (hc : 0 ≤ c)
    (hV : ∀ i ∈ A, N i ⊆ V) (hout : ∀ i ∈ A, (N i).card ≤ k)
    (hin : ∀ v ∈ V, (A.filter fun i ↦ v ∈ N i).card ≤ k) (hB : B ⊆ V) :
    (2 : ℝ) ^ V.card *
        exp (c / 2 ^ k * A.card - (log 2 + k * (c / 2 ^ k)) * B.card) ≤
      ∑ T ∈ (V \ B).powerset, exp (c * (exposed N A T).card) := by
  refine le_trans ?_ (exposure_jensen hc hout (V \ B))
  have he := mul_le_mul_of_nonneg_left (exposed_lower hV hin hB)
    (div_nonneg hc (by positivity : 0 ≤ (2 : ℝ) ^ k))
  have hex (t : ℕ) : (2 : ℝ) ^ t = exp (t * log 2) := by
    rw [exp_natCast_mul, exp_log (by norm_num)]
  rw [hex V.card, hex (V \ B).card, ← exp_add, ← exp_add, exp_le_exp, card_sdiff_of_subset hB,
    Nat.cast_sub (card_le_card hB)]
  linarith

variable {X : Type*} [Fintype X]

/-- From all subset estimates on a pair of layers to a single exponential
moment of the two consecutive degrees. No bound on either layer size is used. -/
theorem step_moment {N : G → Finset G} {A B : X → Finset G} {V : Finset G}
    {c q : ℝ} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ c)
    (hV : ∀ x, ∀ i ∈ A x, N i ⊆ V) (hout : ∀ x, ∀ i ∈ A x, (N i).card ≤ k)
    (hin : ∀ x, ∀ v ∈ V, ((A x).filter fun i ↦ v ∈ N i).card ≤ k) (hB : ∀ x, B x ⊆ V)
    (hs : ∀ T ⊆ V, (∑ x, if T ⊆ V \ B x then w x * exp (c * (exposed N (A x) T).card)
      else 0) ≤ q) :
    ∑ x, w x * exp (c / 2 ^ k * (A x).card -
      (log 2 + k * (c / 2 ^ k)) * (B x).card) ≤ q := by
  have h (x : X) : (2 : ℝ) ^ V.card * (w x * exp (c / 2 ^ k * (A x).card -
      (log 2 + k * (c / 2 ^ k)) * (B x).card)) ≤
      ∑ T ∈ V.powerset, if T ⊆ V \ B x then w x * exp (c * (exposed N (A x) T).card)
        else 0 := by
    have hf : (V.powerset.filter fun T ↦ T ⊆ V \ B x) = (V \ B x).powerset := by
      ext T
      simp only [mem_filter, mem_powerset]
      exact and_iff_right_of_imp fun h ↦ h.trans sdiff_subset
    rw [← sum_filter, hf, ← mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (exposure_lower hc (hV x) (hout x) (hin x) (hB x)) (hw x)
  have he := sum_le_sum (s := univ) (fun x _ ↦ h x)
  rw [← mul_sum, sum_comm] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℝ) ^ V.card)
  refine he.trans ?_
  have h' := sum_le_sum (s := V.powerset) (fun T hT ↦ hs T (mem_powerset.mp hT))
  rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat] at h'
  exact h'


end Reliability
