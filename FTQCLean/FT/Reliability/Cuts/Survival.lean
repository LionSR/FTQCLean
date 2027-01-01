/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Cuts.Finner
import FTQCLean.FT.Reliability.Cuts.Exposure

/-!
# Surviving an independent family of replacement channels

A true bit means that the entire gate is reset. A predecessor survives when
not all its successors have been reset. The degree bound on the other side
of the graph is essential because a single reset may kill several predecessors.
-/

namespace Reliability

open Finset Real

variable {G : Type*} [DecidableEq G] [Fintype G]

/-- A Bernoulli weight with true denoting reset. -/
noncomputable def coin (p : ℝ) (_ : G) (r : Bool) : ℝ := if r then p else 1 - p

omit [DecidableEq G] [Fintype G] in
theorem coin_sum (p : ℝ) (i : G) : ∑ r, coin p i r = 1 := by
  simp [coin]

omit [DecidableEq G] [Fintype G] in
theorem coin_nonneg {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (i : G) (r : Bool) :
    0 ≤ coin p i r := by
  cases r
  · exact sub_nonneg.mpr h1
  · exact hp

/-- All gates in S have been reset. -/
def closed (S : Finset G) (x : G → Bool) : Prop := ∀ j ∈ S, x j = true

instance (S : Finset G) (x : G → Bool) : Decidable (closed S x) := by
  unfold closed
  infer_instance

/-- Indicator for a given group of gates to contain at least one open gate. -/
noncomputable def alive (S : Finset G) (x : G → Bool) : ℝ := if closed S x then 0 else 1

theorem alive_nonneg (S : Finset G) (x : G → Bool) : 0 ≤ alive S x := by
  unfold alive
  split <;> norm_num

/-- Probability of the simultaneous reset of an arbitrary specified set. -/
theorem sum_closed (p : ℝ) (S : Finset G) :
    ∑ x, productWeight (coin p) x * (if closed S x then 1 else 0) = p ^ S.card := by
  let f := fun (i : G) (r : Bool) ↦ if i ∈ S ∧ r = false then 0 else coin p i r
  have he (x : G → Bool) :
      productWeight (coin p) x * (if closed S x then 1 else 0) = ∏ i, f i (x i) := by
    by_cases h : closed S x
    · rw [ite_eq_left h, mul_one]
      refine prod_congr rfl fun i _ ↦ ?_
      unfold f
      split
      · next h' => simp [h i h'.1] at h'
      · rfl
    · rw [ite_eq_right h, mul_zero]
      unfold closed at h
      push Not at h
      obtain ⟨i, hi, hx⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [f, hi, hx])).symm
  have hsum (i : G) : ∑ r, f i r = if i ∈ S then p else 1 := by
    by_cases hi : i ∈ S <;> simp [f, hi, coin]
  simp_rw [he, ← Fintype.prod_sum f, hsum]
  rw [← prod_filter, prod_const]
  simp

theorem sum_alive (p : ℝ) (S : Finset G) :
    ∑ x, productWeight (coin p) x * alive S x = 1 - p ^ S.card := by
  rw [← sum_productWeight (coin_sum (G := G) p), ← sum_closed p S, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold alive
  split <;> simp

/-- Each predecessor in U has at least one open successor. -/
def survives (N : G → Finset G) (U : Finset G) (x : G → Bool) : Prop :=
  ∀ i ∈ U, ¬closed (N i) x

instance (N : G → Finset G) (U : Finset G) (x : G → Bool) : Decidable (survives N U x) := by
  unfold survives
  infer_instance

/-- Exponential survival bound in a graph of bounded in- and out-degree.
In particular, no extra independence of the survival events is required. -/
theorem survival_le {p : ℝ} {k : ℕ} (hp : 0 ≤ p) (h1 : p ≤ 1) (hk : 0 < k)
    {N : G → Finset G} {U : Finset G} (hout : ∀ i ∈ U, (N i).card ≤ k)
    (hin : ∀ j, (U.filter fun i ↦ j ∈ N i).card ≤ k) :
    (∑ x, productWeight (coin p) x * (if survives N U x then 1 else 0)) ≤
      exp (-(p ^ k / k) * U.card) := by
  let a := fun _ : G ↦ 1 / (k : ℝ)
  have ha (i : G) : 0 < a i := by unfold a; positivity
  have hs (j : G) : ∑ i ∈ U with j ∈ N i, a i ≤ 1 := by
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hin j
  have hl (i : G) (_ : i ∈ U) (x y : G → Bool) (he : ∀ j ∈ N i, x j = y j) :
      alive (N i) x = alive (N i) y := by
    have hc : closed (N i) x ↔ closed (N i) y :=
      ⟨fun h j hj ↦ (he j hj).symm.trans (h j hj), fun h j hj ↦ (he j hj).trans (h j hj)⟩
    simp [alive, hc]
  have hf := finner (fun i _ ↦ ha i) hs (coin_nonneg hp h1) (coin_sum p)
    (fun i ↦ alive (N i)) (fun i _ ↦ alive_nonneg (N i)) hl
  have he (x : G → Bool) : (if survives N U x then (1 : ℝ) else 0) =
      ∏ i ∈ U, alive (N i) x ^ a i := by
    by_cases h : survives N U x
    · rw [ite_eq_left h]
      exact (prod_eq_one fun i hi ↦ by simp [alive, h i hi]).symm
    · rw [ite_eq_right h]
      unfold survives at h
      push Not at h
      obtain ⟨i, hi, hc⟩ := h
      exact (prod_eq_zero hi (by simp [alive, hc, zero_rpow (ha i).ne'])).symm
  simp_rw [he]
  refine hf.trans ?_
  rw [mul_comm, exp_natCast_mul, ← prod_const]
  refine prod_le_prod₀ (fun i _ ↦ rpow_nonneg
    (sum_nonneg (fun x _ ↦ mul_nonneg (productWeight_nonneg (coin_nonneg hp h1) x)
      (alive_nonneg (N i) x))) _) ?_
  intro i hi
  have h := pow_le_pow_of_le_one hp h1 (hout i hi)
  have h' := pow_le_one₀ hp h1 (n := (N i).card)
  rw [sum_alive, neg_div', div_eq_mul_one_div, exp_mul]
  exact rpow_le_rpow (sub_nonneg.mpr h') ((sub_le_sub_left h 1).trans
    (one_sub_le_exp_neg _)) (ha i).le

end Reliability
