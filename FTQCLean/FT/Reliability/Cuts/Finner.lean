/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Cuts.ProductWeights
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The finite product inequality of Finner

Each nonnegative function depends only on specified coordinates in a finite
product probability space. If the sum of its exponents and those of the other
functions using the same coordinate is at most one, the expectation of the
product of the powers is at most the product of the powers of the expectations.

The proof treats one coordinate at a time. The one-coordinate result follows
from the arithmetic-geometric mean inequality. Neither independence of the
functions nor disjointness of their coordinate sets is needed.
-/

namespace Reliability

open Finset Real Function

variable {I R G : Type*}

private theorem geometric_subprob {s : Finset I} {a z : I → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hs : ∑ i ∈ s, a i ≤ 1) (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ^ a i ≤ 1 - (∑ i ∈ s, a i) + ∑ i ∈ s, a i * z i := by
  let A := fun i : Option I ↦ i.elim (1 - ∑ j ∈ s, a j) a
  let Z := fun i : Option I ↦ i.elim 1 z
  have ha' (i : Option I) (hi : i ∈ insertNone s) : 0 ≤ A i := by
    cases i with
    | none => exact sub_nonneg.mpr hs
    | some j => exact ha j (by simpa using hi)
  have hz' (i : Option I) (hi : i ∈ insertNone s) : 0 ≤ Z i := by
    cases i with
    | none => exact zero_le_one
    | some j => exact hz j (by simpa using hi)
  have hsum : ∑ i ∈ insertNone s, A i = 1 := by
    rw [sum_insertNone]
    exact sub_add_cancel _ _
  have h := geom_mean_le_arith_mean_weighted (insertNone s) A Z ha' hsum hz'
  rw [prod_insertNone, sum_insertNone] at h
  simpa [Z, A] using h

variable [Fintype R]

/-- Hölder in one variable with nonnegative, possibly vanishing weights. -/
theorem one_coordinate {s : Finset I} {a : I → ℝ} {μ : R → ℝ} {f : I → R → ℝ}
    (ha : ∀ i ∈ s, 0 < a i) (hs : ∑ i ∈ s, a i ≤ 1)
    (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (hf : ∀ i ∈ s, ∀ x, 0 ≤ f i x) :
    ∑ x, μ x * ∏ i ∈ s, f i x ^ a i ≤
      ∏ i ∈ s, (∑ x, μ x * f i x) ^ a i := by
  classical
  let b := fun i ↦ ∑ x, μ x * f i x
  have hb (i : I) (hi : i ∈ s) : 0 ≤ b i :=
    sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (hf i hi x)
  by_cases hp : ∀ i ∈ s, 0 < b i
  · have hpos : 0 < ∏ i ∈ s, b i ^ a i :=
      prod_pos fun i hi ↦ rpow_pos_of_pos (hp i hi) _
    apply (div_le_one hpos).mp
    rw [sum_div]
    let t := ∑ i ∈ s, a i
    have hu (x : R) :
        (μ x * ∏ i ∈ s, f i x ^ a i) / (∏ i ∈ s, b i ^ a i) ≤
          μ x * (1 - t + ∑ i ∈ s, a i * (f i x / b i)) := by
      rw [mul_div_assoc, ← prod_div_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (hμ x)
      refine le_trans (le_of_eq ?_) (geometric_subprob (z := fun i ↦ f i x / b i)
        (fun i hi ↦ (ha i hi).le) hs (fun i hi ↦ div_nonneg (hf i hi x) (hb i hi)))
      exact prod_congr rfl fun i hi ↦ (div_rpow (hf i hi x) (hb i hi) (a i)).symm
    refine (sum_le_sum (s := univ) (fun x _ ↦ hu x)).trans_eq ?_
    simp_rw [mul_add, mul_sum]
    rw [sum_add_distrib, ← sum_mul, h1, one_mul, sum_comm]
    have he (i : I) (hi : i ∈ s) : ∑ x, μ x * (a i * (f i x / b i)) = a i := by
      simp_rw [mul_left_comm (μ _) (a i), ← mul_sum, ← mul_div_assoc, ← sum_div]
      rw [show (∑ x, μ x * f i x) = b i from rfl, div_self (hp i hi).ne', mul_one]
    rw [sum_congr rfl he]
    exact sub_add_cancel _ _
  · push Not at hp
    obtain ⟨i, hi, hni⟩ := hp
    have hz : b i = 0 := le_antisymm hni (hb i hi)
    have hzero := (sum_eq_zero_iff_of_nonneg
      (s := univ) (fun x _ ↦ mul_nonneg (hμ x) (hf i hi x))).mp hz
    have hz' : ∏ j ∈ s, b j ^ a j = 0 :=
      prod_eq_zero hi (by rw [hz, zero_rpow (ha i hi).ne'])
    change _ ≤ ∏ j ∈ s, b j ^ a j
    rw [hz']
    refine le_of_eq (sum_eq_zero fun x _ ↦ ?_)
    rcases mul_eq_zero.mp (hzero x (mem_univ x)) with h | h
    · rw [h, zero_mul]
    · have hprod : ∏ j ∈ s, f j x ^ a j = 0 :=
        prod_eq_zero hi (by rw [h, zero_rpow (ha i hi).ne'])
      rw [hprod, mul_zero]

variable [DecidableEq G] [Fintype G]

/-- Product weights have unit mass when each individual weight does. -/
theorem sum_mass {μ : G → R → ℝ} (h1 : ∀ j, ∑ r, μ j r = 1) :
    ∑ x, mass μ x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum μ]
  simp [h1]

/-- Average again in one coordinate. -/
theorem resample {μ : G → R → ℝ} (h1 : ∀ j, ∑ r, μ j r = 1) (j : G)
    (g : (G → R) → ℝ) :
    ∑ x, mass μ x * g x = ∑ x, mass μ x * ∑ r, μ j r * g (update x j r) := by
  rw [sum_mass_change (w := μ) (fun _ _ ↦ rfl) (h1 j) g]
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

omit [Fintype G] in
private theorem integrate_coordinate {s : Finset I} {N : I → Finset G}
    {a : I → ℝ} {μ : G → R → ℝ} {f : I → (G → R) → ℝ}
    (j : G) (x : G → R) (ha : ∀ i ∈ s, 0 < a i)
    (hs : ∑ i ∈ s with j ∈ N i, a i ≤ 1) (hμ : ∀ j r, 0 ≤ μ j r)
    (h1 : ∀ j, ∑ r, μ j r = 1) (hf : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hind : ∀ i ∈ s, j ∉ N i → ∀ r, f i (update x j r) = f i x) :
    ∑ r, μ j r * (∏ i ∈ s, f i (update x j r) ^ a i) ≤
      ∏ i ∈ s, (∑ r, μ j r * f i (update x j r)) ^ a i := by
  let t := s.filter fun i ↦ j ∈ N i
  let u := s.filter fun i ↦ j ∉ N i
  let C := ∏ i ∈ u, f i x ^ a i
  have hc : 0 ≤ C :=
    prod_nonneg fun i hi ↦ rpow_nonneg (hf i (mem_filter.mp hi).1 x) _
  have hx (r : R) : ∏ i ∈ s, f i (update x j r) ^ a i =
      (∏ i ∈ t, f i (update x j r) ^ a i) * C := by
    rw [← prod_filter_mul_prod_filter_not s (fun i ↦ j ∈ N i)]
    refine congrArg (fun z ↦ _ * z) (prod_congr rfl fun i hi ↦ ?_)
    obtain ⟨his, hi⟩ := mem_filter.mp hi
    rw [hind i his hi r]
  have hc' : ∏ i ∈ u, (∑ r, μ j r * f i (update x j r)) ^ a i = C := by
    refine prod_congr rfl fun i hi ↦ ?_
    obtain ⟨his, hi⟩ := mem_filter.mp hi
    simp_rw [hind i his hi, ← sum_mul, h1, one_mul]
  simp_rw [hx, ← mul_assoc, ← sum_mul]
  rw [← prod_filter_mul_prod_filter_not s (fun i ↦ j ∈ N i), hc']
  refine mul_le_mul_of_nonneg_right ?_ hc
  exact one_coordinate (f := fun i r ↦ f i (update x j r))
    (fun i hi ↦ ha i (mem_filter.mp hi).1) hs (hμ j) (h1 j)
    (fun i hi r ↦ hf i (mem_filter.mp hi).1 _)

private theorem finner_aux [Nonempty R] {s : Finset I} {N : I → Finset G}
    {a : I → ℝ} {μ : G → R → ℝ} (ha : ∀ i ∈ s, 0 < a i)
    (hs : ∀ j, ∑ i ∈ s with j ∈ N i, a i ≤ 1) (hμ : ∀ j r, 0 ≤ μ j r)
    (h1 : ∀ j, ∑ r, μ j r = 1) (J : Finset G) (f : I → (G → R) → ℝ)
    (hf : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hloc : ∀ i ∈ s, ∀ x y, (∀ j ∈ J, j ∈ N i → x j = y j) → f i x = f i y) :
    ∑ x, mass μ x * (∏ i ∈ s, f i x ^ a i) ≤
      ∏ i ∈ s, (∑ x, mass μ x * f i x) ^ a i := by
  induction J using Finset.induction_on generalizing f with
  | empty =>
    let y := fun _ : G ↦ Classical.arbitrary R
    have hc (i : I) (hi : i ∈ s) (x : G → R) : f i x = f i y :=
      hloc i hi x y (fun _ hj ↦ (notMem_empty _ hj).elim)
    have hprod (x : G → R) : ∏ i ∈ s, f i x ^ a i = ∏ i ∈ s, f i y ^ a i :=
      prod_congr rfl fun i hi ↦ by rw [hc i hi x]
    have hm (i : I) (hi : i ∈ s) : ∑ x, mass μ x * f i x = f i y := by
      have hh := sum_congr (s₁ := univ) rfl fun x _ ↦
        congrArg (fun z ↦ mass μ x * z) (hc i hi x)
      rw [hh, ← sum_mul, sum_mass h1, one_mul]
    rw [show (∑ x, mass μ x * ∏ i ∈ s, f i x ^ a i) =
      ∑ x, mass μ x * ∏ i ∈ s, f i y ^ a i from
        sum_congr rfl fun x _ ↦ congrArg (fun z ↦ mass μ x * z) (hprod x)]
    rw [← sum_mul, sum_mass h1, one_mul]
    exact le_of_eq (prod_congr rfl fun i hi ↦ by rw [hm i hi])
  | @insert j J hj ih =>
    let g := fun i x ↦ ∑ r, μ j r * f i (update x j r)
    have hg (i : I) (hi : i ∈ s) (x : G → R) : 0 ≤ g i x :=
      sum_nonneg fun r _ ↦ mul_nonneg (hμ j r) (hf i hi _)
    have hl (i : I) (hi : i ∈ s) (x y : G → R)
        (he : ∀ l ∈ J, l ∈ N i → x l = y l) : g i x = g i y := by
      refine sum_congr rfl fun r _ ↦ congrArg (fun z ↦ μ j r * z) (hloc i hi _ _ ?_)
      intro l hl hli
      rcases mem_insert.mp hl with h | h
      · subst l
        simp
      · have hne := ne_of_mem_of_not_mem h hj
        rw [update_of_ne hne, update_of_ne hne, he l h hli]
    have heq : ∏ i ∈ s, (∑ x, mass μ x * f i x) ^ a i =
        ∏ i ∈ s, (∑ x, mass μ x * g i x) ^ a i :=
      prod_congr rfl fun i _ ↦ congrArg (fun t : ℝ ↦ t ^ a i) (resample h1 j (f i))
    rw [heq, resample h1 j (fun x ↦ ∏ i ∈ s, f i x ^ a i)]
    refine (sum_le_sum (s := univ) ?_).trans (ih g hg hl)
    intro x _
    refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg hμ x)
    refine integrate_coordinate j x ha (hs j) hμ h1 hf ?_
    intro i hi hji r
    refine hloc i hi _ _ fun l _ hli ↦ update_of_ne ?_ _ _
    exact fun h ↦ hji (h ▸ hli)

/-- Finite form of Finner (1992), Theorem 2.1. The positive weights give a
fractional matching on the sets of coordinates used. -/
theorem finner [Nonempty R] {s : Finset I} {N : I → Finset G}
    {a : I → ℝ} {μ : G → R → ℝ} (ha : ∀ i ∈ s, 0 < a i)
    (hs : ∀ j, ∑ i ∈ s with j ∈ N i, a i ≤ 1) (hμ : ∀ j r, 0 ≤ μ j r)
    (h1 : ∀ j, ∑ r, μ j r = 1) (f : I → (G → R) → ℝ)
    (hf : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hloc : ∀ i ∈ s, ∀ x y, (∀ j ∈ N i, x j = y j) → f i x = f i y) :
    ∑ x, mass μ x * (∏ i ∈ s, f i x ^ a i) ≤
      ∏ i ∈ s, (∑ x, mass μ x * f i x) ^ a i :=
  finner_aux ha hs hμ h1 univ f hf fun i hi x y hh ↦
    hloc i hi x y fun j hj ↦ hh j (mem_univ _) hj


end Reliability
