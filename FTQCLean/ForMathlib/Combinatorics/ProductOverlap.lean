/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.ProductApprox

/-!
# Overlap tests on a product probability space

A signed local average of each test vector is close to the global
mean on a set of mass at least one half. The squared mean score is
then controlled by any one pair of points in this set, via overlaps
of the original tests in their Hamming neighbourhoods.
-/

open Finset EfronStein SignedCube

namespace ProductApprox

variable {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] {n t : ℕ} {r : Ω → ℝ}

omit [DecidableEq Ω] in
private theorem half (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1)
    {g : (Fin n → Ω) → ℝ} (hg : ∀ x, 0 ≤ g x) {K : ℝ} (hK : 0 < K) (he : E r g ≤ K) :
    1 / 2 ≤ ∑ x ∈ univ.filter (fun x => g x ≤ 2 * K), ∏ i, r (x i) := by
  have h (x : Fin n → Ω) :
      2 * K ≤ g x + 2 * K * if g x ≤ 2 * K then 1 else 0 := by
    split <;> linarith [hg x]
  have hm := E_mono hr h
  rw [E_const h1, E_add, E_smul] at hm
  simp only [E, mul_ite, mul_one, mul_zero, ← sum_filter] at hm
  apply le_of_mul_le_mul_left _ hK
  unfold E at he
  linarith only [hm, he]

private noncomputable def localMean (r : Ω → ℝ) (t : ℕ) (u : (Fin n → Ω) → I → ℝ)
    (x : Fin n → Ω) (i : I) : ℝ :=
  ∑ v, weight r t x v * u v i

private theorem local_pair (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1) (ht : t ≤ n)
    (u : (Fin n → Ω) → I → ℝ) {x y : Fin n → Ω} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ v w, hammingDist x v ≤ t → hammingDist y w ≤ t →
      |∑ i, u v i * u w i| ≤ B) :
    ∑ i, localMean r t u x i * localMean r t u y i ≤ (24 ^ t) ^ 2 * B := by
  have he : ∑ i, localMean r t u x i * localMean r t u y i =
      ∑ w, ∑ v, weight r t x v * weight r t y w * ∑ i, u v i * u w i := by
    simp only [localMean, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring
  rw [he]
  calc
    _ ≤ ∑ w, ∑ v, |weight r t x v| * |weight r t y w| * B := by
      refine sum_le_sum fun w _ => sum_le_sum fun v _ => ?_
      by_cases hx : weight r t x v = 0
      · simp [hx]
      by_cases hy : weight r t y w = 0
      · simp [hy]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hp v w (radius hx) (radius hy)) (by positivity)
    _ ≤ _ := by
      simp_rw [← sum_mul, ← mul_sum]
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (row_le hr h1 ht x) (row_le hr h1 ht y)
        (sum_nonneg fun w _ => abs_nonneg _) (by positivity)) hB

omit [DecidableEq Ω] in
private theorem mean_sq (v : I → ℝ) (u : (Fin n → Ω) → I → ℝ)
    (hv : ∑ i, v i ^ 2 ≤ 1) :
    E r (fun x => ∑ i, v i * u x i) ^ 2 ≤ ∑ i, E r (fun x => u x i) ^ 2 := by
  rw [E_sum]
  simp_rw [E_smul]
  exact (sum_mul_sq_le_sq_mul_sq univ v (fun i => E r fun x => u x i)).trans
    (mul_le_of_le_one_left (sum_nonneg fun i _ => sq_nonneg _) hv)

private theorem mse_sum (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1) (ht : t ≤ n)
    (u : (Fin n → Ω) → I → ℝ) :
    E r (fun x => ∑ i, (localMean r t u x i - E r (fun y => u y i)) ^ 2) ≤
      error n t ^ 2 * E r (fun x => ∑ i, u x i ^ 2) := by
  rw [E_sum, E_sum, mul_sum]
  exact sum_le_sum fun i _ => mse_le hr h1 ht (fun x => u x i)

/-- **Local overlap principle.** There is a single set of probability
at least one half on which every pair certifies an upper bound on the
mean score. The overlap hypothesis is needed only near the chosen pair. -/
theorem good_set (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1) (ht : t ≤ n)
    {P : (Fin n → Ω) → ℝ} (hP : 0 < E r P)
    (v : I → ℝ) (u : (Fin n → Ω) → I → ℝ) (hv : ∑ i, v i ^ 2 ≤ 1)
    (hs : ∀ x, ∑ i, v i * u x i = P x) (hu : ∀ x, ∑ i, u x i ^ 2 ≤ P x) :
    ∃ s : Finset (Fin n → Ω), 1 / 2 ≤ (∑ x ∈ s, ∏ i, r (x i)) ∧
      ∀ x ∈ s, ∀ y ∈ s, ∀ B : ℝ, 0 ≤ B →
        (∀ a b, hammingDist x a ≤ t → hammingDist y b ≤ t → |∑ i, u a i * u b i| ≤ B) →
          E r P ^ 2 ≤ 2 * (24 ^ t) ^ 2 * B + 4 * error n t ^ 2 * E r P := by
  let m (i : I) := E r fun x => u x i
  let g (x) := ∑ i, (localMean r t u x i - m i) ^ 2
  have he : 0 < error n t := Real.exp_pos _
  have h : E r g ≤ error n t ^ 2 * E r P :=
    (mse_sum hr h1 ht u).trans (mul_le_mul_of_nonneg_left (E_mono hr hu) (sq_nonneg _))
  refine ⟨_, half hr h1 (fun x => sum_nonneg fun i _ => sq_nonneg _) (by positivity) h, ?_⟩
  intro x hx y hy B hB hp
  have hm := mean_sq (r := r) v u hv
  simp_rw [hs] at hm
  have hxy : ∑ i, m i ^ 2 ≤ 2 * (∑ i, localMean r t u x i * localMean r t u y i) +
      g x + g y := by
    simp only [g, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      nlinarith only [sq_nonneg (m i - localMean r t u x i - localMean r t u y i)]
  refine hm.trans (hxy.trans ?_)
  linarith only [(mem_filter.1 hx).2, (mem_filter.1 hy).2, local_pair hr h1 ht u hB hp]

end ProductApprox
