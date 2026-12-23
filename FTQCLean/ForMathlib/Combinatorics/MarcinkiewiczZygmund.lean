/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.FourthMoment

/-!
# The Marcinkiewicz–Zygmund inequality at `p = 4`

For partial sums `S_j = ∑_{i < j} φᵢ(xᵢ)` of independent centred summands under a product law,
let `Q_j = ∑_{i < j} φᵢ(xᵢ)²` be the square function. Then

* `three_E_Q_sq_sub`: the exact identity `3 𝔼 Q_j² - 𝔼 S_j⁴ = 2 ∑_{i < j} 𝔼 φᵢ⁴`;
* `E_pow_four_le`: `𝔼 S_j⁴ ≤ 3 𝔼 Q_j²`;
* `E_Q_sq_le`: `𝔼 Q_j² ≤ 𝔼 S_j⁴`;
* `khintchine_four`: for summands with `|φᵢ| ≡ |aᵢ|` (e.g. Rademacher sums `∑ aᵢ εᵢ`),
  `𝔼 S_n⁴ = 3 (∑ aᵢ²)² - 2 ∑ aᵢ⁴`, the sharp `L⁴` Khintchine identity.

These are the `p = 4` cases of the Marcinkiewicz–Zygmund (equivalently, Burkholder) square
function inequalities `𝔼 Q^{p/2} ≍_p 𝔼 |S|^p`, with the optimal constants `1` and `3`.
-/

open Finset EfronStein KolmogorovMaximal HoffmannJorgensen HajekRenyi DoobWeak FourthMoment

namespace MarcinkiewiczZygmund

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

/-- The square function `Q_j = ∑_{i < j} φᵢ(xᵢ)²`. -/
def Q (φ : Fin n → α → ℝ) (j : ℕ) (x : Fin n → α) : ℝ := S (fun i c => φ i c ^ 2) j x

theorem E_Q (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ) (j : ℕ) :
    E r (fun x => Q φ j x) = ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < j), v r φ i := by
  simp only [Q, S]
  rw [E_sum]
  refine sum_congr rfl fun i _ => ?_
  have := KolmogorovMaximal.E_mul_coord hr1 i (fun _ => (1 : ℝ)) (fun _ _ => rfl)
    (fun c => φ i c ^ 2)
  simp only [one_mul] at this
  rw [this, E_const hr1, one_mul]; rfl

omit [Fintype α] in
theorem Q_succ (φ : Fin n → α → ℝ) {j : ℕ} (hj : j < n) (x : Fin n → α) :
    Q φ (j + 1) x = Q φ j x + φ ⟨j, hj⟩ (x ⟨j, hj⟩) ^ 2 :=
  S_succ (fun i c => φ i c ^ 2) hj x

/-- The square-function recursion `𝔼 Q_{j+1}² = 𝔼 Q_j² + 2 𝔼 Q_j · v_j + μ_j`. -/
theorem E_Q_sq_succ (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ) {j : ℕ} (hjn : j < n) :
    E r (fun x => Q φ (j + 1) x ^ 2) = E r (fun x => Q φ j x ^ 2) +
      2 * E r (fun x => Q φ j x) * v r φ ⟨j, hjn⟩ + μ r φ ⟨j, hjn⟩ := by
  set i : Fin n := ⟨j, hjn⟩
  have hinv : ∀ (m : ℕ) (x : Fin n → α) (c : α),
      Q φ j (Function.update x i c) ^ m = Q φ j x ^ m := fun m x c => by
    simp only [Q]
    rw [S_update _ (show j ≤ (i : ℕ) from le_rfl) x c]
  have key : ∀ (a : ℝ) (m p : ℕ), E r (fun x => a * Q φ j x ^ m * φ i (x i) ^ p) =
      a * E r (fun x => Q φ j x ^ m) * ∑ c, r c * φ i c ^ p := by
    intro a m p
    have := KolmogorovMaximal.E_mul_coord hr1 i (fun x => a * Q φ j x ^ m)
      (fun x c => by simp only [hinv]) (fun c => φ i c ^ p)
    rw [this, E_smul]
  have e : (fun x => Q φ (j + 1) x ^ 2) = fun x =>
      1 * Q φ j x ^ 2 * φ i (x i) ^ 0 + (2 * Q φ j x ^ 1 * φ i (x i) ^ 2 +
        1 * Q φ j x ^ 0 * φ i (x i) ^ 4) := by
    funext x; rw [Q_succ φ hjn]; ring
  rw [e, E_add, E_add, key, key, key]
  simp only [pow_zero, mul_one, pow_one, one_mul]
  rw [E_const hr1, hr1]
  simp only [v, μ, i]
  ring

/-- The exact identity `3 𝔼 Q_j² - 𝔼 S_j⁴ = 2 ∑_{i < j} μᵢ`, together with the monotonicity
`𝔼 Q_j² ≤ 𝔼 S_j⁴`. -/
theorem three_E_Q_sq_sub (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (j : ℕ) (hj : j ≤ n) :
    3 * E r (fun x => Q φ j x ^ 2) - E r (fun x => S φ j x ^ 4) =
        2 * ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < j), μ r φ i ∧
      E r (fun x => Q φ j x ^ 2) ≤ E r (fun x => S φ j x ^ 4) := by
  induction j with
  | zero => simp [S_zero, Q, E]
  | succ j ih =>
    have hjn : j < n := by omega
    have hfil : univ.filter (fun i : Fin n => (i : ℕ) < j + 1) =
        insert ⟨j, hjn⟩ (univ.filter fun i : Fin n => (i : ℕ) < j) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [E_pow_four_succ hr1 φ hφ hjn, E_Q_sq_succ hr1 φ hjn, hfil, sum_insert (by simp),
      E_Q hr1, ← E_sq_S hr1 φ hφ j (by omega)]
    have hv : 0 ≤ v r φ ⟨j, hjn⟩ := sum_nonneg fun c _ => mul_nonneg (hr0 c) (sq_nonneg _)
    have hS : 0 ≤ E r (fun x => S φ j x ^ 2) :=
      (E_const hr1 (0 : ℝ)).symm.le.trans (E_mono hr0 fun x => sq_nonneg _)
    constructor
    · linarith
    · nlinarith [mul_nonneg hS hv]

/-- **Marcinkiewicz–Zygmund, upper bound at `p = 4`**: `𝔼 S_j⁴ ≤ 3 𝔼 Q_j²`. -/
theorem E_pow_four_le_three (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (j : ℕ) (hj : j ≤ n) :
    E r (fun x => S φ j x ^ 4) ≤ 3 * E r (fun x => Q φ j x ^ 2) := by
  have h := (three_E_Q_sq_sub hr0 hr1 φ hφ j hj).1
  have : 0 ≤ ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < j), μ r φ i :=
    sum_nonneg fun i _ => sum_nonneg fun c _ => mul_nonneg (hr0 c) (by positivity)
  linarith

/-- **Marcinkiewicz–Zygmund, lower bound at `p = 4`**: `𝔼 Q_j² ≤ 𝔼 S_j⁴`. -/
theorem E_Q_sq_le (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (j : ℕ) (hj : j ≤ n) :
    E r (fun x => Q φ j x ^ 2) ≤ E r (fun x => S φ j x ^ 4) :=
  (three_E_Q_sq_sub hr0 hr1 φ hφ j hj).2

/-- **Khintchine's identity in `L⁴`**: if every summand has constant modulus `|φᵢ| = |aᵢ|`
(as for a Rademacher sum `∑ aᵢ εᵢ`), then `𝔼 S_n⁴ = 3 (∑ aᵢ²)² - 2 ∑ aᵢ⁴`. -/
theorem khintchine_four (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (a : Fin n → ℝ) (ha : ∀ i c, φ i c ^ 2 = a i ^ 2) :
    E r (fun x => S φ n x ^ 4) = 3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4 := by
  have h := (three_E_Q_sq_sub hr0 hr1 φ hφ n le_rfl).1
  have hfil : univ.filter (fun i : Fin n => (i : ℕ) < n) = univ := by ext i; simp
  have hQ : ∀ x, Q φ n x = ∑ i, a i ^ 2 := fun x => by
    simp only [Q, S, hfil, ha]
  have hμ : ∀ i, μ r φ i = a i ^ 4 := fun i => by
    simp only [μ]
    have : ∀ c, φ i c ^ 4 = a i ^ 4 := fun c => by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ha, ← pow_mul]
    simp only [this, ← sum_mul, hr1, one_mul]
  simp only [hQ, hfil, hμ, E_const hr1] at h
  linarith

end MarcinkiewiczZygmund
