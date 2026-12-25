/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KolmogorovConverse
import FTQCLean.ForMathlib.Combinatorics.LevyInequality
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Doob's weak-type and exponential maximal inequalities

For partial sums `S_k = ∑_{i < k} φᵢ(xᵢ)` of independent centred summands under a product law:

* `doob_weak`: **Doob's maximal inequality** for the submartingale `|S_k|`:
  `λ Pr[max_{k ≤ n} |S_k| ≥ λ] ≤ 𝔼[|S_n| ; max_{k ≤ n} |S_k| ≥ λ] ≤ 𝔼|S_n|`.
* `exp_maximal`: **exponential maximal inequality**: for `θ ≥ 0`,
  `Pr[max_{k ≤ n} S_k ≥ t] ≤ e^{-θ t} 𝔼 e^{θ S_n}`.

**Proofs.** Decompose along the first-passage events `A_k`. For `doob_weak`,
`𝔼[1_{A_k} |S_k|] = 𝔼[1_{A_k} σ_k S_n] ≤ 𝔼[1_{A_k} |S_n|]` with `σ_k = sign S_k`, by
orthogonality of increments. For `exp_maximal`, independence gives
`𝔼[1_{A_k} e^{θ S_n}] = 𝔼[1_{A_k} e^{θ S_k}] 𝔼 e^{θ (S_n - S_k)}` and
`𝔼 e^{θ (S_n - S_k)} ≥ 1 + θ 𝔼 (S_n - S_k) = 1`.
-/

open Finset EfronStein KolmogorovMaximal Etemadi Ottaviani

namespace DoobWeak

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

theorem E_smul (a : ℝ) (g : (Fin n → α) → ℝ) : E r (fun x => a * g x) = a * E r g := by
  simp only [E, mul_sum]; exact sum_congr rfl fun x _ => by ring

theorem E_increment (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ) (hφ : ∀ i, ∑ c, r c * φ i c = 0)
    (k : ℕ) : E r (fun x => S φ n x - S φ k x) = 0 := by
  have := E_mul_increment hr1 φ hφ (k := k) (fun _ => (1 : ℝ)) fun _ _ _ _ => rfl
  simpa only [one_mul] using this

open Classical in
/-- **Doob's maximal inequality** for `|S_k|`. -/
theorem doob_weak (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (l : ℝ) :
    l * E r (fun x => if ∃ k ≤ n, l ≤ |S φ k x| then 1 else 0) ≤
      E r (fun x => (if ∃ k ≤ n, l ≤ |S φ k x| then 1 else 0) * |S φ n x|) := by
  set A : ℕ → (Fin n → α) → ℝ := fun k x => if first φ l k x then 1 else 0
  have hA0 : ∀ k x, 0 ≤ A k x := fun k x => by simp only [A]; split_ifs <;> norm_num
  -- the maximal indicator is the sum of the first-passage indicators
  have hsum : ∀ x, (if ∃ k ≤ n, l ≤ |S φ k x| then (1 : ℝ) else 0) =
      ∑ k ∈ range (n + 1), A k x := by
    intro x
    refine le_antisymm (one_le_sum_first φ l x) ?_
    split_ifs with h
    · exact sum_first_le_one φ l (n + 1) x
    · refine (sum_eq_zero fun k hk => ?_).le
      simp only [A]
      rw [ite_eq_right_iff]
      intro hf
      exact absurd ⟨k, Nat.lt_succ_iff.mp (mem_range.mp hk), hf.1⟩ h
  have hpiece : ∀ k, l * E r (A k) ≤ E r (fun x => A k x * |S φ n x|) := by
    intro k
    set σ : (Fin n → α) → ℝ := fun x => if 0 ≤ S φ k x then 1 else -1
    have h1 : ∀ x, l * A k x ≤ A k x * σ x * S φ k x := by
      intro x
      simp only [A, σ]
      split_ifs with h1 h2
      · have := h1.1; rw [abs_of_nonneg h2] at this; linarith
      · push Not at h2; have := h1.1; rw [abs_of_neg h2] at this; linarith
      · simp
      · simp
    have h2 : ∀ x, A k x * σ x * S φ n x ≤ A k x * |S φ n x| := by
      intro x
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hA0 k x)
      simp only [σ]
      split_ifs
      · simpa using le_abs_self (S φ n x)
      · simpa using neg_le_abs (S φ n x)
    have hdep : ∀ i : Fin n, k ≤ i → ∀ x c, A k (Function.update x i c) *
        σ (Function.update x i c) = A k x * σ x := by
      intro i hi x c
      have : first φ l k (Function.update x i c) ↔ first φ l k x :=
        first_congr φ l k _ _ fun j hj => by
          rw [Function.update_of_ne (by intro h; subst h; omega)]
      simp only [A, σ, this, S_update φ hi x c]
    have o := E_mul_increment hr1 φ hφ (k := k) (fun x => A k x * σ x) hdep
    have e : E r (fun x => A k x * σ x * S φ n x) = E r (fun x => A k x * σ x * S φ k x) := by
      have : (fun x => A k x * σ x * S φ n x) = fun x =>
          A k x * σ x * S φ k x + A k x * σ x * (S φ n x - S φ k x) := by
        funext x; ring
      rw [this, E_add, o, add_zero]
    calc l * E r (A k) = E r (fun x => l * A k x) := (E_smul l (A k)).symm
      _ ≤ E r (fun x => A k x * σ x * S φ k x) := E_mono hr0 h1
      _ = E r (fun x => A k x * σ x * S φ n x) := e.symm
      _ ≤ _ := E_mono hr0 h2
  calc l * E r (fun x => if ∃ k ≤ n, l ≤ |S φ k x| then 1 else 0)
      = ∑ k ∈ range (n + 1), l * E r (A k) := by
        rw [← mul_sum, ← E_sum]; congr 1; congr 1; funext x; exact hsum x
    _ ≤ ∑ k ∈ range (n + 1), E r (fun x => A k x * |S φ n x|) := sum_le_sum fun k _ => hpiece k
    _ = _ := by
        rw [← E_sum]; congr 1; funext x; rw [hsum x, sum_mul]

open Classical in
/-- Doob's inequality, weakened: `λ Pr[max_{k ≤ n} |S_k| ≥ λ] ≤ 𝔼|S_n|`. -/
theorem doob_weak' (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (l : ℝ) :
    l * E r (fun x => if ∃ k ≤ n, l ≤ |S φ k x| then 1 else 0) ≤ E r (fun x => |S φ n x|) :=
  (doob_weak hr0 hr1 φ hφ l).trans <| E_mono hr0 fun x => by
    split_ifs <;> simp [abs_nonneg]

open Classical in
/-- **Exponential maximal inequality**: `Pr[max_{k ≤ n} S_k ≥ t] ≤ e^{-θt} 𝔼 e^{θ S_n}`. -/
theorem exp_maximal (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (t : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    E r (fun x => if ∃ k ≤ n, t ≤ S φ k x then 1 else 0) ≤
      Real.exp (-(θ * t)) * E r (fun x => Real.exp (θ * S φ n x)) := by
  set A : ℕ → (Fin n → α) → ℝ := fun k x => if t ≤ S φ k x ∧ ∀ j < k, S φ j x < t then 1 else 0
  have hA0 : ∀ k x, 0 ≤ A k x := fun k x => by simp only [A]; split_ifs <;> norm_num
  have hcover : ∀ x, (if ∃ k ≤ n, t ≤ S φ k x then (1 : ℝ) else 0) ≤
      ∑ k ∈ range (n + 1), A k x := by
    intro x
    split_ifs with h
    · have hk : Nat.find h ≤ n ∧ t ≤ S φ (Nat.find h) x := Nat.find_spec h
      have hf : t ≤ S φ (Nat.find h) x ∧ ∀ j < Nat.find h, S φ j x < t :=
        ⟨hk.2, fun j hj => by
          have := Nat.find_min h hj
          push Not at this
          exact this (by omega)⟩
      have := single_le_sum (f := fun j => A j x) (fun j _ => hA0 j x)
        (mem_range.mpr (Nat.lt_succ_of_le hk.1))
      have hAk : A (Nat.find h) x = 1 := by
        simp only [A]; rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
      calc (1 : ℝ) = A (Nat.find h) x := hAk.symm
        _ ≤ _ := this
    · exact sum_nonneg fun j _ => hA0 j x
  have hdisj : ∀ x, ∑ k ∈ range (n + 1), A k x ≤ 1 := by
    intro x
    by_contra hgt
    push Not at hgt
    have : 1 < #((range (n + 1)).filter fun k => t ≤ S φ k x ∧ ∀ j < k, S φ j x < t) := by
      simp only [A] at hgt
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one] at hgt
      exact_mod_cast hgt
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp this
    simp only [mem_filter] at hu hv
    rcases lt_or_gt_of_ne huv with h' | h'
    · exact absurd hu.2.1 (not_le.mpr (hv.2.2 u h'))
    · exact absurd hv.2.1 (not_le.mpr (hu.2.2 v h'))
  have hpiece : ∀ k, E r (A k) ≤
      Real.exp (-(θ * t)) * E r (fun x => A k x * Real.exp (θ * S φ n x)) := by
    intro k
    -- `𝔼 e^{θ(S_n - S_k)} ≥ 1`
    have hge : 1 ≤ E r (fun x => Real.exp (θ * (S φ n x - S φ k x))) := by
      have h := E_mono hr0 (f := fun x => 1 + θ * (S φ n x - S φ k x))
        (g := fun x => Real.exp (θ * (S φ n x - S φ k x)))
        fun x => by have := Real.add_one_le_exp (θ * (S φ n x - S φ k x)); linarith
      rw [E_add, E_const hr1, E_smul, E_increment hr1 φ hφ k, mul_zero, add_zero] at h
      exact h
    have hind := E_mul_of_disjoint hr1 {i | (i : ℕ) < k}
      (fun x => A k x * Real.exp (θ * S φ k x)) (fun x => Real.exp (θ * (S φ n x - S φ k x)))
      (fun x y hxy => by
        have hS : S φ k x = S φ k y := sum_congr rfl fun i hi => by
          rw [hxy i (by simp only [mem_filter] at hi; simp only [Set.mem_ofPred_eq]; omega)]
        have : (t ≤ S φ k x ∧ ∀ j < k, S φ j x < t) ↔ (t ≤ S φ k y ∧ ∀ j < k, S φ j y < t) :=
          LevyInequality.first_up_congr φ t k x y hxy
        simp only [A, this]; rw [hS])
      (fun x y hxy => by simp only [sub_congr φ k x y hxy])
    have e : (fun x => A k x * Real.exp (θ * S φ n x)) = fun x =>
        A k x * Real.exp (θ * S φ k x) * Real.exp (θ * (S φ n x - S φ k x)) := by
      funext x; rw [mul_assoc, ← Real.exp_add]; ring_nf
    rw [e, hind]
    have hpt : ∀ x, Real.exp (θ * t) * A k x ≤ A k x * Real.exp (θ * S φ k x) := by
      intro x
      simp only [A]
      split_ifs with h
      · rw [one_mul, mul_comm, one_mul]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.1 hθ)
      · simp
    have h1 := E_mono hr0 hpt
    rw [E_smul] at h1
    have hE0 : 0 ≤ E r (fun x => A k x * Real.exp (θ * S φ k x)) :=
      E_nonneg hr0 fun x => mul_nonneg (hA0 k x) (Real.exp_pos _).le
    have hexp : Real.exp (-(θ * t)) * Real.exp (θ * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc E r (A k) = Real.exp (-(θ * t)) * (Real.exp (θ * t) * E r (A k)) := by
          rw [← mul_assoc, hexp, one_mul]
      _ ≤ Real.exp (-(θ * t)) * E r (fun x => A k x * Real.exp (θ * S φ k x)) := by
          gcongr
      _ ≤ Real.exp (-(θ * t)) * (E r (fun x => A k x * Real.exp (θ * S φ k x)) *
            E r (fun x => Real.exp (θ * (S φ n x - S φ k x)))) := by
          gcongr
          exact le_mul_of_one_le_right hE0 hge
  calc E r (fun x => if ∃ k ≤ n, t ≤ S φ k x then 1 else 0)
      ≤ ∑ k ∈ range (n + 1), E r (A k) := by rw [← E_sum]; exact E_mono hr0 hcover
    _ ≤ ∑ k ∈ range (n + 1),
          Real.exp (-(θ * t)) * E r (fun x => A k x * Real.exp (θ * S φ n x)) :=
        sum_le_sum fun k _ => hpiece k
    _ = Real.exp (-(θ * t)) *
          E r (fun x => (∑ k ∈ range (n + 1), A k x) * Real.exp (θ * S φ n x)) := by
        rw [← mul_sum, ← E_sum]; congr 2; funext x; rw [sum_mul]
    _ ≤ _ := by
        gcongr
        refine E_mono hr0 fun x => ?_
        have := hdisj x
        have := (Real.exp_pos (θ * S φ n x)).le
        nlinarith

end DoobWeak
