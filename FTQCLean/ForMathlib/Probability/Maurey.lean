/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KolmogorovMaximal
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Maurey's empirical method (approximate Carathéodory)

Let `x = ∑_a r_a v_a` be a convex combination of points `v_a` of a real inner product space.
Sampling `k` indices independently from `r` and averaging approximates `x`:

* `E_eq_avg`: integrating out one coordinate, `𝔼 G = 𝔼[∑_c r_c G(x[j ↦ c])]`;
* `E_norm_sq_sum`: for centred `u` (`∑ r_a u_a = 0`), `𝔼 ‖∑_{i<k} u(xᵢ)‖² = k ∑_a r_a ‖u_a‖²`;
* `exists_le_of_E_le`: a function is at most its mean somewhere;
* `maurey`: **Maurey's lemma**. There are indices `y₁, …, y_k` with
  `‖x - (1/k) ∑ᵢ v_{yᵢ}‖² ≤ (∑_a r_a ‖v_a - x‖²) / k`; in particular `≤ 1/k` when all
  `‖v_a‖ ≤ 1` (`maurey_unit`).

## References
* G. Pisier, *Remarques sur un résultat non publié de B. Maurey*, Séminaire d'analyse
  fonctionnelle (1980–81).
-/

open Finset EfronStein KolmogorovMaximal

namespace Maurey

variable {α : Type*} [Fintype α] {r : α → ℝ} {k : ℕ}

/-- **Integrating out coordinate `j`.** -/
theorem E_eq_avg (hr1 : ∑ c, r c = 1) (j : Fin k) (G : (Fin k → α) → ℝ) :
    E r G = E r (fun x => ∑ c, r c * G (Function.update x j c)) := by
  classical
  have hsplit : ∀ x, G x = ∑ c, G (Function.update x j c) * (if x j = c then 1 else 0) := by
    intro x
    rw [sum_eq_single (x j)]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  have h1 : E r G = ∑ c, E r (fun x => G (Function.update x j c) * (if x j = c then 1 else 0)) := by
    rw [← E_sum]; congr 1; funext x; exact hsplit x
  rw [h1, E_sum]
  refine sum_congr rfl fun c _ => ?_
  have := E_mul_coord hr1 j (fun x => G (Function.update x j c))
    (fun x c' => by simp only [Function.update_idem]) (fun a => if a = c then (1 : ℝ) else 0)
  rw [this]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  simp only [E]
  rw [mul_comm, mul_sum]
  exact sum_congr rfl fun x _ => by ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The second moment of a sum of independent centred vectors. -/
theorem E_norm_sq_sum (hr1 : ∑ c, r c = 1) (u : α → F) (hu : ∑ c, r c • u c = 0) :
    E r (fun x : Fin k → α => ‖∑ i, u (x i)‖ ^ 2) = k * ∑ c, r c * ‖u c‖ ^ 2 := by
  have hexp : ∀ x : Fin k → α, ‖∑ i, u (x i)‖ ^ 2 =
      ∑ i, ∑ j, (inner ℝ (u (x i)) (u (x j)) : ℝ) := by
    intro x
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  simp only [hexp]
  rw [E_sum]
  have hterm : ∀ i j : Fin k, E r (fun x => (inner ℝ (u (x i)) (u (x j)) : ℝ)) =
      if i = j then ∑ c, r c * ‖u c‖ ^ 2 else 0 := by
    intro i j
    rw [E_eq_avg hr1 j]
    split_ifs with hij
    · subst hij
      simp only [Function.update_self, real_inner_self_eq_norm_sq]
      exact E_const hr1 _
    · have : ∀ x : Fin k → α, ∑ c, r c * (inner ℝ (u (Function.update x j c i))
          (u (Function.update x j c j)) : ℝ) = 0 := by
        intro x
        simp only [Function.update_of_ne hij, Function.update_self]
        simp only [← inner_smul_right, ← inner_sum, hu, inner_zero_right]
      simp only [this]
      exact E_const hr1 0
  rw [sum_congr rfl fun i _ => (E_sum (r := r) univ _).trans
    (sum_congr rfl fun j _ => hterm i j)]
  simp

/-- A function is at most its mean somewhere. -/
theorem exists_le_of_E_le (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1)
    (g : (Fin k → α) → ℝ) {B : ℝ} (h : E r g ≤ B) : ∃ y, g y ≤ B := by
  by_contra hne
  push Not at hne
  have hw1 : ∑ x : Fin k → α, ∏ i, r (x i) = 1 := by
    rw [← Fintype.prod_sum (fun _ b => r b)]; simp [hr1]
  obtain ⟨x₀, hx₀⟩ : ∃ x : Fin k → α, 0 < ∏ i, r (x i) := by
    by_contra h0
    push Not at h0
    have : ∑ x : Fin k → α, ∏ i, r (x i) ≤ 0 := sum_nonpos fun x _ => h0 x
    linarith
  have hpos : 0 < ∑ x, (∏ i, r (x i)) * (g x - B) :=
    sum_pos' (fun x _ => mul_nonneg (prod_nonneg fun i _ => hr0 _) (by linarith [hne x]))
      ⟨x₀, mem_univ _, mul_pos hx₀ (by linarith [hne x₀])⟩
  have : ∑ x, (∏ i, r (x i)) * (g x - B) = E r g - B := by
    simp only [E, mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
  linarith

/-- **Maurey's lemma.** -/
theorem maurey (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (v : α → F) (hk : 0 < k) :
    ∃ y : Fin k → α, ‖∑ c, r c • v c - (1 / (k : ℝ)) • ∑ i, v (y i)‖ ^ 2 ≤
      (∑ c, r c * ‖v c - ∑ a, r a • v a‖ ^ 2) / k := by
  set x := ∑ a, r a • v a
  set u : α → F := fun c => v c - x
  have hu : ∑ c, r c • u c = 0 := by
    simp only [u, smul_sub, sum_sub_distrib, ← sum_smul, hr1, one_smul, x, sub_self]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hid : ∀ y : Fin k → α, x - (1 / (k : ℝ)) • ∑ i, v (y i) =
      -((1 / (k : ℝ)) • ∑ i, u (y i)) := by
    intro y
    simp only [u, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ hk'.ne', one_smul]
    abel
  have hE := E_norm_sq_sum (k := k) hr1 u hu
  obtain ⟨y, hy⟩ := exists_le_of_E_le hr0 hr1
    (fun y : Fin k → α => ‖∑ i, u (y i)‖ ^ 2) (le_of_eq hE)
  refine ⟨y, ?_⟩
  rw [hid y, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc (1 / (k : ℝ)) ^ 2 * ‖∑ i, u (y i)‖ ^ 2 ≤ (1 / (k : ℝ)) ^ 2 *
        (k * ∑ c, r c * ‖u c‖ ^ 2) := by gcongr
    _ = (∑ c, r c * ‖u c‖ ^ 2) / k := by field_simp

/-- **Maurey's lemma** for points in the unit ball: the error is at most `1/k`. -/
theorem maurey_unit (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (v : α → F)
    (hv : ∀ c, ‖v c‖ ≤ 1) (hk : 0 < k) :
    ∃ y : Fin k → α, ‖∑ c, r c • v c - (1 / (k : ℝ)) • ∑ i, v (y i)‖ ^ 2 ≤ 1 / k := by
  obtain ⟨y, hy⟩ := maurey hr0 hr1 v hk
  refine ⟨y, hy.trans ?_⟩
  set x := ∑ a, r a • v a
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  -- `∑ r ‖v - x‖² = ∑ r ‖v‖² - ‖x‖² ≤ 1`
  have hexp : ∑ c, r c * ‖v c - x‖ ^ 2 = ∑ c, r c * ‖v c‖ ^ 2 - ‖x‖ ^ 2 := by
    have : ∀ c, ‖v c - x‖ ^ 2 = ‖v c‖ ^ 2 - 2 * inner ℝ (v c) x + ‖x‖ ^ 2 := fun c => by
      rw [norm_sub_sq_real]
    simp only [this, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hr1,
      one_mul]
    have hx : ∑ c, r c * (2 * inner ℝ (v c) x) = 2 * ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [x, sum_inner, inner_smul_left, RCLike.conj_to_real]
      rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
    rw [hx]; ring
  have hle : ∑ c, r c * ‖v c - x‖ ^ 2 ≤ 1 := by
    rw [hexp]
    have : ∑ c, r c * ‖v c‖ ^ 2 ≤ ∑ c, r c * 1 := sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (by nlinarith [hv c, norm_nonneg (v c)]) (hr0 c)
    rw [← sum_mul, hr1, one_mul] at this
    nlinarith [sq_nonneg ‖x‖]
  exact div_le_div_of_nonneg_right hle hk'.le

end Maurey
