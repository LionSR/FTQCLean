/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.HajekRenyi
import FTQCLean.ForMathlib.Combinatorics.DoobWeak
import Mathlib.Data.Nat.Choose.Cast

/-!
# The variance of a U-statistic

Let `x₁, …, xₙ` be i.i.d. with law `r` on a finite set and `h` a symmetric kernel. The
U-statistic `U = (1/(n(n-1))) ∑_{i ≠ j} h(xᵢ, xⱼ)` is the unbiased estimator of
`θ = 𝔼 h(x₁, x₂)`. With the **Hoeffding decomposition**
`h(a, b) = θ + h₁(a) + h₁(b) + h₂(a, b)`, where `h₁(a) = 𝔼 h(a, x₂) - θ` and `h₂` is degenerate,
and `ζ₁ = 𝔼 h₁²`, `ζ₂ = 𝔼 (h - θ)²`:

* `E_integrate`: integrating out one coordinate, `𝔼 G = 𝔼 [∑_c r(c) G(x[i ↦ c])]`;
* `E_two`: `𝔼 F(xᵢ, xⱼ) = ∑_{a,b} r(a) r(b) F(a, b)` for `i ≠ j`;
* `E_W_sq`: `𝔼 (∑_{i ≠ j} (h(xᵢ, xⱼ) - θ))² = 2 n (n - 1) (ζ₂ + 2 (n - 2) ζ₁)`;
* `hoeffding_variance` (**Hoeffding 1948**): `Var U = (ζ₂ + 2(n - 2) ζ₁) / C(n, 2)`.

## References
* W. Hoeffding, *A class of statistics with asymptotically normal distribution*,
  Ann. Math. Statist. 19 (1948).
-/

open Finset EfronStein

namespace UStatistic

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

open Classical in
/-- **Integrating out a coordinate**: `𝔼 G = 𝔼 [∑_c r(c) G(x[i ↦ c])]`. -/
theorem E_integrate (hr1 : ∑ c, r c = 1) (i : Fin n) (G : (Fin n → α) → ℝ) :
    E r G = E r (fun x => ∑ c, r c * G (Function.update x i c)) := by
  have hG : ∀ x, G x = ∑ d, G (Function.update x i d) * (if x i = d then 1 else 0) := by
    intro x
    rw [sum_eq_single (x i)]
    · simp
    · intro d _ hd; simp [Ne.symm hd]
    · simp
  have hF : ∀ d, ∀ x c, G (Function.update (Function.update x i c) i d) =
      G (Function.update x i d) := fun d x c => by rw [Function.update_idem]
  calc E r G = E r (fun x => ∑ d, G (Function.update x i d) * (if x i = d then 1 else 0)) := by
        simp only [← hG]
    _ = ∑ d, E r (fun x => G (Function.update x i d)) * r d := by
        rw [E_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [KolmogorovMaximal.E_mul_coord hr1 i _ (hF d) (fun c => if c = d then 1 else 0)]
        simp
    _ = E r (fun x => ∑ c, r c * G (Function.update x i c)) := by
        rw [E_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [DoobWeak.E_smul, mul_comm]

/-- A function integrating to zero in one coordinate has mean zero. -/
theorem E_eq_zero (hr1 : ∑ c, r c = 1) (i : Fin n) {G : (Fin n → α) → ℝ}
    (hG : ∀ x, ∑ c, r c * G (Function.update x i c) = 0) : E r G = 0 := by
  rw [E_integrate hr1 i G]
  simp only [hG]
  simp [E]

/-- A function of one coordinate: `𝔼 φ(xᵢ) = ∑ r φ`. -/
theorem E_one (hr1 : ∑ c, r c = 1) (i : Fin n) (φ : α → ℝ) :
    E r (fun x => φ (x i)) = ∑ c, r c * φ c := by
  have := KolmogorovMaximal.E_mul_coord hr1 i (fun _ => (1 : ℝ)) (fun _ _ => rfl) φ
  simp only [one_mul] at this
  rw [this, E_const hr1, one_mul]

/-- A function of two distinct coordinates: `𝔼 F(xᵢ, xⱼ) = ∑_{a,b} r(a) r(b) F(a, b)`. -/
theorem E_two (hr1 : ∑ c, r c = 1) {i j : Fin n} (hij : i ≠ j) (F : α → α → ℝ) :
    E r (fun x => F (x i) (x j)) = ∑ a, ∑ b, r a * r b * F a b := by
  rw [E_integrate hr1 i]
  simp only [Function.update_self, Function.update_of_ne (Ne.symm hij)]
  rw [E_one hr1 j (fun b => ∑ a, r a * F a b), sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

variable (r) (h : α → α → ℝ)

/-- The estimand `θ = 𝔼 h(x₁, x₂)`. -/
def θ : ℝ := ∑ a, ∑ b, r a * r b * h a b

/-- The first Hoeffding projection `h₁(a) = 𝔼 h(a, x₂) - θ`. -/
def h₁ (a : α) : ℝ := ∑ b, r b * h a b - θ r h

/-- The degenerate part `h₂(a, b) = h(a, b) - θ - h₁(a) - h₁(b)`. -/
def h₂ (a b : α) : ℝ := h a b - θ r h - h₁ r h a - h₁ r h b

/-- `ζ₁ = 𝔼 h₁²`. -/
def ζ₁ : ℝ := ∑ a, r a * h₁ r h a ^ 2

/-- `ζ₂ = 𝔼 (h - θ)²`. -/
def ζ₂ : ℝ := ∑ a, ∑ b, r a * r b * (h a b - θ r h) ^ 2

variable {r h}

theorem sum_h₁ (hr1 : ∑ c, r c = 1) : ∑ a, r a * h₁ r h a = 0 := by
  simp only [h₁, mul_sub, sum_sub_distrib]
  rw [← sum_mul, hr1, one_mul, sub_eq_zero, θ]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

theorem h₂_int_right (hr1 : ∑ c, r c = 1) (a : α) : ∑ b, r b * h₂ r h a b = 0 := by
  have h1 := sum_h₁ (h := h) hr1
  simp only [h₂, mul_sub, sum_sub_distrib, ← sum_mul, hr1, one_mul, h1, sub_zero]
  simp only [h₁]
  ring

theorem h₂_symm (hs : ∀ a b, h a b = h b a) (a b : α) : h₂ r h a b = h₂ r h b a := by
  simp only [h₂, hs a b]; ring

theorem h₂_int_left (hr1 : ∑ c, r c = 1) (hs : ∀ a b, h a b = h b a) (b : α) :
    ∑ a, r a * h₂ r h a b = 0 := by
  simp only [h₂_symm hs _ b]
  exact h₂_int_right hr1 b

/-- `𝔼 h₂² = ζ₂ - 2 ζ₁`. -/
theorem sum_h₂_sq (hr1 : ∑ c, r c = 1) (hs : ∀ a b, h a b = h b a) :
    ∑ a, ∑ b, r a * r b * h₂ r h a b ^ 2 = ζ₂ r h - 2 * ζ₁ r h := by
  have e : ∀ a b, (h a b - θ r h) ^ 2 = h₂ r h a b ^ 2 + h₁ r h a ^ 2 + h₁ r h b ^ 2 +
      2 * h₁ r h a * h₁ r h b + 2 * h₁ r h a * h₂ r h a b + 2 * h₁ r h b * h₂ r h a b := by
    intro a b; simp only [h₂]; ring
  have h1 := sum_h₁ (h := h) hr1
  have t1 : ∑ a, ∑ b, r a * r b * h₁ r h a ^ 2 = ζ₁ r h := by
    simp only [ζ₁]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul, ← mul_sum, hr1, mul_one]
  have t2 : ∑ a, ∑ b, r a * r b * h₁ r h b ^ 2 = ζ₁ r h := by
    rw [sum_comm]; simp only [ζ₁]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_mul, ← sum_mul, hr1, one_mul]
  have t3 : ∑ a, ∑ b, r a * r b * (2 * h₁ r h a * h₁ r h b) = 0 := by
    have : ∀ a, ∑ b, r a * r b * (2 * h₁ r h a * h₁ r h b) =
        2 * (r a * h₁ r h a) * ∑ b, r b * h₁ r h b := fun a => by
      rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
    simp only [this, h1, mul_zero, sum_const_zero]
  have t4 : ∑ a, ∑ b, r a * r b * (2 * h₁ r h a * h₂ r h a b) = 0 := by
    have : ∀ a, ∑ b, r a * r b * (2 * h₁ r h a * h₂ r h a b) =
        2 * (r a * h₁ r h a) * ∑ b, r b * h₂ r h a b := fun a => by
      rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
    simp only [this, h₂_int_right hr1, mul_zero, sum_const_zero]
  have t5 : ∑ a, ∑ b, r a * r b * (2 * h₁ r h b * h₂ r h a b) = 0 := by
    rw [sum_comm]
    have : ∀ b, ∑ a, r a * r b * (2 * h₁ r h b * h₂ r h a b) =
        2 * (r b * h₁ r h b) * ∑ a, r a * h₂ r h a b := fun b => by
      rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    simp only [this, h₂_int_left hr1 hs, mul_zero, sum_const_zero]
  have : ζ₂ r h = ∑ a, ∑ b, r a * r b * h₂ r h a b ^ 2 +
      ∑ a, ∑ b, r a * r b * h₁ r h a ^ 2 + ∑ a, ∑ b, r a * r b * h₁ r h b ^ 2 +
      ∑ a, ∑ b, r a * r b * (2 * h₁ r h a * h₁ r h b) +
      ∑ a, ∑ b, r a * r b * (2 * h₁ r h a * h₂ r h a b) +
      ∑ a, ∑ b, r a * r b * (2 * h₁ r h b * h₂ r h a b) := by
    simp only [ζ₂, e, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [this, t1, t2, t3, t4, t5]
  ring

variable (r h)

/-- The centred sum over ordered pairs `W = ∑_{i ≠ j} (h(xᵢ, xⱼ) - θ)`. -/
def W (x : Fin n → α) : ℝ := ∑ i, ∑ j ∈ univ.erase i, (h (x i) (x j) - θ r h)

/-- The linear part `L = ∑ᵢ h₁(xᵢ)`. -/
def L (x : Fin n → α) : ℝ := ∑ i, h₁ r h (x i)

/-- The degenerate part `Q = ∑_{i ≠ j} h₂(xᵢ, xⱼ)`. -/
def Q (x : Fin n → α) : ℝ := ∑ i, ∑ j ∈ univ.erase i, h₂ r h (x i) (x j)

variable {r h}

theorem W_eq (x : Fin n → α) : W r h x = 2 * ((n : ℝ) - 1) * L r h x + Q r h x := by
  have e : ∀ i j, h (x i) (x j) - θ r h =
      h₁ r h (x i) + h₁ r h (x j) + h₂ r h (x i) (x j) := fun i j => by simp only [h₂]; ring
  have hc : ∀ i : Fin n, ((univ.erase i).card : ℝ) = (n : ℝ) - 1 := fun i => by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rcases n with _ | n
    · exact (Fin.elim0 i)
    · push_cast; ring
  simp only [W, L, Q, e, sum_add_distrib, sum_const, nsmul_eq_mul, hc]
  have : ∀ i, ∑ j ∈ univ.erase i, h₁ r h (x j) = L r h x - h₁ r h (x i) := fun i => by
    rw [sum_erase_eq_sub (mem_univ _)]; rfl
  simp only [this, L, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum]
  ring

/-- `𝔼 L² = n ζ₁`. -/
theorem E_L_sq (hr1 : ∑ c, r c = 1) : E r (fun x : Fin n → α => L r h x ^ 2) = n * ζ₁ r h := by
  have hsq : ∀ x : Fin n → α, L r h x ^ 2 = ∑ i, ∑ k, h₁ r h (x i) * h₁ r h (x k) := fun x => by
    rw [sq, L, sum_mul_sum]
  simp only [hsq]
  rw [E_sum]
  have hterm : ∀ i k : Fin n, E r (fun x => h₁ r h (x i) * h₁ r h (x k)) =
      if i = k then ζ₁ r h else 0 := by
    intro i k
    split_ifs with hik
    · subst hik
      rw [E_one hr1 i (fun a => h₁ r h a * h₁ r h a)]
      simp only [ζ₁, sq]
    · rw [E_two hr1 hik (fun a b => h₁ r h a * h₁ r h b)]
      have : ∀ a, ∑ b, r a * r b * (h₁ r h a * h₁ r h b) =
          r a * h₁ r h a * ∑ b, r b * h₁ r h b := fun a => by
        rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
      simp only [this, sum_h₁ hr1, mul_zero, sum_const_zero]
  simp only [fun i => E_sum (r := r) univ (fun k x => h₁ r h (x i) * h₁ r h (x k)), hterm,
    sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `𝔼 [L Q] = 0`. -/
theorem E_L_mul_Q (hr1 : ∑ c, r c = 1) (hs : ∀ a b, h a b = h b a) :
    E r (fun x : Fin n → α => L r h x * Q r h x) = 0 := by
  have hprod : ∀ x : Fin n → α, L r h x * Q r h x =
      ∑ k, ∑ i, ∑ j ∈ univ.erase i, h₁ r h (x k) * h₂ r h (x i) (x j) := fun x => by
    rw [L, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [Q, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  simp only [hprod]
  rw [E_sum]
  refine sum_eq_zero fun k _ => ?_
  rw [E_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [E_sum]
  refine sum_eq_zero fun j hj => ?_
  have hij : j ≠ i := ne_of_mem_erase hj
  by_cases hkj : k = j
  · subst hkj
    refine E_eq_zero hr1 i fun x => ?_
    simp only [Function.update_self, Function.update_of_ne hij]
    have := h₂_int_left (h := h) hr1 hs (x k)
    rw [show (∑ c, r c * (h₁ r h (x k) * h₂ r h c (x k))) =
        h₁ r h (x k) * ∑ c, r c * h₂ r h c (x k) from by
          rw [mul_sum]; exact sum_congr rfl fun c _ => by ring, this, mul_zero]
  · refine E_eq_zero hr1 j fun x => ?_
    simp only [Function.update_self, Function.update_of_ne hkj, Function.update_of_ne hij.symm]
    have := h₂_int_right (h := h) hr1 (x i)
    rw [show (∑ c, r c * (h₁ r h (x k) * h₂ r h (x i) c)) =
        h₁ r h (x k) * ∑ c, r c * h₂ r h (x i) c from by
          rw [mul_sum]; exact sum_congr rfl fun c _ => by ring, this, mul_zero]

omit [Fintype α] in
theorem pair_sum {i j : Fin n} (hij : i ≠ j) (c : ℝ) :
    ∑ k, ∑ l ∈ univ.erase k, (if k = i ∧ l = j then c else 0) = c := by
  rw [sum_eq_single i]
  · simp only [true_and]
    rw [sum_ite_eq' (univ.erase i) j (fun _ => c)]
    simp [Ne.symm hij]
  · intro k _ hki
    exact sum_eq_zero fun l _ => by simp [hki]
  · simp

theorem E_h₂_mul (hr1 : ∑ c, r c = 1) (hs : ∀ a b, h a b = h b a) {i j k l : Fin n}
    (hij : i ≠ j) (hkl : k ≠ l) :
    E r (fun x => h₂ r h (x i) (x j) * h₂ r h (x k) (x l)) =
      (if k = i ∧ l = j then ∑ a, ∑ b, r a * r b * h₂ r h a b ^ 2 else 0) +
        (if k = j ∧ l = i then ∑ a, ∑ b, r a * r b * h₂ r h a b ^ 2 else 0) := by
  by_cases h1 : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [and_self, ↓reduceIte, hkl, false_and, add_zero]
    rw [E_two hr1 hkl (fun a b => h₂ r h a b * h₂ r h a b)]
    simp only [sq]
  by_cases h2 : k = j ∧ l = i
  · obtain ⟨rfl, rfl⟩ := h2
    simp only [and_self, ↓reduceIte, hkl, Ne.symm hkl, zero_add]
    rw [E_two hr1 hij (fun a b => h₂ r h a b * h₂ r h b a)]
    simp only [sq]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [h₂_symm hs b a]
  simp only [h1, h2, ↓reduceIte, add_zero]
  by_cases hi : i ≠ k ∧ i ≠ l
  · refine E_eq_zero hr1 i fun x => ?_
    simp only [Function.update_self, Function.update_of_ne hij.symm,
      Function.update_of_ne (Ne.symm hi.1), Function.update_of_ne (Ne.symm hi.2)]
    have := h₂_int_left (h := h) hr1 hs (x j)
    rw [show (∑ c, r c * (h₂ r h c (x j) * h₂ r h (x k) (x l))) =
        h₂ r h (x k) (x l) * ∑ c, r c * h₂ r h c (x j) from by
          rw [mul_sum]; exact sum_congr rfl fun c _ => by ring, this, mul_zero]
  · have hj : j ≠ k ∧ j ≠ l := by
      push Not at hi
      constructor
      · intro hjk
        by_cases hik : i = k
        · exact hij (hik.trans hjk.symm)
        · exact h2 ⟨hjk.symm, (hi hik).symm⟩
      · intro hjl
        by_cases hik : i = k
        · exact h1 ⟨hik.symm, hjl.symm⟩
        · exact hij ((hi hik).trans hjl.symm)
    refine E_eq_zero hr1 j fun x => ?_
    simp only [Function.update_self, Function.update_of_ne hij,
      Function.update_of_ne (Ne.symm hj.1), Function.update_of_ne (Ne.symm hj.2)]
    have := h₂_int_right (h := h) hr1 (x i)
    rw [show (∑ c, r c * (h₂ r h (x i) c * h₂ r h (x k) (x l))) =
        h₂ r h (x k) (x l) * ∑ c, r c * h₂ r h (x i) c from by
          rw [mul_sum]; exact sum_congr rfl fun c _ => by ring, this, mul_zero]

/-- `𝔼 Q² = 2 n (n - 1) 𝔼 h₂²`. -/
theorem E_Q_sq (hr1 : ∑ c, r c = 1) (hs : ∀ a b, h a b = h b a) :
    E r (fun x : Fin n → α => Q r h x ^ 2) =
      2 * n * ((n : ℝ) - 1) * ∑ a, ∑ b, r a * r b * h₂ r h a b ^ 2 := by
  set Z := ∑ a, ∑ b, r a * r b * h₂ r h a b ^ 2
  have hsq : ∀ x : Fin n → α, Q r h x ^ 2 = ∑ i, ∑ j ∈ univ.erase i, ∑ k, ∑ l ∈ univ.erase k,
      h₂ r h (x i) (x j) * h₂ r h (x k) (x l) := fun x => by
    rw [sq, Q, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [mul_sum]
  simp only [hsq]
  have hinner : ∀ i, ∀ j ∈ univ.erase i, E r (fun x : Fin n → α => ∑ k, ∑ l ∈ univ.erase k,
      h₂ r h (x i) (x j) * h₂ r h (x k) (x l)) = 2 * Z := by
    intro i j hj
    have hij : i ≠ j := Ne.symm (ne_of_mem_erase hj)
    rw [E_sum]
    have hk : ∀ k, E r (fun x : Fin n → α => ∑ l ∈ univ.erase k,
        h₂ r h (x i) (x j) * h₂ r h (x k) (x l)) = ∑ l ∈ univ.erase k,
          ((if k = i ∧ l = j then Z else 0) + (if k = j ∧ l = i then Z else 0)) := fun k => by
      rw [E_sum]
      exact sum_congr rfl fun l hl => E_h₂_mul hr1 hs hij (Ne.symm (ne_of_mem_erase hl))
    simp only [hk, sum_add_distrib, pair_sum hij, pair_sum (Ne.symm hij)]
    ring
  rw [E_sum, sum_congr rfl fun i _ => (E_sum (r := r) _ _).trans
    (sum_congr rfl fun j hj => hinner i j hj)]
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rcases n with _ | n
  · simp
  · push_cast; ring

/-- **The second moment of the centred pair sum**:
`𝔼 W² = 2 n (n - 1) (ζ₂ + 2 (n - 2) ζ₁)`. -/
theorem E_W_sq (hr1 : ∑ c, r c = 1) (hs : ∀ a b, h a b = h b a) :
    E r (fun x : Fin n → α => W r h x ^ 2) =
      2 * n * ((n : ℝ) - 1) * (ζ₂ r h + 2 * ((n : ℝ) - 2) * ζ₁ r h) := by
  have e : ∀ x : Fin n → α, W r h x ^ 2 = 4 * ((n : ℝ) - 1) ^ 2 * L r h x ^ 2 +
      (4 * ((n : ℝ) - 1) * (L r h x * Q r h x) + Q r h x ^ 2) := fun x => by
    rw [W_eq]; ring
  simp only [e]
  rw [E_add, E_add, DoobWeak.E_smul, DoobWeak.E_smul, E_L_sq hr1, E_L_mul_Q hr1 hs, E_Q_sq hr1 hs,
    sum_h₂_sq hr1 hs]
  ring

/-- **Hoeffding's variance formula**: for `n ≥ 2`, the U-statistic
`U = (1/(n(n-1))) ∑_{i ≠ j} h(xᵢ, xⱼ)` satisfies `𝔼 (U - θ)² = (ζ₂ + 2 (n - 2) ζ₁) / C(n, 2)`. -/
theorem hoeffding_variance (hr1 : ∑ c, r c = 1) (hs : ∀ a b, h a b = h b a) (hn : 2 ≤ n) :
    E r (fun x : Fin n → α =>
      ((∑ i, ∑ j ∈ univ.erase i, h (x i) (x j)) / (n * ((n : ℝ) - 1)) - θ r h) ^ 2) =
        (ζ₂ r h + 2 * ((n : ℝ) - 2) * ζ₁ r h) / (n.choose 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : (0 : ℝ) < n * ((n : ℝ) - 1) := by nlinarith
  have hc : ∀ i : Fin n, ((univ.erase i).card : ℝ) = (n : ℝ) - 1 := fun i => by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e : ∀ x : Fin n → α,
      ((∑ i, ∑ j ∈ univ.erase i, h (x i) (x j)) / (n * ((n : ℝ) - 1)) - θ r h) ^ 2 =
        1 / (n * ((n : ℝ) - 1)) ^ 2 * W r h x ^ 2 := fun x => by
    have hW : W r h x = (∑ i, ∑ j ∈ univ.erase i, h (x i) (x j)) - n * ((n : ℝ) - 1) * θ r h := by
      simp only [W, sum_sub_distrib, sum_const, hc, nsmul_eq_mul, card_univ, Fintype.card_fin]
      ring
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    rw [hW]
    field_simp
  simp only [e]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  rw [DoobWeak.E_smul, E_W_sq hr1 hs, Nat.cast_choose_two]
  field_simp

end UStatistic
