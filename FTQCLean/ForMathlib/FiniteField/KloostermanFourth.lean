/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.Kloosterman

/-!
# The fourth moment of Kloosterman sums

For a finite field `F` of odd characteristic with `q` elements and a nontrivial additive
character `ψ` with values in a domain,
`∑_{c ≠ 0} K(c, 1)⁴ = 2q³ - 3q² - 3q - 1` (`sum_K_pow_four`).

The proof sums `K(a, b)² K(-a, -b)² = K(a, b)⁴` over all `(a, b) ∈ F²`. Orthogonality turns this
into `q²` times the number `N` of `(x₁, x₂, y₁, y₂) ∈ (F^×)⁴` with `x₁ + x₂ = y₁ + y₂` and
`x₁⁻¹ + x₂⁻¹ = y₁⁻¹ + y₂⁻¹`; if `x₁ + x₂ ≠ 0` these force `{y₁, y₂} = {x₁, x₂}`, and
`N = 3 (q - 1)(q - 2)` (`count`). On the other side, `K(0, 0) = q - 1`, `K(0, b) = K(a, 0) = -1`
and `K(a, b) = K(ab, 1)`.

## References
* H. D. Kloosterman, *On the representation of numbers in the form ax² + by² + cz² + dt²*,
  Acta Math. 49 (1926), 407–464.
-/

open Finset AddChar

namespace Kloosterman

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {R : Type*} [CommRing R] [IsDomain R] {ψ : AddChar F R}

/-- Double orthogonality: `∑_{a,b} ψ(a u + b v) = q² [u = 0 ∧ v = 0]`. -/
theorem sum_sum_ψ (hψ : ψ ≠ 1) (u v : F) :
    ∑ a : F, ∑ b : F, ψ (a * u + b * v) =
      if u = 0 ∧ v = 0 then (Fintype.card F : R) ^ 2 else 0 := by
  simp only [map_add_eq_mul, ← mul_sum, ← sum_mul, sum_mulShift _ (IsPrimitive.of_ne_one hψ)]
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv, sq]

/-- The number of solutions, as a sum over `x₁, x₂` of the number of matching `(y₁, y₂)`. -/
theorem inner_count {x₁ x₂ : F} (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) :
    ∑ y₁ ∈ univ.erase (0 : F), ∑ y₂ ∈ univ.erase (0 : F),
      (if x₁ + x₂ - y₁ - y₂ = 0 ∧ x₁⁻¹ + x₂⁻¹ - y₁⁻¹ - y₂⁻¹ = 0 then (1 : ℤ) else 0) =
      if x₁ + x₂ = 0 then (Fintype.card F : ℤ) - 1 else if x₁ = x₂ then 1 else 2 := by
  set T := univ.erase (0 : F)
  set s := x₁ + x₂ with hs
  have e : ∀ y₁ y₂ : F, (s - y₁ - y₂ = 0 ∧ x₁⁻¹ + x₂⁻¹ - y₁⁻¹ - y₂⁻¹ = 0) ↔
      (y₂ = s - y₁ ∧ y₁⁻¹ + (s - y₁)⁻¹ = x₁⁻¹ + x₂⁻¹) := by
    intro y₁ y₂
    constructor
    · rintro ⟨h1, h2⟩
      have hy : y₂ = s - y₁ := by linear_combination -h1
      refine ⟨hy, ?_⟩
      rw [← hy]
      linear_combination -h2
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1]; ring, ?_⟩
      rw [h1]
      linear_combination -h2
  simp only [e, ite_and]
  simp only [sum_ite_eq' T]
  have hcount : ∑ y₁ ∈ T, (if s - y₁ ∈ T then
      (if y₁⁻¹ + (s - y₁)⁻¹ = x₁⁻¹ + x₂⁻¹ then (1 : ℤ) else 0) else 0) =
      #(T.filter fun y₁ => s - y₁ ≠ 0 ∧ y₁⁻¹ + (s - y₁)⁻¹ = x₁⁻¹ + x₂⁻¹) := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun y₁ _ => ?_
    simp only [T, mem_erase, mem_univ, and_true]
    by_cases h : s - y₁ = 0 <;> simp [h]
  rw [hcount]
  split_ifs with h0 hx
  · -- `s = 0`: every `y₁` works
    have hfil : (T.filter fun y₁ => s - y₁ ≠ 0 ∧ y₁⁻¹ + (s - y₁)⁻¹ = x₁⁻¹ + x₂⁻¹) = T := by
      refine filter_true_of_mem fun y₁ hy => ?_
      have hy0 : y₁ ≠ 0 := ne_of_mem_erase hy
      have hx2 : x₂ = -x₁ := by linear_combination h0
      rw [h0, zero_sub, hx2, inv_neg, inv_neg]
      exact ⟨neg_ne_zero.mpr hy0, by ring⟩
    rw [hfil, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos,
      Nat.cast_one]
  all_goals
    have hfil : (T.filter fun y₁ => s - y₁ ≠ 0 ∧ y₁⁻¹ + (s - y₁)⁻¹ = x₁⁻¹ + x₂⁻¹) =
        {x₁, x₂} := by
      ext y
      simp only [mem_filter, T, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hy0, hsy, hB⟩
        field_simp at hB
        have : (x₁ + x₂) * ((y - x₁) * (y - x₂)) = 0 := by
          rw [hs] at hB hsy
          linear_combination hB
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h h0
        rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (sub_eq_zero.mp h)
      · rintro (rfl | rfl)
        · refine ⟨h₁, ?_, ?_⟩
          · rw [hs, add_sub_cancel_left]; exact h₂
          · rw [hs, add_sub_cancel_left]
        · refine ⟨h₂, ?_, ?_⟩
          · rw [hs, add_sub_cancel_right]; exact h₁
          · rw [hs, add_sub_cancel_right, add_comm]
    rw [hfil]
  · rw [hx, insert_eq_of_mem (mem_singleton_self _), card_singleton, Nat.cast_one]
  · rw [card_pair hx]
    norm_num

/-- `N = 3 (q - 1)(q - 2)`. -/
theorem count (hF : ringChar F ≠ 2) :
    ∑ x₁ ∈ univ.erase (0 : F), ∑ x₂ ∈ univ.erase (0 : F),
      (if x₁ + x₂ = 0 then (Fintype.card F : ℤ) - 1 else if x₁ = x₂ then 1 else 2) =
      3 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 2) := by
  set T := univ.erase (0 : F)
  have hT : (#T : ℤ) = Fintype.card F - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have inner : ∀ x₁ ∈ T, ∑ x₂ ∈ T,
      (if x₁ + x₂ = 0 then (Fintype.card F : ℤ) - 1 else if x₁ = x₂ then 1 else 2) =
      3 * (Fintype.card F : ℤ) - 6 := by
    intro x₁ hx₁
    have hx0 : x₁ ≠ 0 := ne_of_mem_erase hx₁
    have hneg : -x₁ ≠ x₁ := fun h => hx0 (by
      have h2 : (2 : F) * x₁ = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h2).resolve_left (Ring.two_ne_zero hF))
    have hpt : ∀ x₂ : F, (if x₁ + x₂ = 0 then (Fintype.card F : ℤ) - 1 else
        if x₁ = x₂ then 1 else 2) = 2 + (if -x₁ = x₂ then (Fintype.card F : ℤ) - 3 else 0) +
        (if x₁ = x₂ then -1 else 0) := by
      intro x₂
      by_cases h1 : x₂ = -x₁
      · subst h1
        have hneg' : x₁ ≠ -x₁ := fun h => hneg h.symm
        simp only [add_neg_cancel, ↓reduceIte, hneg']
        ring
      · have h1' : ¬x₁ + x₂ = 0 := fun h => h1 (by linear_combination h)
        have h1'' : ¬-x₁ = x₂ := fun h => h1 h.symm
        by_cases h2 : x₁ = x₂
        · subst h2
          simp only [h1', h1'', ↓reduceIte]
          ring
        · simp only [h1', h1'', h2, ↓reduceIte]
          ring
    rw [sum_congr rfl fun x₂ _ => hpt x₂, sum_add_distrib, sum_add_distrib, sum_const,
      sum_ite_eq, sum_ite_eq]
    have hm : -x₁ ∈ T := by simpa [T] using hx0
    simp only [hx₁, hm, ↓reduceIte, nsmul_eq_mul, hT]
    ring
  rw [sum_congr rfl inner, sum_const, nsmul_eq_mul, hT]
  ring

omit [IsDomain R] in
theorem K_zero_zero : K ψ 0 0 = Fintype.card F - 1 := by
  simp only [K, zero_mul, add_zero, map_zero_eq_one, sum_const, card_erase_of_mem (mem_univ _),
    card_univ, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]

omit [IsDomain R] in
/-- `K(a, b)² = ∑_{x₁, x₂ ≠ 0} ψ(a (x₁ + x₂) + b (x₁⁻¹ + x₂⁻¹))`. -/
theorem K_sq (a b : F) : K ψ a b ^ 2 = ∑ p ∈ univ.erase (0 : F) ×ˢ univ.erase (0 : F),
    ψ (a * (p.1 + p.2) + b * (p.1⁻¹ + p.2⁻¹)) := by
  rw [sq, K, sum_mul_sum, sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← map_add_eq_mul]
  congr 1
  ring

/-- `∑_{a, b} K(a, b)⁴ = q² · 3 (q - 1)(q - 2)`. -/
theorem sum_sum_K_pow_four (hF : ringChar F ≠ 2) (hψ : ψ ≠ 1) :
    ∑ a : F, ∑ b : F, K ψ a b ^ 4 = (Fintype.card F : R) ^ 2 *
      (3 * ((Fintype.card F : R) - 1) * ((Fintype.card F : R) - 2)) := by
  set T := univ.erase (0 : F)
  set P := (T ×ˢ T) ×ˢ (T ×ˢ T)
  let u : (F × F) × (F × F) → F := fun w => w.1.1 + w.1.2 - w.2.1 - w.2.2
  let v : (F × F) × (F × F) → F := fun w => w.1.1⁻¹ + w.1.2⁻¹ - w.2.1⁻¹ - w.2.2⁻¹
  have h4 : ∀ a b : F, K ψ a b ^ 4 = ∑ w ∈ P, ψ (a * u w + b * v w) := by
    intro a b
    rw [show K ψ a b ^ 4 = K ψ a b ^ 2 * K ψ (-a) (-b) ^ 2 by rw [K_neg]; ring, K_sq, K_sq,
      sum_mul_sum, ← sum_product']
    refine sum_congr rfl fun w _ => ?_
    rw [← map_add_eq_mul]
    congr 1
    simp only [u, v]
    ring
  have hN : ∑ w ∈ P, (if u w = 0 ∧ v w = 0 then (1 : ℤ) else 0) =
      3 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 2) := by
    rw [sum_product, ← count hF, sum_product]
    refine sum_congr rfl fun x₁ hx₁ => sum_congr rfl fun x₂ hx₂ => ?_
    rw [sum_product, ← inner_count (ne_of_mem_erase hx₁) (ne_of_mem_erase hx₂)]
  calc ∑ a : F, ∑ b : F, K ψ a b ^ 4
      = ∑ w ∈ P, ∑ a : F, ∑ b : F, ψ (a * u w + b * v w) := by
        simp only [h4]
        rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    _ = ∑ w ∈ P, (if u w = 0 ∧ v w = 0 then (Fintype.card F : R) ^ 2 else 0) := by
        simp only [sum_sum_ψ hψ]
    _ = (Fintype.card F : R) ^ 2 *
          ((∑ w ∈ P, (if u w = 0 ∧ v w = 0 then (1 : ℤ) else 0) : ℤ) : R) := by
        push_cast
        rw [mul_sum]
        refine sum_congr rfl fun w _ => ?_
        split_ifs <;> simp
    _ = _ := by rw [hN]; push_cast; ring

omit [IsDomain R] in
theorem sum_mul_left {a : F} (ha : a ≠ 0) (f : F → R) :
    ∑ b ∈ univ.erase (0 : F), f (a * b) = ∑ c ∈ univ.erase (0 : F), f c := by
  refine sum_nbij' (fun b => a * b) (fun c => a⁻¹ * c) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_erase, mem_univ, and_true] at hb ⊢
    exact mul_ne_zero ha hb
  · intro c hc
    simp only [mem_erase, mem_univ, and_true] at hc ⊢
    exact mul_ne_zero (inv_ne_zero ha) hc
  · intro b _
    field_simp
  · intro c _
    field_simp
  · intro b _
    rfl

/-- Splitting off `a = 0` and `b = 0`. -/
theorem sum_sum_K_pow_four_eq (hψ : ψ ≠ 1) :
    ∑ a : F, ∑ b : F, K ψ a b ^ 4 = ((Fintype.card F : R) - 1) ^ 4 +
      2 * ((Fintype.card F : R) - 1) +
      ((Fintype.card F : R) - 1) * ∑ c ∈ univ.erase (0 : F), K ψ c 1 ^ 4 := by
  set T := univ.erase (0 : F)
  have hT : (#T : R) = Fintype.card F - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have h0 : ∑ b : F, K ψ 0 b ^ 4 = ((Fintype.card F : R) - 1) ^ 4 + ((Fintype.card F : R) - 1) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : F)), K_zero_zero,
      sum_congr rfl fun b hb => by rw [K_zero_left hψ (ne_of_mem_erase hb)], sum_const,
      nsmul_eq_mul, hT]
    ring
  have ha : ∀ a ∈ T, ∑ b : F, K ψ a b ^ 4 = 1 + ∑ c ∈ T, K ψ c 1 ^ 4 := by
    intro a haT
    have ha0 : a ≠ 0 := ne_of_mem_erase haT
    rw [← add_sum_erase _ _ (mem_univ (0 : F)), K_comm, K_zero_left hψ ha0,
      sum_congr rfl fun b hb => by rw [K_mul ψ a (ne_of_mem_erase hb)],
      sum_mul_left ha0 (fun c => K ψ c 1 ^ 4)]
    ring
  rw [← add_sum_erase _ _ (mem_univ (0 : F)), h0, sum_congr rfl ha, sum_const, nsmul_eq_mul, hT]
  ring

/-- **Fourth moment of Kloosterman sums**, in any domain:
`(q - 1) ∑_{c ≠ 0} K(c, 1)⁴ = (q - 1)(2q³ - 3q² - 3q - 1)`. -/
theorem sum_K_pow_four_mul (hF : ringChar F ≠ 2) (hψ : ψ ≠ 1) :
    ((Fintype.card F : R) - 1) * ∑ c ∈ univ.erase (0 : F), K ψ c 1 ^ 4 =
      ((Fintype.card F : R) - 1) * (2 * (Fintype.card F : R) ^ 3 - 3 * (Fintype.card F : R) ^ 2 -
        3 * Fintype.card F - 1) := by
  have h := (sum_sum_K_pow_four_eq hψ).symm.trans (sum_sum_K_pow_four hF hψ)
  linear_combination h

/-- **Fourth moment of Kloosterman sums**: `∑_{c ≠ 0} K(c, 1)⁴ = 2q³ - 3q² - 3q - 1`. -/
theorem sum_K_pow_four [CharZero R] (hF : ringChar F ≠ 2) (hψ : ψ ≠ 1) :
    ∑ c ∈ univ.erase (0 : F), K ψ c 1 ^ 4 =
      2 * (Fintype.card F : R) ^ 3 - 3 * (Fintype.card F : R) ^ 2 - 3 * Fintype.card F - 1 := by
  have hq : ((Fintype.card F : R) - 1) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (Fintype.one_lt_card (α := F)).ne'
  exact mul_left_cancel₀ hq (sum_K_pow_four_mul hF hψ)

end Kloosterman
