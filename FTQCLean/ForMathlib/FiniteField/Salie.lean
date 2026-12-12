/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.Kloosterman
import FTQCLean.ForMathlib.FiniteField.ConicCount

/-!
# Salié sums

Let `F` be a finite field, `χ` its quadratic character and `ψ` a nontrivial additive character
with values in a domain `R`. The **Salié sum** is `S(a, b) = ∑_{x ≠ 0} χ(x) ψ(a x + b x⁻¹)`.

* `S_comm`: `S(a, b) = S(b, a)`;
* `S_mul`: `S(a, b) = χ(b) S(ab, 1)` for `b ≠ 0`;
* `S_zero_left`: `S(0, b) = χ(b) g` where `g = ∑ₓ χ(x) ψ(x)` is the quadratic Gauss sum;
* `sum_S`: `∑ₐ S(a, 1) = 0`;
* `sum_S_sq`: `∑ₐ S(a, 1)² = χ(-1) q (q - 1)`.
-/

open Finset AddChar

namespace Salie

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {R : Type*} [CommRing R] [IsDomain R]

/-- The Salié sum `S(a, b) = ∑_{x ≠ 0} χ(x) ψ(a x + b x⁻¹)`. -/
def S (ψ : AddChar F R) (a b : F) : R :=
  ∑ x ∈ univ.erase 0, (quadraticChar F x : R) * ψ (a * x + b * x⁻¹)

variable (ψ : AddChar F R)

omit [IsDomain R] in
theorem S_comm (a b : F) : S ψ a b = S ψ b a := by
  refine sum_nbij' (fun x => x⁻¹) (fun x => x⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro x hx
    simpa using hx
  · intro x _
    exact inv_inv x
  · intro x _
    exact inv_inv x
  · intro x _
    rw [ConicCount.quadraticChar_inv, inv_inv]
    ring_nf

omit [IsDomain R] in
theorem S_mul (a : F) {b : F} (hb : b ≠ 0) :
    S ψ a b = (quadraticChar F b : R) * S ψ (a * b) 1 := by
  rw [S, S, mul_sum]
  refine sum_nbij' (fun x => x / b) (fun y => b * y) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_erase, mem_univ, and_true] at hx ⊢
    exact div_ne_zero hx hb
  · intro y hy
    simp only [mem_erase, mem_univ, and_true] at hy ⊢
    exact mul_ne_zero hb hy
  · intro x _
    field_simp
  · intro y _
    field_simp
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_mem_erase hx
    have hχb : (quadraticChar F b : R) * quadraticChar F b = 1 := by
      rw [← Int.cast_mul, ← sq, quadraticChar_sq_one hb, Int.cast_one]
    have h1 : quadraticChar F x = quadraticChar F b * quadraticChar F (x / b) := by
      rw [← map_mul, mul_div_cancel₀ x hb]
    have h2 : a * x + b * x⁻¹ = a * b * (x / b) + 1 * (x / b)⁻¹ := by field_simp
    rw [h1, h2]
    push_cast
    ring

variable {ψ}

omit [IsDomain R] in
/-- `S(0, b) = χ(b) g` with `g = ∑ₓ χ(x) ψ(x)` the quadratic Gauss sum. -/
theorem S_zero_left {b : F} (hb : b ≠ 0) :
    S ψ 0 b = (quadraticChar F b : R) * ∑ x, (quadraticChar F x : R) * ψ x := by
  rw [S_mul ψ 0 hb, zero_mul, S_comm, S]
  congr 1
  rw [← sum_erase univ (f := fun x => (quadraticChar F x : R) * ψ x) (a := 0) (by simp)]
  refine sum_congr rfl fun x _ => ?_
  rw [one_mul, zero_mul, add_zero]

/-- `∑ₐ S(a, 1) = 0`. -/
theorem sum_S (hψ : ψ ≠ 1) : ∑ a, S ψ a 1 = 0 := by
  simp only [S, map_add_eq_mul]
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  have e : ∀ a : F, (quadraticChar F x : R) * (ψ (a * x) * ψ (1 * x⁻¹)) =
      ((quadraticChar F x : R) * ψ (1 * x⁻¹)) * ψ (a * x) := fun a => by ring
  rw [sum_congr rfl fun a _ => e a, ← mul_sum, sum_mulShift x (IsPrimitive.of_ne_one hψ)]
  simp [ne_of_mem_erase hx]

/-- **Second moment of Salié sums**: `∑ₐ S(a, 1)² = χ(-1) q (q - 1)`. -/
theorem sum_S_sq (hψ : ψ ≠ 1) :
    ∑ a, S ψ a 1 ^ 2 =
      (quadraticChar F (-1) : R) * Fintype.card F * ((Fintype.card F : R) - 1) := by
  set T := univ.erase (0 : F)
  calc ∑ a, S ψ a 1 ^ 2
      = ∑ x ∈ T, ∑ y ∈ T, (quadraticChar F x : R) * quadraticChar F y * ψ (x⁻¹ + y⁻¹) *
          ∑ a, ψ (a * (x + y)) := by
        simp only [S, sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        have e : ψ (a * x + 1 * x⁻¹) * ψ (a * y + 1 * y⁻¹) = ψ (x⁻¹ + y⁻¹) * ψ (a * (x + y)) := by
          rw [← map_add_eq_mul, ← map_add_eq_mul]; ring_nf
        linear_combination ((quadraticChar F x : R) * quadraticChar F y) * e
    _ = ∑ x ∈ T, ∑ y ∈ T, (quadraticChar F x : R) * quadraticChar F y * ψ (x⁻¹ + y⁻¹) *
          (if y = -x then (Fintype.card F : R) else 0) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [sum_mulShift _ (IsPrimitive.of_ne_one hψ)]
        congr 1
        have hiff : x + y = 0 ↔ y = -x := by
          constructor <;> intro h <;> linear_combination h
        simp only [hiff]
        split_ifs <;> simp
    _ = ∑ x ∈ T, (quadraticChar F (-1) : R) * Fintype.card F := by
        refine sum_congr rfl fun x hx => ?_
        have hx0 : x ≠ 0 := ne_of_mem_erase hx
        have hx' : -x ∈ T := by simpa [T] using hx0
        simp only [mul_ite, mul_zero]
        rw [sum_ite_eq' T (-x)]
        simp only [hx', ↓reduceIte, inv_neg, add_neg_cancel, map_zero_eq_one, mul_one]
        rw [← Int.cast_mul, ← map_mul, show x * -x = -1 * x ^ 2 by ring, map_mul,
          quadraticChar_sq_one' hx0, mul_one]
    _ = _ := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
          Nat.cast_sub Fintype.card_pos, Nat.cast_one]
        ring

end Salie
