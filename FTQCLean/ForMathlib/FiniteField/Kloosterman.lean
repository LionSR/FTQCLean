/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Kloosterman sums

Let `F` be a finite field with `q` elements and `ψ` a nontrivial additive character of `F` with
values in a domain. The **Kloosterman sum** is `K(a, b) = ∑_{x ≠ 0} ψ(a x + b x⁻¹)`.

* `K_comm`, `K_neg`, `K_mul`: `K(a, b) = K(b, a) = K(-a, -b)`, and `K(a, b) = K(ab, 1)` for
  `b ≠ 0`;
* `K_zero_left`: `K(0, b) = -1` for `b ≠ 0` (a Ramanujan sum);
* `sum_K`: `∑ₐ K(a, 1) = 0`;
* `sum_K_sq`: `∑ₐ K(a, 1)² = q (q - 1)`, hence `∑_{a ≠ 0} K(a, 1)² = q² - q - 1`
  (`sum_K_sq_ne_zero`). For complex `ψ`, `K` is real by `K_neg`, so this is the mean square of
  `|K(a, 1)|` — consistent with Weil's bound `|K(a, 1)| ≤ 2√q`.

## References
* H. D. Kloosterman, *On the representation of numbers in the form ax² + by² + cz² + dt²*,
  Acta Math. 49 (1926), 407–464.
-/

open Finset AddChar

namespace Kloosterman

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {R : Type*} [CommRing R] [IsDomain R]

/-- The Kloosterman sum `K(a, b) = ∑_{x ≠ 0} ψ(a x + b x⁻¹)`. -/
def K (ψ : AddChar F R) (a b : F) : R := ∑ x ∈ univ.erase 0, ψ (a * x + b * x⁻¹)

variable (ψ : AddChar F R)

omit [IsDomain R] in
theorem K_comm (a b : F) : K ψ a b = K ψ b a := by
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
    simp only [inv_inv]
    ring_nf

omit [IsDomain R] in
theorem K_neg (a b : F) : K ψ (-a) (-b) = K ψ a b := by
  refine sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro x hx
    simpa using hx
  · intro x _
    exact neg_neg x
  · intro x _
    exact neg_neg x
  · intro x _
    simp only [inv_neg]
    ring_nf

omit [IsDomain R] in
theorem K_mul (a : F) {b : F} (hb : b ≠ 0) : K ψ a b = K ψ (a * b) 1 := by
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
    congr 1
    field_simp

variable {ψ}

theorem sum_erase_zero (hψ : ψ ≠ 1) {b : F} (hb : b ≠ 0) :
    ∑ x ∈ univ.erase (0 : F), ψ (x * b) = -1 := by
  have h := sum_mulShift b (IsPrimitive.of_ne_one hψ)
  simp only [hb, ↓reduceIte] at h
  rw [← add_sum_erase _ _ (mem_univ (0 : F)), zero_mul, map_zero_eq_one] at h
  linear_combination h

/-- `K(0, b) = -1` for `b ≠ 0`. -/
theorem K_zero_left (hψ : ψ ≠ 1) {b : F} (hb : b ≠ 0) : K ψ 0 b = -1 := by
  rw [K_comm, K]
  simp only [zero_mul, add_zero, mul_comm b]
  exact sum_erase_zero hψ hb

/-- `∑ₐ K(a, 1) = 0`. -/
theorem sum_K (hψ : ψ ≠ 1) : ∑ a, K ψ a 1 = 0 := by
  simp only [K, map_add_eq_mul]
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  rw [← sum_mul, sum_mulShift x (IsPrimitive.of_ne_one hψ)]
  simp [ne_of_mem_erase hx]

/-- **Second moment of Kloosterman sums**: `∑ₐ K(a, 1)² = q (q - 1)`. -/
theorem sum_K_sq (hψ : ψ ≠ 1) :
    ∑ a, K ψ a 1 ^ 2 = Fintype.card F * ((Fintype.card F : R) - 1) := by
  set T := univ.erase (0 : F)
  calc ∑ a, K ψ a 1 ^ 2
      = ∑ x ∈ T, ∑ y ∈ T, ψ (x⁻¹ + y⁻¹) * ∑ a, ψ (a * (x + y)) := by
        simp only [K, sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [← map_add_eq_mul, ← map_add_eq_mul]
        congr 1
        ring
    _ = ∑ x ∈ T, ∑ y ∈ T, ψ (x⁻¹ + y⁻¹) * (if y = -x then (Fintype.card F : R) else 0) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [sum_mulShift _ (IsPrimitive.of_ne_one hψ)]
        congr 1
        have hiff : x + y = 0 ↔ y = -x := by
          constructor <;> intro h <;> linear_combination h
        simp only [hiff]
        split_ifs <;> simp
    _ = ∑ x ∈ T, (Fintype.card F : R) := by
        refine sum_congr rfl fun x hx => ?_
        have hx' : -x ∈ T := by simpa [T] using ne_of_mem_erase hx
        simp only [mul_ite, mul_zero]
        rw [sum_ite_eq' T (-x)]
        simp only [hx', ↓reduceIte, inv_neg, add_neg_cancel, map_zero_eq_one, one_mul]
    _ = Fintype.card F * ((Fintype.card F : R) - 1) := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
          Nat.cast_sub Fintype.card_pos, Nat.cast_one, mul_comm]

/-- `∑_{a ≠ 0} K(a, 1)² = q² - q - 1`. -/
theorem sum_K_sq_ne_zero (hψ : ψ ≠ 1) :
    ∑ a ∈ univ.erase (0 : F), K ψ a 1 ^ 2 = (Fintype.card F : R) ^ 2 - Fintype.card F - 1 := by
  have h := sum_K_sq hψ
  rw [← add_sum_erase _ _ (mem_univ (0 : F)), K_zero_left hψ one_ne_zero] at h
  linear_combination h

end Kloosterman
