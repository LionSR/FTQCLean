/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# A binary Sidon set partitioned into triples

Use the multiplicative subgroup of order `2^m + 1` in a binary
field of degree `2m`. See Czerwinski and Pott, *On large Sidon
sets*, arXiv:2411.12911v3, p. 2, for the Sidon construction and
references [17, 18]. We give the direct norm proof. When `m` is
odd we also index the subgroup by orbits of the cube roots of unity
and prove that each orbit is the nonzero part of a binary plane.
-/

open Function

namespace NormOneSidon

variable {K : Type*} [Field K] [CharP K 2] {m M : ℕ}

private theorem product {x y : K} (hx : x ^ (2 ^ m + 1) = 1)
    (hy : y ^ (2 ^ m + 1) = 1) : (x + y) ^ 2 ^ m * (x * y) = x + y := by
  rw [pow_succ] at hx hy
  rw [add_pow_char_pow]
  linear_combination y * hx + x * hy

/-- Sidon property of the circle of norm one (Czerwinski and Pott,
p. 2). A nonzero sum determines the two summands up to order. -/
theorem sidon {x y z w : K} (hx : x ^ (2 ^ m + 1) = 1) (hy : y ^ (2 ^ m + 1) = 1)
    (hz : z ^ (2 ^ m + 1) = 1) (hw : w ^ (2 ^ m + 1) = 1)
    (hne : x ≠ y) (he : x + y = z + w) : x = z ∨ x = w := by
  have hp : x * y = z * w := by
    apply mul_left_cancel₀ (pow_ne_zero (2 ^ m) (mt CharTwo.add_eq_zero.mp hne))
    rw [product hx hy, he, product hz hw]
  have : (x - z) * (x - w) = 0 := by linear_combination x * he - hp
  simpa only [mul_eq_zero, sub_eq_zero] using this

/-- Each generator of the circle indexes three letters at every site. -/
def point (a : K) (p : Fin M × Fin 3) : K := a ^ (p.1.val + p.2.val * M)

variable {a : K}

omit [CharP K 2] in
theorem on_circle (ha : orderOf a = 2 ^ m + 1) (p : Fin M × Fin 3) :
    point a p ^ (2 ^ m + 1) = 1 := by
  rw [point, ← pow_mul, mul_comm, pow_mul, ← ha, pow_orderOf_eq_one, one_pow]

omit [CharP K 2] in
theorem point_ne (ha : orderOf a = 2 ^ m + 1) (p : Fin M × Fin 3) : point a p ≠ 0 := by
  intro hp
  have := on_circle ha p
  simp [hp] at this

omit [CharP K 2] in
theorem point_injective (ha : orderOf a = 3 * M) :
    Injective (point a : Fin M × Fin 3 → K) := by
  have h (i : Fin M) (b : Fin 3) : i.val + b.val * M < orderOf a := by
    rw [ha]
    fin_cases b <;> simp <;> omega
  rintro ⟨i, b⟩ ⟨j, c⟩ he
  have ht : i.val + b.val * M = j.val + c.val * M :=
    pow_injOn_Iio_orderOf (Set.mem_Iio.mpr (h i b)) (Set.mem_Iio.mpr (h j c)) he
  fin_cases b <;> fin_cases c <;> simp at ht ⊢ <;> omega

omit [CharP K 2] in
theorem cube_root (ha : orderOf a = 3 * M) (hm : 0 < M) :
    (a ^ M) ^ 2 + a ^ M + 1 = 0 := by
  have h₁ : a ^ M ≠ 1 := fun he => by
    have hh := orderOf_dvd_of_pow_eq_one he
    rw [ha] at hh
    have := Nat.le_of_dvd hm hh
    omega
  have h₃ : (a ^ M) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, ← ha, pow_orderOf_eq_one]
  apply mul_left_cancel₀ (sub_ne_zero.mpr h₁)
  rw [mul_zero]
  linear_combination h₃

/-- One orbit is one binary two-dimensional plane with zero removed. -/
theorem point_add (ha : orderOf a = 3 * M) (i : Fin M) :
    point a (i, 0) + point a (i, 1) = point a (i, 2) := by
  have h₂ := cube_root ha (Nat.zero_lt_of_lt i.isLt)
  have ht : 1 + a ^ M = (a ^ M) ^ 2 :=
    CharTwo.add_eq_zero.mp (by rw [add_comm, ← add_assoc, add_right_comm]; exact h₂)
  simp only [point, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, add_zero,
    pow_add, mul_comm 2 M, pow_mul]
  rw [← ht, mul_add, mul_one]

/-- A generator of the norm-one circle. -/
theorem generator (hm : 0 < m) :
    ∃ a : GaloisField 2 (2 * m), orderOf a = 2 ^ m + 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 (2 * m))ˣ)
  rw [Nat.card_units, GaloisField.card 2 _ (by omega)] at hg
  have hd : 2 ^ m + 1 ∣ orderOf g := by
    rw [hg, Nat.mul_comm 2 m, pow_mul]
    refine ⟨2 ^ m - 1, ?_⟩
    have hh : 0 < 2 ^ m := by positivity
    rw [Nat.mul_sub, mul_one, add_mul, one_mul, sq]
    omega
  refine ⟨↑(g ^ (orderOf g / (2 ^ m + 1))), ?_⟩
  rw [orderOf_units, orderOf_pow_orderOf_div (by exact (orderOf_pos g).ne') hd]

theorem three_dvd (hm : Odd m) : 3 ∣ 2 ^ m + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [show (2 : ZMod 3) = -1 by decide, hm.neg_one_pow, neg_add_cancel]

end NormOneSidon
