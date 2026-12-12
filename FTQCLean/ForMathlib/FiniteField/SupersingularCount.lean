/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Point counts of supersingular curves

Let `F` be a finite field of odd characteristic with `q` elements and quadratic character `χ`.

* `card_curve`: the affine curve `y² = f(x)` has `q + ∑ₓ χ(f(x))` points;
* `card_curve_of_odd`: if `f` is odd and `q ≡ 3 (mod 4)` (so `χ(-1) = -1`), the curve has exactly
  `q` affine points; in particular `y² = x³ + a x` has `q` points (`card_cubic_ax`);
* `card_cubic_b`: if `x ↦ x³` is a bijection of `F` (e.g. `q ≡ 2 (mod 3)`), then `y² = x³ + b` has
  exactly `q` affine points (`card_cubic_b_of_coprime`).

With the point at infinity these curves have `q + 1` points: they are supersingular.
-/

open Finset

namespace SupersingularCount

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The affine points of `y² = f(x)`. -/
def curve (f : F → F) : Finset (F × F) := univ.filter fun p => p.2 ^ 2 = f p.1

/-- **Point count via the quadratic character**. -/
theorem card_curve (hF : ringChar F ≠ 2) (f : F → F) :
    (#(curve f) : ℤ) = Fintype.card F + ∑ x, quadraticChar F (f x) := by
  have h : #(curve f) = ∑ x : F, #{y : F | y ^ 2 = f x}.toFinset := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun x _ => ?_
    refine card_nbij' (fun p => p.2) (fun y => (x, y)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [curve, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        Set.coe_toFinset] at hp ⊢
      rw [← hp.2]; exact hp.1
    · intro y hy
      simp only [curve, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        Set.coe_toFinset] at hy ⊢
      exact ⟨hy, trivial⟩
    · intro p hp
      simp only [curve, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      rw [← hp.2]
    · intro y _
      rfl
  rw [h]
  push_cast
  simp only [quadraticChar_card_sqrts hF, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  ring

/-- If `f` is odd and `χ(-1) = -1`, the character sum vanishes. -/
theorem sum_of_odd (f : F → F) (hf : ∀ x, f (-x) = -f x) (h1 : quadraticChar F (-1) = -1) :
    ∑ x, quadraticChar F (f x) = 0 := by
  have h : ∑ x, quadraticChar F (f (-x)) = -∑ x, quadraticChar F (f x) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [hf, neg_eq_neg_one_mul, map_mul, h1]
    ring
  have h' : ∑ x, quadraticChar F (f (-x)) = ∑ x, quadraticChar F (f x) :=
    Equiv.sum_comp (Equiv.neg F) (fun x => quadraticChar F (f x))
  linarith

/-- An odd `f` with `q ≡ 3 (mod 4)` gives exactly `q` affine points. -/
theorem card_curve_of_odd (hF : ringChar F ≠ 2) (h1 : quadraticChar F (-1) = -1) (f : F → F)
    (hf : ∀ x, f (-x) = -f x) : #(curve f) = Fintype.card F := by
  have := card_curve hF f
  rw [sum_of_odd f hf h1, add_zero] at this
  exact_mod_cast this

/-- `y² = x³ + a x` has exactly `q` affine points when `q ≡ 3 (mod 4)`. -/
theorem card_cubic_ax (hF : ringChar F ≠ 2) (h1 : quadraticChar F (-1) = -1) (a : F) :
    #(curve fun x => x ^ 3 + a * x) = Fintype.card F :=
  card_curve_of_odd hF h1 _ fun x => by ring

/-- If cubing is a bijection, `y² = x³ + b` has exactly `q` affine points. -/
theorem card_cubic_b (hF : ringChar F ≠ 2) (hcube : Function.Bijective fun x : F => x ^ 3)
    (b : F) : #(curve fun x => x ^ 3 + b) = Fintype.card F := by
  have := card_curve hF fun x => x ^ 3 + b
  have hs : ∑ x : F, quadraticChar F (x ^ 3 + b) = 0 := by
    rw [Function.Bijective.sum_comp hcube (fun u => quadraticChar F (u + b))]
    exact (Equiv.sum_comp (Equiv.addRight b) (fun u => quadraticChar F u)).trans
      (quadraticChar_sum_zero hF)
  rw [hs, add_zero] at this
  exact_mod_cast this

omit [DecidableEq F] in
/-- Cubing is a bijection when `3` is coprime to `q - 1`. -/
theorem cube_bijective (h : Nat.Coprime 3 (Fintype.card F - 1)) :
    Function.Bijective fun x : F => x ^ 3 := by
  refine Finite.injective_iff_bijective.mp fun x y hxy => ?_
  by_cases hy : y = 0
  · subst hy
    simpa using hxy
  · have hx : x ≠ 0 := fun hx =>
      hy ((pow_eq_zero_iff (n := 3) (by norm_num)).mp (by rw [← hxy, hx]; ring))
    have h3 : (x / y) ^ 3 = 1 := by rw [div_pow, hxy, div_self (pow_ne_zero _ hy)]
    have hq : (x / y) ^ (Fintype.card F - 1) = 1 :=
      FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero hx hy)
    have := pow_gcd_eq_one.mpr ⟨h3, hq⟩
    rw [h, pow_one] at this
    exact (div_eq_one_iff_eq hy).mp this

theorem card_cubic_b_of_coprime (hF : ringChar F ≠ 2) (h : Nat.Coprime 3 (Fintype.card F - 1))
    (b : F) : #(curve fun x => x ^ 3 + b) = Fintype.card F :=
  card_cubic_b hF (cube_bijective h) b

end SupersingularCount
