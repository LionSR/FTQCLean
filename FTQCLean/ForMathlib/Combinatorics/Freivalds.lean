/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic

/-!
# Freivalds' algorithm

To check a claimed matrix product `A B = C`, pick a random vector `r` with entries from a
finite set `S` and test `A (B r) = C r` (quadratic time). If `A B ≠ C`, the test passes for at
most a `1 / |S|` fraction of the vectors `r ∈ Sⁿ` (over a ring without zero divisors).

* `Freivalds.card_kernel_mul_le`: if `D ≠ 0` then `#{r ∈ Sⁿ | D r = 0} · |S| ≤ |S|ⁿ`;
* `Freivalds.freivalds`: the error bound for the product check;
* `Freivalds.freivalds_bool`: with `0/1` vectors the error probability is at most `1/2`.
-/

namespace Freivalds

open Finset Matrix

variable {R : Type*} [Ring R] [NoZeroDivisors R] [DecidableEq R]
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The finite sample space `Sⁿ`. -/
def space (S : Finset R) : Finset (n → R) := Fintype.piFinset fun _ => S

omit [Ring R] [NoZeroDivisors R] [DecidableEq R] in
theorem card_space (S : Finset R) : (space (n := n) S).card = S.card ^ Fintype.card n := by
  rw [space, Fintype.card_piFinset, prod_const, card_univ]

omit [NoZeroDivisors R] [DecidableEq R] [Fintype m] in
theorem mulVec_update (D : Matrix m n R) (r : n → R) (j : n) (s : R) (i : m) :
    (D *ᵥ Function.update r j s) i = (D *ᵥ r) i + D i j * (s - r j) := by
  simp only [mulVec, dotProduct]
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single j]
  · simp [mul_sub]
  · intro k _ hk
    simp [Function.update_of_ne hk]
  · simp

/-- **Freivalds' lemma**: a nonzero matrix kills at most a `1 / |S|` fraction of `Sⁿ`. -/
theorem card_kernel_mul_le (D : Matrix m n R) (hD : D ≠ 0) (S : Finset R) :
    ((space S).filter fun r => D *ᵥ r = 0).card * S.card ≤ (space (n := n) S).card := by
  obtain ⟨i, j, hij⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (Matrix.ext h)
  set Z := (space S).filter fun r => D *ᵥ r = 0
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => Function.update p.1 j p.2)
  · intro p hp
    simp only [coe_product, Set.mem_prod, mem_coe, Z, mem_filter, space,
      Fintype.mem_piFinset] at hp
    rw [space, mem_coe, Fintype.mem_piFinset]
    intro k
    rcases eq_or_ne k j with rfl | hk
    · simpa using hp.2
    · simp only [Function.update_of_ne hk]; exact hp.1.1 k
  · rintro ⟨r, s⟩ hp ⟨r', s'⟩ hp' h
    simp only [coe_product, Set.mem_prod, mem_coe, Z, mem_filter] at hp hp'
    have hs : s = s' := by simpa using congrFun h j
    subst hs
    have h1 := mulVec_update D r j s i
    have h2 := mulVec_update D r' j s i
    simp only at h
    rw [h, hp.1.2] at h1
    rw [hp'.1.2, h1] at h2
    simp only [Pi.zero_apply, zero_add] at h2
    have h3 : D i j * (r' j - r j) = 0 := by
      have : D i j * (r' j - r j) = D i j * (s - r j) - D i j * (s - r' j) := by
        rw [← mul_sub, sub_sub_sub_cancel_left]
      rw [this, h2, sub_self]
    have hrj : r j = r' j := by
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 hij
      · exact (sub_eq_zero.mp h4).symm
    have : r = r' := by
      funext k
      rcases eq_or_ne k j with rfl | hk
      · exact hrj
      · have := congrFun h k
        simpa [Function.update_of_ne hk] using this
    simp [this]

/-- **Freivalds' algorithm**: if `A B ≠ C`, at most `|S|ⁿ / |S|` vectors `r ∈ Sⁿ` pass the
check `A (B r) = C r`. -/
theorem freivalds {l : Type*} [Fintype l] (A : Matrix m l R) (B : Matrix l n R)
    (C : Matrix m n R) (h : A * B ≠ C) (S : Finset R) :
    ((space S).filter fun r => A *ᵥ (B *ᵥ r) = C *ᵥ r).card * S.card ≤
      S.card ^ Fintype.card n := by
  rw [← card_space]
  convert card_kernel_mul_le (A * B - C) (sub_ne_zero.mpr h) S using 4
  rw [sub_mulVec, mulVec_mulVec, sub_eq_zero]

/-- With random `0/1` vectors, a wrong product passes with probability at most `1/2`. -/
theorem freivalds_bool [Nontrivial R] {l : Type*} [Fintype l] (A : Matrix m l R)
    (B : Matrix l n R) (C : Matrix m n R) (h : A * B ≠ C) :
    2 * ((space {0, 1}).filter fun r => A *ᵥ (B *ᵥ r) = C *ᵥ r).card ≤
      2 ^ Fintype.card n := by
  have := freivalds A B C h {0, 1}
  rw [card_pair zero_ne_one, mul_comm] at this
  exact this

end Freivalds
