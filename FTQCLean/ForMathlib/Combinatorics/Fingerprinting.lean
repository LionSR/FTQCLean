/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Polynomial fingerprinting

A string `x ∈ Fⁿ` over a finite field is fingerprinted by evaluating `Pₓ(X) = ∑ xᵢ Xⁱ` at a
random point. Distinct strings collide at fewer than `n` points:

* `Fingerprinting.card_collide_le`: if `x ≠ y` then `#{r | Pₓ(r) = P_y(r)} ≤ n - 1`.

Consequences:

* `Fingerprinting.equality_protocol`: the public-coin protocol for **equality** in which Alice
  sends `Pₓ(r)` (`log |F|` bits) errs with probability at most `(n - 1) / |F|`; with
  `|F| ≥ n²` this is `O(log n)` bits with error `< 1 / n`, versus `n + 1` bits
  deterministically;
* `Fingerprinting.karp_rabin`: in **Karp–Rabin pattern matching**, the number of
  (false-match position, random point) pairs is at most `#positions · (m - 1)`.
-/

namespace Fingerprinting

open Finset Polynomial

variable {F : Type*} [Field F] {n : ℕ}

/-- The fingerprint polynomial of a string. -/
noncomputable def poly (x : Fin n → F) : F[X] := ∑ i, C (x i) * X ^ (i : ℕ)

theorem eval_poly (x : Fin n → F) (r : F) : (poly x).eval r = ∑ i, x i * r ^ (i : ℕ) := by
  simp [poly, eval_finsetSum]

theorem coeff_poly (x : Fin n → F) (i : Fin n) : (poly x).coeff i = x i := by
  simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp only [ite_eq_right_iff]
    exact fun h => absurd (Fin.ext h).symm hj
  · simp

theorem natDegree_poly_le (x : Fin n → F) : (poly x).natDegree ≤ n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  omega

theorem poly_sub (x y : Fin n → F) : poly x - poly y = poly (x - y) := by
  simp only [poly, ← sum_sub_distrib, Pi.sub_apply, C_sub, sub_mul]

/-- **Fingerprints of distinct strings collide at fewer than `n` points.** -/
theorem card_collide_le [Fintype F] [DecidableEq F] {x y : Fin n → F} (hxy : x ≠ y) :
    (univ.filter fun r : F => (poly x).eval r = (poly y).eval r).card ≤ n - 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have hD : poly (x - y) ≠ 0 := by
    intro h
    have := coeff_poly (x - y) i
    rw [h, coeff_zero, Pi.sub_apply] at this
    exact hi (sub_eq_zero.mp this.symm)
  calc (univ.filter fun r : F => (poly x).eval r = (poly y).eval r).card
      ≤ (poly (x - y)).roots.toFinset.card := by
        apply card_le_card
        intro r hr
        simp only [mem_filter] at hr
        rw [Multiset.mem_toFinset, mem_roots hD, IsRoot, ← poly_sub, eval_sub, hr.2, sub_self]
    _ ≤ (poly (x - y)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (poly (x - y)).natDegree := card_roots' _
    _ ≤ n - 1 := natDegree_poly_le _

/-- **Randomized equality**: the fingerprint protocol errs on at most `n - 1` of the `|F|`
random points, and never errs when `x = y`. -/
theorem equality_protocol [Fintype F] [DecidableEq F] (x y : Fin n → F) :
    (x = y → ∀ r : F, (poly x).eval r = (poly y).eval r) ∧
      (x ≠ y → (univ.filter fun r : F => (poly x).eval r = (poly y).eval r).card ≤ n - 1) :=
  ⟨fun h _ => h ▸ rfl, card_collide_le⟩

/-- **Karp–Rabin pattern matching.** For a pattern `p` of length `m` and windows `w j`
(`j ∈ J`) of a text, false matches — windows different from `p` whose fingerprint agrees
at the random point — occur in at most `#J · (m - 1)` (window, point) pairs. -/
theorem karp_rabin [Fintype F] [DecidableEq F] {m : ℕ} {ι : Type*} (J : Finset ι)
    (p : Fin m → F) (w : ι → Fin m → F) :
    ((J.filter fun j => w j ≠ p) ×ˢ univ |>.filter fun jr : ι × F =>
        (poly (w jr.1)).eval jr.2 = (poly p).eval jr.2).card ≤ J.card * (m - 1) := by
  classical
  rw [card_filter, sum_product]
  calc ∑ j ∈ J.filter fun j => w j ≠ p, ∑ r : F,
        (if (poly (w j)).eval r = (poly p).eval r then 1 else 0)
      ≤ ∑ _j ∈ J.filter fun j => w j ≠ p, (m - 1) := sum_le_sum fun j hj => by
        rw [← card_filter]; exact card_collide_le (mem_filter.mp hj).2
    _ ≤ ∑ _j ∈ J, (m - 1) := sum_le_sum_of_subset (filter_subset _ _)
    _ = J.card * (m - 1) := by rw [sum_const, smul_eq_mul]

end Fingerprinting
