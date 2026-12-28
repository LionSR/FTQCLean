/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Parallel
import FTQCLean.Quantum.Code.Qudit.PowerBudget

/-!
# Encoding the remainder after a union of grids

New finite bound. Put an independent code on the last incomplete
grid. This replaces the number of unused sites by the optimal
redundancy of that shorter block, which is logarithmic in its length
for a fixed radius. In particular the overhead of rounding to grids
stays small even when the radius grows.
-/

open Finset

namespace QCode

variable {q n n' k k' m t d r D : ℕ}

theorem Feasible.add (hq : 2 ≤ q) (h : Feasible q n k t) (h' : Feasible q n' k' t) :
    Feasible q (n + n') (k + k') t := by
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨R,hR⟩ := h'
  obtain ⟨P,hP⟩ := hQ.parallel hR
  unfold Feasible
  rw [pow_add]
  exact hP.pad (⟨0,by omega⟩ : Fin q) (by simp)

namespace Redundancy

/-- Optimal redundancy is subadditive in block length. -/
theorem subadditive (hq : 2 ≤ q) (n m t : ℕ) :
    optimal q (n + m) t ≤ optimal q n t + optimal q m t := by
  have h := (achievable hq n t).add hq (achievable hq m t)
  have h' := minimal (by omega) h
  omega

end Redundancy

namespace PowerChecks

open Redundancy

/-- Use a separate code on the remainder. The bound needs no
minimum-length condition, as the entire block can be the remainder. -/
theorem split (hq : IsPrimePow q) (hr : 2 ≤ r) (hrm : r ∣ m)
    (hD : ∀ j ∈ paid q r t, (q.digits j).sum ≤ D)
    (hd : D + D + 1 ≤ d) (hn : n ≤ q ^ m) :
    optimal q n t ≤ 2 + count q r t * m + optimal q (n % q ^ d) t := by
  have hq' := hq.one_lt
  rcases lt_or_ge m d with h | h
  · rw [Nat.mod_eq_of_lt (hn.trans_lt (Nat.pow_lt_pow_right hq' h))]
    exact Nat.le_add_left _ _
  have hb : n / q ^ d ≤ q ^ (m - d) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < q ^ d)
    rw [← pow_add,Nat.sub_add_cancel h]
    exact (Nat.div_mul_le_self _ _).trans hn
  have hf := of_blocks hq (Or.inr rfl) hr hrm hD hd h hb le_rfl le_rfl
  have hc := minimal (Nat.sub_le _ _) hf
  have hu := subadditive hq' (n / q ^ d * q ^ d) (n % q ^ d) t
  rw [add_comm (n / q ^ d * q ^ d),Nat.mod_add_div'] at hu
  exact hu.trans (Nat.add_le_add_right (hc.trans (by omega)) _)

/-- Largest number of base-`q` digit units in any exponent below
`2t`. This is a finite integer calculation. -/
def maxDigits (q t : ℕ) := (range (2 * t)).sup fun j => (q.digits j).sum

def dimension (q t : ℕ) := 2 * maxDigits q t + 1

/-- Smallest even extension degree large enough to address the block. -/
def evenDegree (q n : ℕ) := 2 * ((Nat.clog q n + 1) / 2)

theorem evenDegree_bounds (q n : ℕ) :
    Nat.clog q n ≤ evenDegree q n ∧ evenDegree q n ≤ Nat.clog q n + 1 := by
  unfold evenDegree
  omega

theorem paid_digits (q r t : ℕ) (j : ℕ) (hj : j ∈ paid q r t) :
    (q.digits j).sum ≤ maxDigits q t := by
  have hm := mem_Icc.mp (mem_filter.mp hj).1
  exact le_sup (f := fun j => (q.digits j).sum) (mem_range.mpr (by omega))

/-- **All-length power-check bound** with a quadratic subfield.
Only the incomplete grid uses a separate encoder. -/
theorem split_even (hq : IsPrimePow q) (n t : ℕ) :
    optimal q n t ≤ 2 + count q 2 t * evenDegree q n +
      optimal q (n % q ^ dimension q t) t :=
  split hq le_rfl (dvd_mul_right 2 _) (paid_digits _ _ _)
    (by rw [dimension,two_mul]) ((Nat.clog_le_iff_le_pow hq.one_lt).mp
      (evenDegree_bounds q n).1)

/-- Numerically evaluable cost with either a fixed or a projective
code on the remainder, whichever is smaller. -/
def splitCost (q n t : ℕ) : ℕ :=
  let e := n % q ^ dimension q t
  2 + count q 2 t * evenDegree q n + min e (sufficient q e t)

theorem optimal_le_splitCost (hq : IsPrimePow q) (n t : ℕ) :
    optimal q n t ≤ splitCost q n t :=
  (split_even hq n t).trans (Nat.add_le_add_left (upper hq _ _) _)

private theorem digit_sum_lt_pow (hq : 1 < q) {j : ℕ} (hj : j < q ^ m) :
    (q.digits j).sum ≤ (q - 1) * m := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero] at hj
    simp [show j = 0 by omega]
  | succ m ih =>
    by_cases h0 : j = 0
    · simp [h0]
    have h := ih (j := j / q) ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [← pow_succ]))
    have := Nat.mod_lt j (by omega : 0 < q)
    rw [Nat.digits_eq_cons_digits_div hq h0,List.sum_cons,Nat.mul_succ]
    omega

theorem maxDigits_le (hq : 1 < q) (t : ℕ) :
    maxDigits q t ≤ (q - 1) * Nat.clog q (2 * t) :=
  Finset.sup_le fun _ hj =>
    digit_sum_lt_pow hq ((mem_range.mp hj).trans_le (Nat.le_pow_clog hq _))

/-- Each omitted multiple of `q²` saves an entire extension degree.
The bound also accounts for the two scalar checks at exponent zero. -/
theorem count_le (hq : 1 < q) (t : ℕ) :
    q ^ 2 * count q 2 t ≤ (2 * q ^ 2 - 2) * t := by
  have hq' : 0 < q ^ 2 := by positivity
  have h := Nat.mod_lt (2 * t - 1) hq'
  have h' := Nat.mod_add_div (2 * t - 1) (q ^ 2)
  rw [count,Nat.mul_sub,Nat.sub_mul,Nat.mul_sub,Nat.mul_one]
  rw [show q ^ 2 * (2 * t) = 2 * q ^ 2 * t by ring]
  omega

end PowerChecks

end QCode
