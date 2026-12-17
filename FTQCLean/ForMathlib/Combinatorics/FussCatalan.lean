/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.CycleLemma
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# The weighted ballot theorem and Fuss–Catalan numbers

This generalizes Bertrand's ballot theorem (`CycleLemma.ballot`) to unequal vote weights, using
the same cycle-lemma argument. It then counts Łukasiewicz paths by the Fuss–Catalan numbers,
one of the variants of the Catalan numbers listed as a TODO in
`Mathlib.Combinatorics.Enumerative.Catalan.Basic`.

* `WeightedBallot.ballot` : votes for `A` count `+1` and votes for `B` count `-m`. If
  `a + b = n` and `m b ≤ a`, then `n · #(A's lead stays positive) = (a - m b) · C(n, a)`.
* `FussCatalan.card_eq_fussCatalan` : the number of paths with `(k - 1) n + 1` steps `+1` and
  `n` steps `-(k - 1)` whose partial sums stay positive is `C(k n, n) / ((k - 1) n + 1)`.
* `FussCatalan.dvd_choose` : `(k - 1) n + 1 ∣ C(k n, n)`.
* `FussCatalan.fussCatalan_two` : for `k = 2` these are the Catalan numbers.

## References

* A. Dvoretzky, Th. Motzkin, *A problem of arrangements*, Duke Math. J. 14 (1947).
* R. Graham, D. Knuth, O. Patashnik, *Concrete Mathematics*, §7.5 (Raney's lemma).
-/

namespace WeightedBallot

open Finset CycleLemma Fin.NatCast

variable {n : ℕ} [NeZero n]

/-- The step sequence of an ordering: `+1` for `true`, `-m` for `false`, extended
periodically. -/
def ext (m : ℕ) (σ : Fin n → Bool) (j : ℕ) : ℤ := if σ (j : Fin n) then 1 else -(m : ℤ)

theorem ext_per (m : ℕ) (σ : Fin n → Bool) (i : ℕ) : ext m σ (i + n) = ext m σ i := by
  simp [ext]

theorem ext_le (m : ℕ) (σ : Fin n → Bool) (i : ℕ) : ext m σ i ≤ 1 := by
  unfold ext; split_ifs <;> omega

theorem ext_rot (m : ℕ) (r : Fin n) (σ : Fin n → Bool) (j : ℕ) :
    ext m (rot r σ) j = ext m σ (r.val + j) := by
  simp only [ext, rot, Nat.cast_add, Fin.cast_val_eq_self, add_comm (r : Fin n)]
  rfl

theorem good_rot (m : ℕ) (r : Fin n) (σ : Fin n → Bool) :
    Good (ext m σ) n r.val ↔ Good (ext m (rot r σ)) n 0 := by
  simp [Good, ext_rot]

theorem S_ext (m : ℕ) {a b : ℕ} (σ : Fin n → Bool)
    (hσ : (univ.filter fun i => σ i = true).card = a) (hab : a + b = n) (hba : m * b ≤ a) :
    S (ext m σ) n = ((a - m * b : ℕ) : ℤ) := by
  rw [S, ← Fin.sum_univ_eq_sum_range]
  simp only [ext, Fin.cast_val_eq_self]
  rw [sum_ite]
  have h := card_filter_add_card_filter_not (s := univ) (fun i : Fin n => σ i = true)
  simp only [card_univ, Fintype.card_fin, hσ] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, hσ]
  have hb : (univ.filter fun i : Fin n => ¬σ i = true).card = b := by omega
  rw [hb]
  push_cast [hba]
  ring

open Classical in
theorem card_good_rot (m : ℕ) {a b : ℕ} (σ : Fin n → Bool)
    (hσ : (univ.filter fun i => σ i = true).card = a) (hab : a + b = n) (hba : m * b ≤ a) :
    (univ.filter fun r : Fin n => Good (ext m σ) n r.val).card = a - m * b := by
  rw [← card_good (fun i => ext_per m σ i) (S_ext m σ hσ hab hba) (NeZero.pos n)
    (fun i => ext_le m σ i), card_filter, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun r => if Good (ext m σ) n r then 1 else 0) n

open Classical in
/-- **The weighted ballot theorem.** Votes for `A` count `+1`, votes for `B` count `-m`. With
`a` votes for `A`, `b` for `B`, `a + b = n` and `m b ≤ a`, the orderings in which `A`'s lead
stays positive throughout satisfy `n · #(always ahead) = (a - m b) · C(n, a)`. -/
theorem ballot (m : ℕ) {a b : ℕ} (hab : a + b = n) (hba : m * b ≤ a) :
    n * ((orders n a).filter fun σ => Good (ext m σ) n 0).card = (a - m * b) * n.choose a := by
  set A := orders n a
  calc n * (A.filter fun σ => Good (ext m σ) n 0).card
      = ∑ _r : Fin n, (A.filter fun σ => Good (ext m σ) n 0).card := by simp
    _ = ∑ r : Fin n, ∑ σ ∈ A, if Good (ext m (rot r σ)) n 0 then 1 else 0 := by
        refine sum_congr rfl fun r _ => ?_
        rw [card_filter]
        refine (sum_nbij' (rot r) (rot (-r)) (fun σ hσ => rot_mem_orders r hσ)
          (fun σ hσ => rot_mem_orders (-r) hσ) (fun σ _ => rot_rot_neg r σ)
          (fun σ _ => rot_neg_rot r σ) (fun σ _ => rfl)).symm
    _ = ∑ σ ∈ A, ∑ r : Fin n, if Good (ext m σ) n r.val then 1 else 0 := by
        rw [sum_comm]; simp_rw [good_rot]
    _ = ∑ _σ ∈ A, (a - m * b) := by
        refine sum_congr rfl fun σ hσ => ?_
        rw [← card_filter]
        exact card_good_rot m σ (mem_filter.1 hσ).2 hab hba
    _ = (a - m * b) * n.choose a := by rw [sum_const, smul_eq_mul, mul_comm, card_orders]

end WeightedBallot

namespace FussCatalan

open Finset CycleLemma

/-- The Fuss–Catalan number `C(k n, n) / ((k - 1) n + 1)`. -/
def fussCatalan (k n : ℕ) : ℕ := (k * n).choose n / ((k - 1) * n + 1)

lemma choose_identity (k n : ℕ) (hk : 1 ≤ k) :
    (k * n + 1).choose n * ((k - 1) * n + 1) = (k * n + 1) * (k * n).choose n := by
  have h := Nat.choose_mul_succ_eq (k * n) n
  have h2 : k * n + 1 - n = (k - 1) * n + 1 := by
    have : n ≤ k * n := Nat.le_mul_of_pos_left n hk
    rw [Nat.sub_mul, one_mul]
    omega
  rw [h2] at h
  rw [← h, mul_comm]

open Classical in
/-- The number of **Łukasiewicz paths**: `(k - 1) n + 1` up-steps `+1` and `n` down-steps
`-(k - 1)`, every partial sum positive. Times `(k - 1) n + 1` it is `C(k n, n)`. -/
theorem card_mul (k n : ℕ) (hk : 1 ≤ k) :
    haveI : NeZero (k * n + 1) := ⟨by omega⟩
    ((orders (k * n + 1) ((k - 1) * n + 1)).filter
        fun σ => Good (WeightedBallot.ext (k - 1) σ) (k * n + 1) 0).card *
      ((k - 1) * n + 1) = (k * n).choose n := by
  have : NeZero (k * n + 1) := ⟨by omega⟩
  have hab : (k - 1) * n + 1 + n = k * n + 1 := by
    rw [Nat.sub_mul, one_mul]
    have : n ≤ k * n := Nat.le_mul_of_pos_left n hk
    omega
  have h := WeightedBallot.ballot (n := k * n + 1) (k - 1) hab (by omega)
  have hsub : (k - 1) * n + 1 - (k - 1) * n = 1 := by omega
  rw [hsub, one_mul] at h
  have hc : (k * n + 1).choose ((k - 1) * n + 1) = (k * n + 1).choose n := by
    rw [← Nat.choose_symm (by omega : (k - 1) * n + 1 ≤ k * n + 1)]
    congr 1
    omega
  rw [hc] at h
  have hid := choose_identity k n hk
  have hpos : 0 < k * n + 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [← hid, ← h]
  ring

open Classical in
/-- The Łukasiewicz path count is the Fuss–Catalan number. -/
theorem card_eq_fussCatalan (k n : ℕ) (hk : 1 ≤ k) :
    haveI : NeZero (k * n + 1) := ⟨by omega⟩
    ((orders (k * n + 1) ((k - 1) * n + 1)).filter
        fun σ => Good (WeightedBallot.ext (k - 1) σ) (k * n + 1) 0).card = fussCatalan k n := by
  rw [fussCatalan, ← card_mul k n hk, Nat.mul_div_cancel _ (by omega)]

/-- `(k - 1) n + 1` divides `C(k n, n)`. -/
theorem dvd_choose (k n : ℕ) (hk : 1 ≤ k) : (k - 1) * n + 1 ∣ (k * n).choose n := by
  classical
  exact ⟨_, (card_mul k n hk).symm.trans (mul_comm _ _)⟩

/-- For `k = 2` the Fuss–Catalan numbers are the Catalan numbers. -/
theorem fussCatalan_two (n : ℕ) : fussCatalan 2 n = catalan n := by
  rw [fussCatalan, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
  congr 1
  omega

/-- `k = 1`: there is exactly one path. -/
theorem fussCatalan_one (n : ℕ) : fussCatalan 1 n = 1 := by
  simp [fussCatalan]

end FussCatalan
