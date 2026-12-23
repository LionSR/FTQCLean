/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# The cycle lemma and the ballot theorem

Let `x₀, x₁, …` be an `n`-periodic sequence of integers with every step `xᵢ ≤ 1` and with
period sum `k ≥ 0`. A **good shift** is a starting point `i` such that all partial sums
`x_i + ⋯ + x_{i+l-1}` (`1 ≤ l ≤ n`) of the rotated sequence are positive.

* `CycleLemma.card_good` (Dvoretzky–Motzkin cycle lemma): exactly `k` of the `n` shifts
  `0 ≤ i < n` are good.
* `CycleLemma.good_iff`: `i` is good iff the partial sums after `i` stay strictly above the
  partial sum at `i` forever.
* `CycleLemma.ballot` (Bertrand's ballot theorem): among the `C(a+b, a)` orderings of `a`
  votes for `A` and `b ≤ a` votes for `B`, the number in which `A` is strictly ahead
  throughout the count, times `a + b`, equals `(a - b) · C(a+b, a)`.

The ballot theorem follows from the cycle lemma by double counting pairs (ordering, good
rotation): each ordering has exactly `a - b` good rotations, and each "always ahead" ordering
arises from exactly `a + b` pairs.

## References

* A. Dvoretzky, Th. Motzkin, *A problem of arrangements*, Duke Math. J. 14 (1947).
* J. Bertrand, *Solution d'un problème*, C. R. Acad. Sci. Paris 105 (1887).
-/

namespace CycleLemma

open Finset

variable (x : ℕ → ℤ)

/-- Partial sums `S m = x₀ + ⋯ + x_{m-1}`. -/
def S (m : ℕ) : ℤ := ∑ i ∈ range m, x i

theorem S_succ (m : ℕ) : S x (m + 1) = S x m + x m := sum_range_succ _ _

/-- The partial sums of the sequence rotated to start at `i`. -/
theorem sum_shift (i l : ℕ) : ∑ r ∈ range l, x (i + r) = S x (i + l) - S x i := by
  rw [S, S, sum_range_add, add_sub_cancel_left]

/-- `i` is a good shift (for period `n`): every partial sum of the rotated sequence of length
`1 ≤ l ≤ n` is positive. -/
def Good (n i : ℕ) : Prop := ∀ l, 1 ≤ l → l ≤ n → 0 < ∑ r ∈ range l, x (i + r)

section Main

variable {x} {n k : ℕ} (hper : ∀ i, x (i + n) = x i) (hsum : S x n = k)
include hper hsum

theorem S_add (j : ℕ) : S x (j + n) = S x j + k := by
  rw [add_comm, S, sum_range_add, ← S, hsum]
  simp_rw [add_comm n, hper]
  rw [← S, add_comm]

variable (hn : 0 < n) (hle : ∀ i, x i ≤ 1)
include hn

theorem good_iff (i : ℕ) : Good x n i ↔ ∀ j, i < j → S x i < S x j := by
  simp_rw [Good, sum_shift, sub_pos]
  constructor
  · intro h j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hij
      by_cases hj : j ≤ i + n
      · have := h (j - i) (by omega) (by omega)
        rwa [Nat.add_sub_cancel' hij.le] at this
      · have h1 := ih (j - n) (by omega) (by omega)
        have h2 := S_add hper hsum (j - n)
        rw [Nat.sub_add_cancel (by omega)] at h2
        have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
        linarith
  · intro h l hl _
    exact h _ (by omega)

theorem exists_min : ∃ j₀ < n, ∀ j, S x j₀ ≤ S x j := by
  obtain ⟨j₀, hj₀, hmin⟩ := exists_min_image (range n) (S x) ⟨0, mem_range.2 hn⟩
  refine ⟨j₀, mem_range.1 hj₀, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < n
    · exact hmin j (mem_range.2 hj)
    · have h1 := ih (j - n) (by omega)
      have h2 := S_add hper hsum (j - n)
      rw [Nat.sub_add_cancel (by omega)] at h2
      have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      linarith

open Classical in
include hle in
/-- **The cycle lemma** (Dvoretzky–Motzkin). Exactly `k` of the `n` rotations are good. -/
theorem card_good : ((range n).filter (Good x n)).card = k := by
  obtain ⟨j₀, hj₀, hmin⟩ := exists_min hper hsum hn
  have hfar : ∀ j, n ≤ j → S x j₀ + k ≤ S x j := by
    intro j hj
    have h2 := S_add hper hsum (j - n)
    rw [Nat.sub_add_cancel hj] at h2
    linarith [hmin (j - n)]
  have hcard : (Ico (S x j₀) (S x j₀ + k)).card = k := by
    rw [Int.card_Ico]; simp
  rw [← hcard]
  refine card_bij (fun i _ => S x i) ?_ ?_ ?_
  · intro i hi
    rw [mem_filter, mem_range, good_iff hper hsum hn] at hi
    rw [mem_Ico]
    refine ⟨hmin i, ?_⟩
    have := hi.2 (j₀ + n) (by omega)
    linarith [S_add hper hsum j₀]
  · intro i hi i' hi' h
    rw [mem_filter, good_iff hper hsum hn] at hi hi'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd h (hi.2 i' hlt).ne
    · exact absurd h (hi'.2 i hlt).ne'
  · intro t ht
    rw [mem_Ico] at ht
    set T := (range n).filter (fun j => S x j ≤ t)
    have hT : T.Nonempty := ⟨j₀, mem_filter.2 ⟨mem_range.2 hj₀, ht.1⟩⟩
    set i := T.max' hT
    have hiT : i ∈ T := max'_mem T hT
    rw [mem_filter, mem_range] at hiT
    have habove : ∀ j, i < j → t < S x j := by
      intro j hij
      by_contra hc
      rw [not_lt] at hc
      by_cases hjn : j < n
      · exact absurd (le_max' T j (mem_filter.2 ⟨mem_range.2 hjn, hc⟩)) (not_le.2 hij)
      · linarith [hfar j (by omega)]
    refine ⟨i, ?_, ?_⟩
    · rw [mem_filter, mem_range, good_iff hper hsum hn]
      exact ⟨hiT.1, fun j hj => lt_of_le_of_lt hiT.2 (habove j hj)⟩
    · have h1 := habove (i + 1) (by omega)
      rw [S_succ] at h1
      linarith [hle i, hiT.2]

end Main

section Ballot

open Fin.NatCast

variable {n : ℕ} [NeZero n]

/-- The `±1` sequence of an ordering of votes (`true` = a vote for `A`), extended
periodically. -/
def ext (σ : Fin n → Bool) (j : ℕ) : ℤ := if σ (j : Fin n) then 1 else -1

/-- Rotation of an ordering by `r`. -/
def rot (r : Fin n) (σ : Fin n → Bool) : Fin n → Bool := fun i => σ (i + r)

theorem ext_per (σ : Fin n → Bool) (i : ℕ) : ext σ (i + n) = ext σ i := by
  simp [ext]

theorem ext_le (σ : Fin n → Bool) (i : ℕ) : ext σ i ≤ 1 := by
  unfold ext; split_ifs <;> norm_num

theorem ext_rot (r : Fin n) (σ : Fin n → Bool) (j : ℕ) :
    ext (rot r σ) j = ext σ (r.val + j) := by
  simp only [ext, rot, Nat.cast_add, Fin.cast_val_eq_self, add_comm (r : Fin n)]
  rfl

theorem good_rot (r : Fin n) (σ : Fin n → Bool) :
    Good (ext σ) n r.val ↔ Good (ext (rot r σ)) n 0 := by
  simp [Good, ext_rot]

theorem S_ext {a b : ℕ} (σ : Fin n → Bool) (hσ : (univ.filter fun i => σ i = true).card = a)
    (hab : a + b = n) (hba : b ≤ a) : S (ext σ) n = ((a - b : ℕ) : ℤ) := by
  rw [S, ← Fin.sum_univ_eq_sum_range]
  simp only [ext, Fin.cast_val_eq_self]
  rw [sum_ite]
  have h := card_filter_add_card_filter_not (s := univ) (fun i : Fin n => σ i = true)
  simp only [card_univ, Fintype.card_fin, hσ] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg, hσ]
  push_cast [hba]
  omega

open Classical in
theorem card_good_rot {a b : ℕ} (σ : Fin n → Bool)
    (hσ : (univ.filter fun i => σ i = true).card = a) (hab : a + b = n) (hba : b ≤ a) :
    (univ.filter fun r : Fin n => Good (ext σ) n r.val).card = a - b := by
  rw [← card_good (fun i => ext_per σ i) (S_ext σ hσ hab hba) (NeZero.pos n)
    (fun i => ext_le σ i), card_filter, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun r => if Good (ext σ) n r then 1 else 0) n

/-- Orderings with exactly `a` votes for `A`. -/
abbrev orders (n a : ℕ) : Finset (Fin n → Bool) :=
  univ.filter fun σ => (univ.filter fun i => σ i = true).card = a

theorem rot_mem_orders {a : ℕ} (r : Fin n) {σ : Fin n → Bool} (hσ : σ ∈ orders n a) :
    rot r σ ∈ orders n a := by
  rw [mem_filter] at hσ ⊢
  refine ⟨mem_univ _, ?_⟩
  rw [← hσ.2]
  exact card_equiv (Equiv.addRight r) (fun i => by
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]; rfl)

theorem rot_rot_neg (r : Fin n) (σ : Fin n → Bool) : rot (-r) (rot r σ) = σ := by
  funext i; simp [rot]

theorem rot_neg_rot (r : Fin n) (σ : Fin n → Bool) : rot r (rot (-r) σ) = σ := by
  funext i; simp [rot]

omit [NeZero n] in
theorem card_orders (a : ℕ) : (orders n a).card = n.choose a := by
  have h : n.choose a = (powersetCard a (univ : Finset (Fin n))).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [h]
  refine card_nbij' (fun σ => univ.filter fun i => σ i = true) (fun s i => decide (i ∈ s))
    ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [mem_coe, mem_filter] at hσ
    rw [mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, hσ.2⟩
  · intro s hs
    rw [mem_coe, mem_powersetCard] at hs
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    simpa using hs.2
  · intro σ _
    funext i; simp
  · intro s _
    ext i; simp

open Classical in
/-- **Bertrand's ballot theorem.** If `A` receives `a` votes and `B` receives `b ≤ a` votes,
`a + b = n`, then the number of orderings of the count in which `A` is strictly ahead
throughout satisfies `n · #(always ahead) = (a - b) · C(n, a)`. -/
theorem ballot {a b : ℕ} (hab : a + b = n) (hba : b ≤ a) :
    n * ((orders n a).filter fun σ => Good (ext σ) n 0).card = (a - b) * n.choose a := by
  set A := orders n a
  calc n * (A.filter fun σ => Good (ext σ) n 0).card
      = ∑ _r : Fin n, (A.filter fun σ => Good (ext σ) n 0).card := by simp
    _ = ∑ r : Fin n, ∑ σ ∈ A, if Good (ext (rot r σ)) n 0 then 1 else 0 := by
        refine sum_congr rfl fun r _ => ?_
        rw [card_filter]
        refine (sum_nbij' (rot r) (rot (-r)) (fun σ hσ => rot_mem_orders r hσ)
          (fun σ hσ => rot_mem_orders (-r) hσ) (fun σ _ => rot_rot_neg r σ)
          (fun σ _ => rot_neg_rot r σ) (fun σ _ => rfl)).symm
    _ = ∑ σ ∈ A, ∑ r : Fin n, if Good (ext σ) n r.val then 1 else 0 := by
        rw [sum_comm]; simp_rw [good_rot]
    _ = ∑ _σ ∈ A, (a - b) := by
        refine sum_congr rfl fun σ hσ => ?_
        rw [← card_filter]
        exact card_good_rot σ (mem_filter.1 hσ).2 hab hba
    _ = (a - b) * n.choose a := by rw [sum_const, smul_eq_mul, mul_comm, card_orders]

end Ballot

end CycleLemma
