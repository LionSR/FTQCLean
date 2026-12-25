/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted counting of non-backtracking words

Let `J` be a finite alphabet with an involution `inv` (the steps of a lattice walk and their
reversals). A word is *non-backtracking* if no letter `j` is followed by `inv j`. The word is read
by a walker: the letter `j` moves the walker from `u` to `act u j` and has the weight `w u j ≥ 0`,
and the reversed step has the same weight, `w (act u j) (inv j) = w u j`. If `ρ > 0` satisfies
`∑ j, w u j / (ρ + w u j) ≤ 1` for every `u`, then the non-backtracking words of length `n + 1` have
total weight at most `K ρ ^ n`, where `K` bounds every `ρ + w u j`.

For `Δ` letters of equal weight `w` the condition is `(Δ - 1) w ≤ ρ`, the usual count of
non-backtracking walks. For unequal weights it is weaker than `∑ w j ≤ ρ`. For weights that do not
depend on `u` it is the exact condition for the spectral radius of the transfer matrix to be at most
`ρ`, because `j ↦ 1 / (ρ + w j)` is then a positive eigenvector.

## Main definitions

* `NBWord.weight act w u l`: the weight of the word `l` for a walker that starts at `u`.
* `NBWord.nbSum inv act w n u i`: the total weight, from `u`, of the non-backtracking words of
  length `n` that may follow the letter `i`.

## Main statements

* `NBWord.nbSum_le`: `nbSum inv act w n (act u i) i ≤ K ρ ^ n / (ρ + w u i)`.
* `NBWord.sum_words_le`: the total weight of the words of length `n + 1` is at most `K ρ ^ n`.
-/

open Finset

namespace NBWord

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The words of length `n` in which no letter `j` is followed by `inv j`. -/
def words (inv : J → J) : ℕ → Finset (List J)
  | 0 => {[]}
  | n + 1 => (univ ×ˢ words inv n).filter (fun x => ∀ j ∈ x.2.head?, j ≠ inv x.1) |>.image
      fun x => x.1 :: x.2

theorem mem_words {inv : J → J} {n : ℕ} {l : List J} :
    l ∈ words inv n ↔ l.length = n ∧ l.IsChain fun i j => j ≠ inv i := by
  induction n generalizing l with
  | zero =>
    simp only [words, mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, h ▸ List.isChain_nil⟩, fun h => h.1⟩
  | succ n ih =>
    simp only [words, mem_image, mem_filter, mem_product, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨i, l, ⟨hl, hh⟩, rfl⟩
      obtain ⟨h1, h2⟩ := ih.1 hl
      exact ⟨by simp [h1], List.isChain_cons.2 ⟨hh, h2⟩⟩
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h1
      | cons i l =>
        obtain ⟨hh, h2⟩ := List.isChain_cons.1 h2
        exact ⟨i, l, ⟨ih.2 ⟨by simpa using h1, h2⟩, hh⟩, rfl⟩

variable {V : Type*}

/-- The weight of a word for a walker that starts at `u`. -/
def weight (act : V → J → V) (w : V → J → ℝ) : V → List J → ℝ
  | _, [] => 1
  | u, j :: l => w u j * weight act w (act u j) l

/-- The total weight, for a walker at `u`, of the non-backtracking words of length `n` that may
follow the letter `i`. -/
def nbSum (inv : J → J) (act : V → J → V) (w : V → J → ℝ) : ℕ → V → J → ℝ
  | 0, _, _ => 1
  | n + 1, u, i => ∑ j with j ≠ inv i, w u j * nbSum inv act w n (act u j) j

theorem sum_words_follow (inv : J → J) (act : V → J → V) (w : V → J → ℝ) (n : ℕ) (u : V) (i : J) :
    ∑ l ∈ words inv n with ∀ j ∈ l.head?, j ≠ inv i, weight act w u l =
      nbSum inv act w n u i := by
  induction n generalizing u i with
  | zero => simp [words, nbSum, weight, filter_singleton]
  | succ n ih =>
    simp only [words, nbSum]
    rw [filter_image, sum_image (by rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h; simpa using h)]
    simp only [List.head?_cons, Option.mem_some_iff, forall_eq', weight]
    simp_rw [← ih, mul_sum]
    rw [sum_sigma']
    refine sum_bij' (fun x _ => ⟨x.1, x.2⟩) (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, mem_product, mem_univ, true_and, mem_sigma] at h ⊢
      exact ⟨h.2, h.1⟩
    · rintro ⟨a, b⟩ h
      simp only [mem_filter, mem_product, mem_univ, true_and, mem_sigma] at h ⊢
      exact ⟨h.2, h.1⟩
    · intros; rfl
    · intros; rfl
    · intros; rfl

variable {inv : J → J} {act : V → J → V} {w : V → J → ℝ} {ρ K : ℝ}

/-- **Transfer bound**: `(u, j) ↦ 1 / (ρ + w u j)` is a supersolution of the transfer recursion. -/
theorem nbSum_le (hw : ∀ u j, 0 ≤ w u j) (hsymm : ∀ u j, w (act u j) (inv j) = w u j)
    (hρ : 0 < ρ) (hsum : ∀ u, ∑ j, w u j / (ρ + w u j) ≤ 1) (hK : ∀ u j, ρ + w u j ≤ K) (n : ℕ)
    (u : V) (i : J) : nbSum inv act w n (act u i) i ≤ K * ρ ^ n / (ρ + w u i) := by
  have hpos : ∀ u j, 0 < ρ + w u j := fun u j => add_pos_of_pos_of_nonneg hρ (hw u j)
  have hK0 : 0 ≤ K := (hpos u i).le.trans (hK u i)
  induction n generalizing u i with
  | zero => simpa [nbSum] using (one_le_div (hpos u i)).2 (hK u i)
  | succ n ih =>
    set v := act u i
    have hsplit : ∑ j with j ≠ inv i, w v j / (ρ + w v j) ≤ ρ / (ρ + w u i) := by
      have h1 := sum_filter_add_sum_filter_not univ (fun j => j ≠ inv i)
        (fun j => w v j / (ρ + w v j))
      have h2 : (univ.filter fun j => ¬ j ≠ inv i) = {inv i} := by ext; simp
      rw [h2, sum_singleton, hsymm] at h1
      have h3 : ρ / (ρ + w u i) = 1 - w u i / (ρ + w u i) := by
        rw [eq_sub_iff_add_eq, ← add_div, div_self (hpos u i).ne']
      linarith [hsum v]
    calc nbSum inv act w (n + 1) v i
        = ∑ j with j ≠ inv i, w v j * nbSum inv act w n (act v j) j := rfl
      _ ≤ ∑ j with j ≠ inv i, K * ρ ^ n * (w v j / (ρ + w v j)) := by
          refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (ih v j) (hw v j)).trans_eq ?_
          ring
      _ = K * ρ ^ n * ∑ j with j ≠ inv i, w v j / (ρ + w v j) := by rw [mul_sum]
      _ ≤ K * ρ ^ n * (ρ / (ρ + w u i)) := mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = K * ρ ^ (n + 1) / (ρ + w u i) := by ring

/-- **The weighted count of non-backtracking words**: for a walker that starts at `u`, the words of
length `n + 1` have total weight at most `K ρ ^ n`. -/
theorem sum_words_le (hw : ∀ u j, 0 ≤ w u j) (hsymm : ∀ u j, w (act u j) (inv j) = w u j)
    (hρ : 0 < ρ) (hsum : ∀ u, ∑ j, w u j / (ρ + w u j) ≤ 1) (hK0 : 0 ≤ K)
    (hK : ∀ u j, ρ + w u j ≤ K) (n : ℕ) (u : V) :
    ∑ l ∈ words inv (n + 1), weight act w u l ≤ K * ρ ^ n := by
  have h : ∑ l ∈ words inv (n + 1), weight act w u l =
      ∑ j, w u j * nbSum inv act w n (act u j) j := by
    simp_rw [← sum_words_follow, mul_sum]
    simp only [words]
    rw [sum_image (by rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h; simpa using h), sum_sigma']
    refine sum_bij' (fun x _ => ⟨x.1, x.2⟩) (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simpa using h
    · rintro ⟨a, b⟩ h
      simpa using h
    · intros; rfl
    · intros; rfl
    · intros; rfl
  rw [h]
  calc ∑ j, w u j * nbSum inv act w n (act u j) j
      ≤ ∑ j, K * ρ ^ n * (w u j / (ρ + w u j)) := by
        refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left
          (nbSum_le hw hsymm hρ hsum hK n u j) (hw u j)).trans_eq ?_
        ring
    _ = K * ρ ^ n * ∑ j, w u j / (ρ + w u j) := by rw [mul_sum]
    _ ≤ K * ρ ^ n := mul_le_of_le_one_right (by positivity) (hsum u)

end NBWord
