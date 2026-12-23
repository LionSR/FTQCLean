/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat

/-!
# Wythoff's game

Two piles of tokens; a move removes any positive number of tokens from one pile, or the same
positive number from both piles; the player who cannot move loses. Define
`a n = mex {a i, a i + i : i < n}` and `b n = a n + n`.

* `Wythoff.a_strictMono`, `Wythoff.b_strictMono`: both sequences increase strictly.
* `Wythoff.exists_eq_a_or_b`, `Wythoff.a_ne_b`: the values `a n, b n` (`n ≥ 1`) partition the
  positive integers (they form a complementary pair of sequences).
* `Wythoff.no_move_within`: no move leads from a position `(a n, b n)` or `(b n, a n)` to
  another such position;
* `Wythoff.exists_move_into`: every other position has a move to one of them.
* `Wythoff.kernel_unique`: a set of positions with these two properties is unique (by
  well-founded induction on the total number of tokens), so these are exactly the
  P-positions (losing positions for the player to move).

(Wythoff showed that `a n = ⌊n φ⌋` and `b n = ⌊n φ²⌋`, `φ` the golden ratio.)

## References

* W. A. Wythoff, *A modification of the game of Nim*, Nieuw Arch. Wisk. 7 (1907).
-/

namespace Wythoff

open Finset

/-- `a n = mex {a i, a i + i : i < n}`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m | ∀ i, (h : i < n) → a i ≠ m ∧ a i + i ≠ m}
termination_by n
decreasing_by assumption

/-- `b n = a n + n`. -/
noncomputable def b (n : ℕ) : ℕ := a n + n

/-- The values excluded at step `n`. -/
noncomputable def excl (n : ℕ) : Finset ℕ := (range n).image a ∪ (range n).image b

theorem mem_excl {n m : ℕ} : m ∈ excl n ↔ ∃ i < n, a i = m ∨ b i = m := by
  simp only [excl, mem_union, mem_image, mem_range]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi, Or.inl h⟩
    · exact ⟨i, hi, Or.inr h⟩
  · rintro ⟨i, hi, h | h⟩
    · exact Or.inl ⟨i, hi, h⟩
    · exact Or.inr ⟨i, hi, h⟩

theorem a_eq (n : ℕ) : a n = sInf {m | m ∉ excl n} := by
  rw [a]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, mem_excl, not_exists, not_and, not_or, b]

theorem a_spec (n : ℕ) : a n ∉ excl n ∧ ∀ m < a n, m ∈ excl n := by
  have hne : {m | m ∉ excl n}.Nonempty := by
    obtain ⟨m, hm⟩ := (excl n).exists_nat_subset_range
    exact ⟨m, fun h => notMem_range_self (hm h)⟩
  rw [a_eq]
  exact ⟨Nat.sInf_mem hne, fun m hm => by
    by_contra h; exact Nat.notMem_of_lt_sInf hm h⟩

theorem a_zero : a 0 = 0 := by
  have := (a_spec 0).2
  by_contra h
  have := this 0 (by omega)
  simp [excl] at this

theorem a_lt_succ (n : ℕ) : a n < a (n + 1) := by
  rcases lt_or_ge (a n) (a (n + 1)) with h | h
  · exact h
  · exfalso
    rcases h.lt_or_eq with h | h
    · -- `a (n+1) < a n`, so `a (n+1) ∈ excl n ⊆ excl (n+1)`
      have h1 := (a_spec n).2 _ h
      have : a (n + 1) ∈ excl (n + 1) := by
        rw [mem_excl] at h1 ⊢
        obtain ⟨i, hi, hh⟩ := h1
        exact ⟨i, by omega, hh⟩
      exact (a_spec (n + 1)).1 this
    · exact (a_spec (n + 1)).1 (mem_excl.2 ⟨n, by omega, Or.inl h.symm⟩)

theorem a_strictMono : StrictMono a := strictMono_nat_of_lt_succ a_lt_succ

theorem b_strictMono : StrictMono b := fun m n h => by
  have := a_strictMono h; unfold b; omega

theorem le_a (n : ℕ) : n ≤ a n := by
  induction n with
  | zero => omega
  | succ n ih => have := a_lt_succ n; omega

/-- The sequences `a, b` cover every positive integer. -/
theorem exists_eq_a_or_b {m : ℕ} (hm : 0 < m) : ∃ n, 1 ≤ n ∧ (a n = m ∨ b n = m) := by
  have := (a_spec (m + 1)).2 m (by have := le_a (m + 1); omega)
  obtain ⟨i, -, h⟩ := mem_excl.1 this
  refine ⟨i, ?_, h⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [b, a_zero] at h; omega
  · exact hi

/-- No value is both an `a` and a `b` (with positive indices). -/
theorem a_ne_b {i j : ℕ} (hj : 1 ≤ j) : a i ≠ b j := by
  intro h
  rcases lt_or_ge j i with hji | hij
  · exact (a_spec i).1 (mem_excl.2 ⟨j, hji, Or.inr h.symm⟩)
  · have := a_strictMono.monotone hij
    unfold b at h; omega

theorem a_injective : Function.Injective a := a_strictMono.injective

theorem b_injective : Function.Injective b := b_strictMono.injective

/-- One move. -/
def Move (p q : ℕ × ℕ) : Prop :=
  (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
    (∃ k, 0 < k ∧ q.1 + k = p.1 ∧ q.2 + k = p.2)

/-- The claimed P-positions. -/
def S : Set (ℕ × ℕ) := {p | ∃ n, p = (a n, b n) ∨ p = (b n, a n)}

theorem pos_idx {k v : ℕ} (hk : v = a k ∨ v = b k) (hv : 0 < v) : 1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp only [b, a_zero] at hk; omega
  · exact h

/-- A positive value determines the pair of `S` it belongs to. -/
theorem pair_of_value {n m : ℕ} {v : ℕ} (hv : v = a n ∨ v = b n) (hw : v = a m ∨ v = b m)
    (hpos : 0 < v) : n = m := by
  have hn := pos_idx hv hpos
  have hm := pos_idx hw hpos
  rcases hv with rfl | rfl <;> rcases hw with h | h
  · exact a_injective h
  · exact absurd h (a_ne_b hm)
  · exact absurd h.symm (a_ne_b hn)
  · exact b_injective h

theorem mem_S {x y : ℕ} : (x, y) ∈ S ↔ ∃ n, (x = a n ∧ y = b n) ∨ (x = b n ∧ y = a n) := by
  simp [S]

theorem mem_S_swap {x y : ℕ} : (x, y) ∈ S ↔ (y, x) ∈ S := by
  simp only [mem_S]
  constructor <;> rintro ⟨n, h | h⟩ <;> exact ⟨n, by tauto⟩

/-- In `S` the first coordinate determines the second. -/
theorem snd_unique {x y y' : ℕ} (h : (x, y) ∈ S) (h' : (x, y') ∈ S) : y = y' := by
  rw [mem_S] at h h'
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  have ln := le_a n
  have lm := le_a m
  have bn : b n = a n + n := rfl
  have bm : b m = a m + m := rfl
  rcases Nat.eq_zero_or_pos x with hx | hx
  · rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hm with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · have : n = m := pair_of_value (by tauto) (by tauto) hx
    subst this
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hm with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

theorem fst_unique {x x' y : ℕ} (h : (x, y) ∈ S) (h' : (x', y) ∈ S) : x = x' :=
  snd_unique (mem_S_swap.1 h) (mem_S_swap.1 h')

theorem no_move_within {p q : ℕ × ℕ} (hp : p ∈ S) (hq : q ∈ S) : ¬ Move p q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩)
  · simp only at h1 h2
    subst h2
    exact absurd (fst_unique hq hp) h1.ne
  · simp only at h1 h2
    subst h1
    exact absurd (snd_unique hq hp) h2.ne
  · simp only at h1 h2
    rw [mem_S] at hp hq
    obtain ⟨n, hn⟩ := hp
    obtain ⟨m, hm⟩ := hq
    have bn : b n = a n + n := rfl
    have bm : b m = a m + m := rfl
    have ham : m ≤ n → a m ≤ a n := fun h => a_strictMono.monotone h
    have han : n ≤ m → a n ≤ a m := fun h => a_strictMono.monotone h
    rcases hn with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hm with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
      rcases le_total m n with hmn | hmn <;>
      first | (have := ham hmn; omega) | (have := han hmn; omega)

theorem exists_move_into {p : ℕ × ℕ} (hp : p ∉ S) : ∃ q ∈ S, Move p q := by
  -- reduce to `x ≤ y` by symmetry
  have key : ∀ x y, x ≤ y → (x, y) ∉ S → ∃ q ∈ S, Move (x, y) q := by
    intro x y hxy hS
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · refine ⟨(0, 0), ⟨0, Or.inl (by simp [b, a_zero])⟩, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
      by_contra h
      exact hS ⟨0, Or.inl (by simp [b, a_zero]; omega)⟩
    obtain ⟨n, hn1, hn⟩ := exists_eq_a_or_b hx
    rcases hn with rfl | rfl
    · rcases lt_trichotomy y (b n) with hy | rfl | hy
      · -- move both piles down to `(a d, b d)`, `d = y - a n < n`
        have hy' : y < a n + n := hy
        obtain ⟨d, hd_def⟩ : ∃ d, d = y - a n := ⟨_, rfl⟩
        have hd : d < n := by omega
        have had := a_strictMono hd
        refine ⟨(a d, b d), ⟨d, Or.inl rfl⟩, Or.inr (Or.inr ⟨a n - a d, by omega, ?_, ?_⟩)⟩
        · simp only; omega
        · simp only [b]; omega
      · exact absurd ⟨n, Or.inl rfl⟩ hS
      · exact ⟨(a n, b n), ⟨n, Or.inl rfl⟩, Or.inr (Or.inl ⟨rfl, hy⟩)⟩
    · -- `x = b n`: move the second pile down to `a n < b n ≤ y`
      refine ⟨(b n, a n), ⟨n, Or.inr rfl⟩, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
      have : a n + n ≤ y := hxy
      simp only; omega
  obtain ⟨x, y⟩ := p
  rcases le_total x y with h | h
  · exact key x y h hp
  · have hS' : (y, x) ∉ S := by
      rintro ⟨n, hn | hn⟩
      · exact hp ⟨n, Or.inr (by simp only [Prod.mk.injEq] at hn ⊢; exact ⟨hn.2, hn.1⟩)⟩
      · exact hp ⟨n, Or.inl (by simp only [Prod.mk.injEq] at hn ⊢; exact ⟨hn.2, hn.1⟩)⟩
    obtain ⟨⟨q1, q2⟩, ⟨n, hq⟩, hmove⟩ := key y x h hS'
    refine ⟨(q2, q1), ⟨n, ?_⟩, ?_⟩
    · rcases hq with hq | hq
      · simp only [Prod.mk.injEq] at hq; exact Or.inr (by rw [hq.1, hq.2])
      · simp only [Prod.mk.injEq] at hq; exact Or.inl (by rw [hq.1, hq.2])
    · rcases hmove with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inr ⟨k, hk, h2, h1⟩)

/-- **Kernel uniqueness.** A set of positions closed under neither moving within it nor
missing it from outside is unique; hence `S` is the set of P-positions. -/
theorem kernel_unique {T : Set (ℕ × ℕ)} (hT1 : ∀ p ∈ T, ∀ q ∈ T, ¬ Move p q)
    (hT2 : ∀ p ∉ T, ∃ q ∈ T, Move p q) : T = S := by
  have hdec : ∀ p q, Move p q → q.1 + q.2 < p.1 + p.2 := by
    rintro p q (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩) <;> omega
  ext p
  induction h : p.1 + p.2 using Nat.strong_induction_on generalizing p with
  | _ s ih =>
    have ih' : ∀ q, Move p q → (q ∈ T ↔ q ∈ S) := fun q hq =>
      ih _ (h ▸ hdec p q hq) q rfl
    constructor
    · intro hpT
      by_contra hpS
      obtain ⟨q, hqS, hmove⟩ := exists_move_into hpS
      exact hT1 p hpT q ((ih' q hmove).2 hqS) hmove
    · intro hpS
      by_contra hpT
      obtain ⟨q, hqT, hmove⟩ := hT2 p hpT
      exact no_move_within hpS ((ih' q hmove).1 hqT) hmove

end Wythoff
