/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Log

/-!
# The Josephus problem

People stand in a circle; counting starts at the head of the list and every `k`-th person is
removed, counting resuming with the next person. We formalize the process on lists and prove:

* `Josephus.survivor_eq`: the survivor of a list `l` is `l[pos k l.length]`, where
  `pos k (n+1) = (pos k n + k) % (n+1)` is the classical Josephus recurrence;
* `Josephus.pos_two`: for `k = 2` the closed form `pos 2 n = 2 (n - 2 ^ ⌊log₂ n⌋)`.
-/

namespace Josephus

variable {α : Type*}

/-- The survivor of the counting-out game, removing every `k`-th person. -/
def survivor (k : ℕ) : List α → Option α
  | [] => none
  | [a] => some a
  | a :: b :: rest => survivor k ((a :: b :: rest).rotate (k - 1)).tail
termination_by l => l.length
decreasing_by simp

/-- The Josephus recurrence: the (0-indexed) position of the survivor among `n` people. -/
def pos (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (pos k n + k) % (n + 1)

theorem pos_lt (k : ℕ) {n : ℕ} (hn : 0 < n) : pos k n < n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  exact Nat.mod_lt _ (by omega)

theorem pos_succ (k n : ℕ) : pos k (n + 1) = (pos k n + k) % (n + 1) := rfl

theorem survivor_eq (k : ℕ) (hk : 1 ≤ k) : ∀ l : List α, survivor k l = l[pos k l.length]?
  | [] => by simp [survivor]
  | [a] => by simp [survivor, pos, Nat.mod_one]
  | a :: b :: rest => by
    have hlen : (((a :: b :: rest).rotate (k - 1)).tail).length = rest.length + 1 := by simp
    rw [survivor, survivor_eq k hk ((a :: b :: rest).rotate (k - 1)).tail, hlen]
    have hi := pos_lt k (n := rest.length + 1) (by omega)
    have hL : (a :: b :: rest).length = rest.length + 2 := by simp
    rw [hL, pos_succ k (rest.length + 1),
      List.getElem?_eq_getElem (by rw [List.length_tail, List.length_rotate]; omega),
      List.getElem?_eq_getElem (by rw [hL]; exact Nat.mod_lt _ (by omega)),
      List.getElem_tail, List.getElem_rotate]
    congr 2
    rw [hL]
    congr 1
    omega
termination_by l => l.length

/-- For `k = 2` one removal step moves the first person to the back and drops the second. -/
theorem survivor_two_cons (a b : α) (rest : List α) :
    survivor 2 (a :: b :: rest) = survivor 2 (rest ++ [a]) := by
  rw [survivor]
  simp

/-- The closed form of the `k = 2` Josephus problem: writing `n = 2 ^ m + r` with
`r < 2 ^ m`, the survivor is at position `2 r`. -/
theorem pos_two {n : ℕ} (hn : 0 < n) : pos 2 n = 2 * (n - 2 ^ Nat.log 2 n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp [pos]
    rw [pos_succ, ih hn']
    have h1 := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hn')
    have h2 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    rw [Nat.pow_succ] at h2
    set m := Nat.log 2 n
    rcases Nat.lt_or_ge (n + 1) (2 ^ m * 2) with h | h
    · have hlog : Nat.log 2 (n + 1) = m :=
        Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [Nat.pow_succ]; exact h)
      rw [hlog, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlog : Nat.log 2 (n + 1) = m + 1 :=
        Nat.log_eq_of_pow_le_of_lt_pow (by rw [Nat.pow_succ]; omega)
          (by rw [Nat.pow_succ, Nat.pow_succ]; omega)
      rw [hlog, Nat.pow_succ, show 2 * (n - 2 ^ m) + 2 = n + 1 by omega, Nat.mod_self]
      omega

/-- The survivor of `0, 1, …, n-1` with every second person removed. -/
theorem survivor_range {n : ℕ} (hn : 0 < n) :
    survivor 2 (List.range n) = some (2 * (n - 2 ^ Nat.log 2 n)) := by
  rw [survivor_eq 2 (by omega), List.length_range, pos_two hn, List.getElem?_range]
  have h1 := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hn)
  have h2 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  rw [Nat.pow_succ] at h2
  omega

example : survivor 2 (List.range 41) = some 18 := by
  rw [survivor_range (by omega)]
  decide

end Josephus
