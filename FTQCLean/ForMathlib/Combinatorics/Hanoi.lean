/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Ring

/-!
# The Tower of Hanoi needs exactly `2ⁿ - 1` moves

A configuration of `n` disks on three pegs is a map `Fin n → Fin 3` (disk `i` is smaller than
disk `j` iff `i < j`; the stacking order on a peg is forced). A **move** takes a disk `k` from
its peg to a peg `p`; it is legal iff no smaller disk sits on either peg.

* `Hanoi.upper`: the recursive solution moves a tower of `n` disks between any two pegs in
  `2ⁿ - 1` legal moves.
* `Hanoi.lower`: no sequence of fewer legal moves does, even when idle steps are allowed.
  The proof is the classical one, organized around the first and the last move of the
  largest disk: just before the first one and just after the last one, the other `n - 1` disks
  form a tower on the third peg (`Hanoi.first_dec`, `Hanoi.last_dec`).
* `Hanoi.optimal`: hence `2ⁿ - 1` is the minimum number of moves.

## References

* É. Lucas, *Récréations mathématiques*, vol. 3 (1893).
-/

namespace Hanoi

/-- A configuration: the peg of each disk. -/
abbrev State (n : ℕ) := Fin n → Fin 3

/-- A legal move: disk `k` goes to peg `p`, and no smaller disk is on its peg or on `p`. -/
def Move {n : ℕ} (s t : State n) : Prop :=
  ∃ k p, s k ≠ p ∧ (∀ j, j < k → s j ≠ s k ∧ s j ≠ p) ∧ t = Function.update s k p

/-- A legal move or an idle step. -/
def Step {n : ℕ} (s t : State n) : Prop := s = t ∨ Move s t

/-- Walks of length `m` along a relation. -/
inductive Walk {α : Type*} (R : α → α → Prop) : α → α → ℕ → Prop
  | nil (a : α) : Walk R a a 0
  | cons {a b c : α} {m : ℕ} : R a b → Walk R b c m → Walk R a c (m + 1)

namespace Walk

variable {α β : Type*} {R : α → α → Prop}

theorem append {a b c : α} {m m' : ℕ} (h : Walk R a b m) (h' : Walk R b c m') :
    Walk R a c (m + m') := by
  induction h with
  | nil => simpa using h'
  | cons hab _ ih =>
    rw [Nat.add_right_comm]
    exact cons hab (ih h')

theorem map {S : β → β → Prop} (f : α → β) (hf : ∀ a b, R a b → S (f a) (f b)) {a b : α}
    {m : ℕ} (h : Walk R a b m) : Walk S (f a) (f b) m := by
  induction h with
  | nil => exact nil _
  | cons hab _ ih => exact cons (hf _ _ hab) ih

end Walk

/-- The tower of all `n` disks on peg `a`. -/
def tower (n : ℕ) (a : Fin 3) : State n := fun _ => a

theorem third : ∀ a b : Fin 3, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b ∧ ∀ x, x ≠ a → x ≠ b → x = c := by
  decide

open Fin

/-- A move of `n + 1` disks either moves one of the `n` smaller disks (and projects to a move of
those), or moves the largest disk while all smaller disks avoid both pegs involved. -/
theorem move_cases {n : ℕ} {s t : State (n + 1)} (h : Move s t) :
    (Move (init s) (init t) ∧ s (last n) = t (last n)) ∨
      (init s = init t ∧ s (last n) ≠ t (last n) ∧
        ∀ j : Fin n, s j.castSucc ≠ s (last n) ∧ s j.castSucc ≠ t (last n)) := by
  obtain ⟨k, p, hk, hj, rfl⟩ := h
  rcases eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
  · left
    refine ⟨⟨k', p, hk, fun j hj' => hj _ (castSucc_lt_castSucc_iff.2 hj'), ?_⟩, ?_⟩
    · funext j
      simp only [init, Function.update_apply, castSucc_inj]
    · rw [Function.update_of_ne (castSucc_lt_last k').ne']
  · right
    refine ⟨?_, by simpa using hk, fun j => ?_⟩
    · funext j
      simp only [init, Function.update_of_ne (castSucc_lt_last j).ne]
    · simpa using hj _ (castSucc_lt_last j)

theorem step_init {n : ℕ} {s t : State (n + 1)} (h : Step s t) : Step (init s) (init t) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  rcases move_cases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inr h
  · exact Or.inl h

theorem walk_init {n : ℕ} {s t : State (n + 1)} {m : ℕ} (h : Walk Step s t m) :
    Walk Step (init s) (init t) m :=
  h.map init fun _ _ => step_init

/-- A step that moves the largest disk leaves the smaller disks as a tower on the third peg. -/
theorem big_step {n : ℕ} {s t : State (n + 1)} (h : Step s t) (hb : s (last n) ≠ t (last n)) :
    ∃ c, c ≠ s (last n) ∧ c ≠ t (last n) ∧ init s = tower n c ∧ init t = tower n c := by
  rcases h with rfl | h
  · exact absurd rfl hb
  rcases move_cases h with ⟨-, h⟩ | ⟨hi, -, hj⟩
  · exact absurd h hb
  obtain ⟨c, hca, hcb, hc⟩ := third _ _ hb
  have hs : init s = tower n c := funext fun j => hc _ (hj j).1 (hj j).2
  exact ⟨c, hca, hcb, hs, hi ▸ hs⟩

/-- **The last move of the largest disk.** Either the largest disk ends where it started, or
after its last move the smaller disks form a tower on a peg other than its final one. -/
theorem last_dec {n : ℕ} {s u : State (n + 1)} {m : ℕ} (h : Walk Step s u m) :
    s (last n) = u (last n) ∨
      ∃ c m₂, m₂ < m ∧ c ≠ u (last n) ∧ Walk Step (tower n c) (init u) m₂ := by
  induction h with
  | nil => exact Or.inl rfl
  | @cons s t u m' hst htu ih =>
    rcases ih with ih | ⟨c, m₂, hm, hc, hw⟩
    · by_cases hb : s (last n) = t (last n)
      · exact Or.inl (hb.trans ih)
      obtain ⟨c, -, hct, -, ht⟩ := big_step hst hb
      exact Or.inr ⟨c, m', Nat.lt_succ_self _, ih ▸ hct, ht ▸ walk_init htu⟩
    · exact Or.inr ⟨c, m₂, by omega, hc, hw⟩

/-- **The first and last moves of the largest disk.** If the largest disk changes peg, then
before its first move the smaller disks travel to a tower on a third peg, and after its last
move they travel from a tower on a third peg; the two phases are disjoint. -/
theorem first_dec {n : ℕ} {s u : State (n + 1)} {m : ℕ} (h : Walk Step s u m)
    (hne : s (last n) ≠ u (last n)) :
    ∃ c c' m₁ m₂, m₁ + 1 + m₂ ≤ m ∧ c ≠ s (last n) ∧ c' ≠ u (last n) ∧
      Walk Step (init s) (tower n c) m₁ ∧ Walk Step (tower n c') (init u) m₂ := by
  induction h with
  | nil => exact absurd rfl hne
  | @cons s t u m' hst htu ih =>
    by_cases hb : s (last n) = t (last n)
    · obtain ⟨c, c', m₁, m₂, hm, hc, hc', hw₁, hw₂⟩ := ih (hb ▸ hne)
      exact ⟨c, c', m₁ + 1, m₂, by omega, hb ▸ hc, hc', .cons (step_init hst) hw₁, hw₂⟩
    obtain ⟨c, hcs, hct, hs, ht⟩ := big_step hst hb
    rcases last_dec htu with h' | ⟨c', m₂, hm, hc', hw⟩
    · exact ⟨c, c, 0, m', by omega, hcs, h' ▸ hct, hs ▸ .nil _, ht ▸ walk_init htu⟩
    · exact ⟨c, c', 0, m₂, by omega, hcs, hc', hs ▸ .nil _, hw⟩

/-- **Lower bound**: moving a tower of `n` disks to another peg takes at least `2ⁿ - 1` moves,
even when idle steps are allowed. -/
theorem lower : ∀ (n : ℕ) (a b : Fin 3), a ≠ b → ∀ m, Walk Step (tower n a) (tower n b) m →
    2 ^ n - 1 ≤ m := by
  intro n
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro a b hab m h
    obtain ⟨c, c', m₁, m₂, hm, hc, hc', hw₁, hw₂⟩ := first_dec h hab
    have h₁ := ih a c (Ne.symm hc) m₁ hw₁
    have h₂ := ih c' b hc' m₂ hw₂
    have := Nat.one_le_two_pow (n := n)
    rw [pow_succ]
    omega

theorem move_snoc {n : ℕ} {s t : State n} (h : Move s t) (x : Fin 3) :
    Move (snoc (α := fun _ => Fin 3) s x) (snoc (α := fun _ => Fin 3) t x) := by
  obtain ⟨k, p, hk, hj, rfl⟩ := h
  refine ⟨k.castSucc, p, by simpa using hk, fun j hj' => ?_, snoc_update _ _ _ _⟩
  rcases eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · simpa using hj j' (castSucc_lt_castSucc_iff.1 hj')
  · exact absurd hj' (castSucc_lt_last k).not_gt

theorem snoc_tower (n : ℕ) (a : Fin 3) :
    snoc (α := fun _ => Fin 3) (tower n a) a = tower (n + 1) a := by
  funext i
  rcases eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp [tower]

/-- **Upper bound**: the recursive solution uses `2ⁿ - 1` legal moves. -/
theorem upper : ∀ (n : ℕ) (a b : Fin 3), a ≠ b →
    Walk Move (tower n a) (tower n b) (2 ^ n - 1) := by
  intro n
  induction n with
  | zero =>
    intro a b _
    rw [show tower 0 a = tower 0 b from funext fun i => i.elim0]
    exact .nil _
  | succ n ih =>
    intro a b hab
    obtain ⟨c, hca, hcb, -⟩ := third a b hab
    have w₁ := (ih a c hca.symm).map (fun s => snoc (α := fun _ => Fin 3) s a)
      fun _ _ h => move_snoc h a
    have w₃ := (ih c b hcb).map (fun s => snoc (α := fun _ => Fin 3) s b)
      fun _ _ h => move_snoc h b
    have big : Move (snoc (α := fun _ => Fin 3) (tower n c) a)
        (snoc (α := fun _ => Fin 3) (tower n c) b) := by
      refine ⟨last n, b, by simpa using hab, fun j hj => ?_, (update_snoc_last _ _ _).symm⟩
      rcases eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simpa [tower] using ⟨hca, hcb⟩
      · exact absurd hj (lt_irrefl _)
    simp only [snoc_tower] at w₁ w₃
    have hlen : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + (2 ^ n - 1 + 1) := by
      have := Nat.one_le_two_pow (n := n)
      rw [pow_succ]
      omega
    rw [hlen]
    exact w₁.append (.cons big w₃)

theorem walk_move_step {n : ℕ} {s t : State n} {m : ℕ} (h : Walk Move s t m) :
    Walk Step s t m :=
  h.map (S := Step) id fun _ _ h => Or.inr h

/-- **The Tower of Hanoi**: `2ⁿ - 1` legal moves suffice, and no fewer do. -/
theorem optimal (n : ℕ) {a b : Fin 3} (hab : a ≠ b) :
    Walk Move (tower n a) (tower n b) (2 ^ n - 1) ∧
      ∀ m, Walk Move (tower n a) (tower n b) m → 2 ^ n - 1 ≤ m :=
  ⟨upper n a b hab, fun m h => lower n a b hab m (walk_move_step h)⟩

end Hanoi
