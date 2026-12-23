/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Order.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Prod.Lex.Basic

/-!
# Approval voting is strategy-proof for dichotomous preferences

Each voter approves a set of candidates; a candidate's score is the number of ballots approving
it, and the winner maximises `(score, tie-break)` lexicographically for a fixed injective
tie-break `tb`.

A voter with *dichotomous* preferences splits the candidates into a good set `G` and the rest.

* `ApprovalVoting.sincere_dominant` (Brams–Fishburn): whatever the other ballots, if some
  ballot `B` of the voter makes a good candidate win, then the sincere ballot `G` makes a good
  candidate win.
* `ApprovalVoting.exists_winner`, `ApprovalVoting.winner_unique`: the winner exists and is
  unique.
* `ApprovalVoting.winner_mem_of_approve`: approving the current winner keeps it winning
  (monotonicity).

## References

* S. J. Brams, P. C. Fishburn, *Approval voting*, Amer. Polit. Sci. Rev. 72 (1978).
-/

namespace ApprovalVoting

open Finset

variable {α : Type*} [DecidableEq α] (tb : α → ℕ)

/-- Score of `c` given the others' total `o c` and the voter's ballot `B`. -/
def score (o : α → ℕ) (B : Finset α) (c : α) : ℕ := o c + if c ∈ B then 1 else 0

/-- `w` is the winner: it beats every other candidate in `(score, tb)` order. -/
def IsWinner (o : α → ℕ) (B : Finset α) (w : α) : Prop :=
  ∀ c, c ≠ w → score o B c < score o B w ∨ (score o B c = score o B w ∧ tb c < tb w)

variable {tb}

/-- **Approval voting is strategy-proof for dichotomous preferences.** -/
theorem sincere_dominant {o : α → ℕ} {B G : Finset α} {w w' : α} (hw : IsWinner tb o B w)
    (hwG : w ∈ G) (hw' : IsWinner tb o G w') : w' ∈ G := by
  by_contra hw'G
  have hne : w ≠ w' := by rintro rfl; exact hw'G hwG
  have h1 : score o B w ≤ score o G w := by
    unfold score; simp only [hwG, ↓reduceIte]; split_ifs <;> omega
  have h2 : score o G w' ≤ score o B w' := by
    unfold score; simp only [hw'G, ↓reduceIte]; omega
  have a := hw w' hne.symm
  have b := hw' w hne
  omega

/-- **Monotonicity.** If `w` wins and the voter adds `w` to the ballot, `w` still wins. -/
theorem winner_mem_of_approve {o : α → ℕ} {B : Finset α} {w : α} (hw : IsWinner tb o B w) :
    IsWinner tb o (insert w B) w := by
  intro c hc
  have h := hw c hc
  have e1 : score o (insert w B) c = score o B c := by
    unfold score; simp only [mem_insert, hc, false_or]
  have e2 : score o B w ≤ score o (insert w B) w := by
    unfold score; simp only [mem_insert, true_or, ↓reduceIte]; split_ifs <;> omega
  rw [e1]
  omega

/-- The winner is unique. -/
theorem winner_unique {o : α → ℕ} {B : Finset α} {w w' : α} (hw : IsWinner tb o B w)
    (hw' : IsWinner tb o B w') : w = w' := by
  by_contra h
  have := hw w' (Ne.symm h)
  have := hw' w h
  omega

/-- The winner exists. -/
theorem exists_winner [Finite α] [Nonempty α] (htb : Function.Injective tb) (o : α → ℕ)
    (B : Finset α) : ∃ w, IsWinner tb o B w := by
  have := Fintype.ofFinite α
  obtain ⟨w, -, hw⟩ := exists_max_image univ (fun c => toLex (score o B c, tb c)) univ_nonempty
  refine ⟨w, fun c hc => ?_⟩
  have h := hw c (mem_univ c)
  rcases (Prod.Lex.le_iff).1 h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, lt_of_le_of_ne h2 fun e => hc (htb e)⟩

end ApprovalVoting
