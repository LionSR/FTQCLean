/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Kemeny–Young rule

Fix the pairwise support `N x y` (the number of voters ranking `x` above `y`). The **Kemeny
score** of a ranking (a list of alternatives, best first) is the total support of the
pairwise comparisons it asserts: `score l = ∑_{x before y in l} N x y`. A Kemeny ranking of a
set of alternatives maximizes the score among all its orderings.

* `KemenyYoung.score_swap`: swapping two adjacent alternatives `b, c` changes the score by
  `N c b - N b c`.
* `KemenyYoung.local_kemeny`: in a Kemeny ranking every adjacent pair `x` (above) `y` satisfies
  `N y x ≤ N x y` ("locally Kemeny").
* `KemenyYoung.condorcet_winner_head`: a Condorcet winner is ranked first in every Kemeny
  ranking (Kemeny's rule is Condorcet consistent).
* `KemenyYoung.condorcet_loser_last`: a Condorcet loser is ranked last in every Kemeny ranking.

## References

* J. G. Kemeny, *Mathematics without numbers*, Daedalus 88 (1959).
* H. P. Young, A. Levenglick, *A consistent extension of Condorcet's election principle*,
  SIAM J. Appl. Math. 35 (1978).
-/

namespace KemenyYoung

open List

variable {α : Type*} (N : α → α → ℤ)

/-- The Kemeny score of a ranking. -/
def score : List α → ℤ
  | [] => 0
  | x :: l => (l.map (N x)).sum + score l

/-- **Adjacent swap.** -/
theorem score_swap (b c : α) (post : List α) :
    ∀ pre : List α, score N (pre ++ c :: b :: post) =
      score N (pre ++ b :: c :: post) + N c b - N b c
  | [] => by
    simp only [nil_append, score, map_cons, sum_cons]
    ring
  | p :: pre => by
    simp only [cons_append, score]
    rw [score_swap b c post pre]
    have : ((pre ++ c :: b :: post).map (N p)).sum = ((pre ++ b :: c :: post).map (N p)).sum :=
      (((Perm.swap b c post).append_left pre).map (N p)).sum_eq
    rw [this]
    ring

/-- `l` is a Kemeny ranking: no rearrangement has a larger score. -/
def IsKemeny (l : List α) : Prop := ∀ l', l' ~ l → score N l' ≤ score N l

/-- **Local Kemeny property.** -/
theorem local_kemeny {l pre post : List α} {x y : α} (hopt : IsKemeny N l)
    (hl : l = pre ++ x :: y :: post) : N y x ≤ N x y := by
  have hp : pre ++ y :: x :: post ~ l := hl ▸ (Perm.swap x y post).append_left pre
  have := hopt _ hp
  rw [hl, score_swap N x y post pre] at this
  linarith

/-- **Condorcet consistency.** A Condorcet winner heads every Kemeny ranking. -/
theorem condorcet_winner_head {l : List α} {c : α} (hopt : IsKemeny N l) (hnd : l.Nodup)
    (hcl : c ∈ l) (hc : ∀ y, y ≠ c → N y c < N c y) : l.head? = some c := by
  obtain ⟨pre, post, rfl⟩ := append_of_mem hcl
  rcases eq_nil_or_concat pre with rfl | ⟨pre', b, rfl⟩
  · rfl
  · exfalso
    have hbc : b ≠ c := by
      intro h
      subst h
      simp [concat_eq_append, nodup_append] at hnd
    have := local_kemeny N hopt (pre := pre') (x := b) (y := c) (post := post)
      (by simp)
    linarith [hc b hbc]

/-- A Condorcet loser is last in every Kemeny ranking. -/
theorem condorcet_loser_last {l : List α} {c : α} (hopt : IsKemeny N l) (hnd : l.Nodup)
    (hcl : c ∈ l) (hc : ∀ y, y ≠ c → N c y < N y c) : l.getLast? = some c := by
  obtain ⟨pre, post, rfl⟩ := append_of_mem hcl
  rcases post with _ | ⟨b, post'⟩
  · simp
  · exfalso
    have hbc : b ≠ c := by
      intro h
      subst h
      simp [nodup_append] at hnd
    have := local_kemeny N hopt (pre := pre) (x := c) (y := b) (post := post') rfl
    linarith [hc b hbc]

end KemenyYoung
