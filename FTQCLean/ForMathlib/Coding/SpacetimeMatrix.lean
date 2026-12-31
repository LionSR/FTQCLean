/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Row and column weights of a spacetime check matrix

Repeated rounds of the checks `A` compare the outcome of every check with the one of the round
before. The rows are pairs of a round `i` and a check `c`, the columns are data errors `(j, q)`
and outcome errors `(j, c')`. Row `(i, c)` sees the data errors of its own round in the support of
row `c` of `A`, and the outcome errors of check `c` in the rounds `i` and `i - 1`. So the rows have
two more entries than those of `A`, and every column of an outcome error has at most two entries.
-/

open Finset

namespace SpacetimeMatrix

variable {P Q α : Type*} [Fintype P] [Fintype Q] [Zero α] [DecidableEq α] {R S : ℕ}
  {M : Matrix (Fin R × Q) ((Fin R × P) ⊕ (Fin S × Q)) α} {A : Matrix Q P α}

/-- A row has at most two entries more than the check. -/
theorem hammingNorm_row_le
    (hd : ∀ i c j q, M (i, c) (.inl (j, q)) ≠ 0 → j = i ∧ A c q ≠ 0)
    (hr : ∀ i c j c', M (i, c) (.inr (j, c')) ≠ 0 → c' = c ∧ (j.val = i.val ∨ j.val + 1 = i.val))
    {w : ℕ} (hw : ∀ c, hammingNorm (A c) ≤ w) (k : Fin R × Q) : hammingNorm (M k) ≤ w + 2 := by
  obtain ⟨i, c⟩ := k
  rw [← Sum.elim_comp_inl_inr (M (i, c)), F2.hammingNorm_sumElim]
  refine add_le_add ((hammingNorm_le_card_of_injOn (S := {q | A c q ≠ 0}) Prod.snd
    (fun p hp => by simpa using (hd _ _ _ _ hp).2) fun p p' hp hp' h => ?_).trans (hw c))
    ((hammingNorm_le_card_of_injOn (S := {i.val, i.val - 1}) (fun p => p.1.val)
      (fun p hp => ?_) fun p p' hp hp' h => ?_).trans card_le_two)
  · exact Prod.ext ((hd _ _ _ _ hp).1.trans (hd _ _ _ _ hp').1.symm) h
  · have := (hr _ _ _ _ hp).2
    simp only [mem_insert, mem_singleton]
    omega
  · exact Prod.ext (Fin.ext h) ((hr _ _ _ _ hp).1.trans (hr _ _ _ _ hp').1.symm)

omit [Fintype P] in
/-- A column has at most as many entries as the column of `A`, or two. -/
theorem hammingNorm_col_le
    (hd : ∀ i c j q, M (i, c) (.inl (j, q)) ≠ 0 → j = i ∧ A c q ≠ 0)
    (hr : ∀ i c j c', M (i, c) (.inr (j, c')) ≠ 0 → c' = c ∧ (j.val = i.val ∨ j.val + 1 = i.val))
    {w : ℕ} (hw : ∀ q, hammingNorm (fun c => A c q) ≤ w) (f : (Fin R × P) ⊕ (Fin S × Q)) :
    hammingNorm (fun k => M k f) ≤ max w 2 := by
  rcases f with ⟨j, q⟩ | ⟨j, c⟩
  · refine (hammingNorm_le_card_of_injOn (S := {c | A c q ≠ 0}) Prod.snd
      (fun k hk => by simpa using (hd _ _ _ _ hk).2) fun k k' hk hk' h => ?_).trans
      ((hw q).trans (le_max_left _ _))
    exact Prod.ext ((hd _ _ _ _ hk).1.symm.trans (hd _ _ _ _ hk').1) h
  · refine (hammingNorm_le_card_of_injOn (S := {j.val, j.val + 1}) (fun k => k.1.val)
      (fun k hk => ?_) fun k k' hk hk' h => ?_).trans (card_le_two.trans (le_max_right _ _))
    · have := (hr _ _ _ _ hk).2
      simp only [mem_insert, mem_singleton]
      omega
    · exact Prod.ext (Fin.ext h) ((hr _ _ _ _ hk).1.symm.trans (hr _ _ _ _ hk').1)

end SpacetimeMatrix
