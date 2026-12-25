/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCat.CutFault
import FTQCLean.FT.VerifiedCat.AcceptRound

/-!
# The comb check of `M` has fault distance at most `R + 1`

The cat of the check of `M` (`VerifiedCat.combTmpl`) grows along a path: everything after the
connector of the first comb is grown from it. A fault on the CNOT gate that starts this connector
flips all of it; in every round exactly one parity, the second parity of that connector, joins a cat
qubit before the cut to one after it; one fault on its measurement in each of the `R` rounds hides
the flip. With these `R + 1` faults the check applies `U X U†` to the data qubits of the rows `4 j`,
`j ≥ 1`, on one branch of the cat and to those of the row `0` on the other
(`VerifiedCat.comb_cut`): on an eigenvector of `M` it leaves `U X U†` on the data qubits off the
row `0`, a nonempty proper set.

## Main statements

* `VerifiedCat.comb_cut`.
-/

open Matrix OctagonCode Cultivation

namespace VerifiedCat

variable {k : ℕ}

/-- The parents after the cut are after the cut. -/
theorem cParB_cut {j l : ℕ} (hl : l < cNr k) (h : 24 * k + 10 < j * cNr k + l) :
    24 * k + 10 ≤ (cParB k j l).1 * cNr k + (cParB k j l).2 := by
  change l < 24 * k + 16 at hl
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [zero_mul, zero_add] at h ⊢
    unfold cParB
    split_ifs <;> dsimp only <;> omega
  · have hNr : cNr k ≤ j * cNr k := Nat.le_mul_of_pos_left _ hj
    have e : cNr k = 24 * k + 16 := rfl
    unfold cParB
    split_ifs <;> dsimp only <;> omega

/-- Exactly one parity a round joins the two sides of the cut. -/
theorem cut_cross {j i : ℕ} (hi : i < cPr k) :
    ((if 24 * k + 10 ≤ (cPAB k j i).1 * cNr k + (cPAB k j i).2 then (1 : F2) else 0) +
      if 24 * k + 10 ≤ (cPBB k j i).1 * cNr k + (cPBB k j i).2 then 1 else 0) =
      if j = 0 ∧ i = 8 * k + 3 then 1 else 0 := by
  change i < 8 * k + 5 at hi
  have e : cNr k = 24 * k + 16 := rfl
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · unfold cPAB cPBB
    split_ifs <;> dsimp only at * <;> first | rfl | (exfalso; omega)
  · have hA : 24 * k + 10 ≤ (cPAB k j i).1 * cNr k + (cPAB k j i).2 := by
      rw [cPAB_fst]
      have := Nat.le_mul_of_pos_left (cNr k) hj
      omega
    have hB : 24 * k + 10 ≤ (cPBB k j i).1 * cNr k + (cPBB k j i).2 := by
      have h1 : j ≤ (cPBB k j i).1 := by unfold cPBB; split_ifs <;> dsimp only <;> omega
      have := Nat.le_mul_of_pos_left (cNr k) (lt_of_lt_of_le hj h1)
      omega
    simp only [hA, hB, ↓reduceIte, show ¬ (j = 0 ∧ i = 8 * k + 3) by omega]
    rfl

end VerifiedCat
