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

section Cut

/-- A shortcut for the equality of qubits, which keeps the search for instances short. -/
local instance instDecEqQubitOctagonCut (k : ℕ) : DecidableEq (Qubit k) := instDecidableEqSum

variable (k)

/-- The cat qubits after the cut: those of the comb from the start of the first connector on. -/
noncomputable def cutSet : Finset (Qubit k ⊕ Fin (octNB k)) :=
  (Finset.Ico (24 * k + 10) (combTmpl k).N).image (lab (octLayout k) (combTmpl k) 0)

variable {k}

theorem ind_cutSet {n : ℕ} (hn : n < (combTmpl k).N) :
    ind (cutSet k) (lab (octLayout k) (combTmpl k) 0 n) = if 24 * k + 10 ≤ n then 1 else 0 := by
  unfold ind cutSet
  congr 1
  apply propext
  constructor
  · intro h
    obtain ⟨n', hn', h'⟩ := Finset.mem_image.1 h
    rw [Finset.mem_Ico] at hn'
    have := lab_injOn (octLayout k) (combTmpl k) 0 combTmpl_valid combTmpl_N_le
      (Set.mem_Iio.2 hn'.2) (Set.mem_Iio.2 hn) h'
    omega
  · intro h
    exact Finset.mem_image.2 ⟨n, Finset.mem_Ico.2 ⟨h, hn⟩, rfl⟩

theorem combTmpl_par_cut : (combTmpl k).par (24 * k + 10) = 0 := by
  have hl : 24 * k + 10 < cNr k := by simp only [cNr]; omega
  have := combTmpl_par (k := k) (j := 0) hl
  rw [zero_mul, zero_add] at this
  rw [this]
  have h1 : ¬ 24 * k + 10 < 16 * k + 7 := by omega
  simp [cParB, h1]

theorem combTmpl_N_gt : 24 * k + 10 < (combTmpl k).N := by
  change 24 * k + 10 < (2 * k + 1) * (24 * k + 16)
  nlinarith

/-- **Every data qubit off the row `0` is after the cut, and every data qubit on it before.** -/
theorem mem_cutSet (q : Qubit k) : Sum.inl q ∈ cutSet k ↔ (octPos q).2 ≠ 0 := by
  have e : cNr k = 24 * k + 16 := rfl
  constructor
  · intro h
    obtain ⟨n, hn, hq⟩ := Finset.mem_image.1 h
    rw [Finset.mem_Ico] at hn
    obtain ⟨o, ho, hdq⟩ := lab_eq_inl _ _ _ hq
    obtain ⟨j, l, hl, rfl, -⟩ := combN_dec hn.2
    rw [combTmpl_sl hl] at ho
    unfold catSlot at ho
    split_ifs at ho with h1
    obtain rfl := Option.some.inj ho
    change octPos q = 0 + _ at hdq
    rw [zero_add] at hdq
    rw [hdq]
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Nat.cast_eq_zero, false_or]
    rintro rfl
    simp only [zero_mul, zero_add] at hn
    omega
  · intro h
    obtain ⟨i, hi, j, hj, hq⟩ := octPos_range q
    have hj0 : j ≠ 0 := by rintro rfl; simp [hq] at h
    have hl : 16 * k + 7 + i < cNr k := by omega
    refine Finset.mem_image.2 ⟨j * cNr k + (16 * k + 7 + i), Finset.mem_Ico.2 ⟨?_,
      enc_lt_mul hl hj⟩, ?_⟩
    · have := Nat.le_mul_of_pos_left (cNr k) (Nat.pos_of_ne_zero hj0)
      omega
    · refine lab_of_dpos _ _ _ (o := octPos q) ?_ (by simp [octLayout])
      rw [combTmpl_sl hl, hq]
      simp only [catSlot, show 16 * k + 7 ≤ 16 * k + 7 + i ∧ 16 * k + 7 + i < 24 * k + 10 by omega,
        and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
      push_cast
      ring

end Cut

end VerifiedCat
