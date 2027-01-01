/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.MagicCheck.FlaggedPairsB

/-!
# The pair certificate of the `Z`-flagged `d = 3` check

Every pair of distinct faults of `FlaggedCertificate.faults` is accepted (`pair_ok`). Frames are
linear, so the frame of a pair is the sum of the two frames. The 415 416 pairs are checked by
kernel `decide` in 15 parts of at most 30 000 pairs each: five in `FlaggedPairsA`, five in
`FlaggedPairsB` (which imports `FlaggedPairsA`, so the two are built one after the other),
five here, so that no `lean` process holds all of them. Measured peaks of the three
`lean` processes: 4.9, 4.5 and 4.7 GB.
-/

namespace FlaggedCertificate

-- The kernel checks below run one after another, to bound the memory.
set_option Elab.async false

theorem rows10 : rows 425 65 = true := by decide +kernel
theorem rows11 : rows 490 77 = true := by decide +kernel
theorem rows12 : rows 567 101 = true := by decide +kernel
theorem rows13 : rows 668 40 = true := by decide +kernel
theorem rows14 : rows 708 204 = true := by decide +kernel



/-- **Every pair of distinct faults is accepted.** -/
theorem pair_ok {i j : ℕ} (hi : i < 912) (hj : j < 912) (hij : i ≠ j) :
    accept ((fm i).1 ^^ (fm j).1) ((fm i).2.1 ^^^ (fm j).2.1) ((fm i).2.2 ^^^ (fm j).2.2) =
      true := by
  have hrow : ∀ i < 912, rowOK (frs.drop i) = true := fun i hi => by
    have h : ∀ lo n, rows lo n = true → lo ≤ i → i < lo + n → rowOK (frs.drop i) = true :=
      fun lo n h h1 h2 => by
        have := rowsL_spec _ n h (i - lo) (by omega)
        rwa [List.drop_drop, Nat.add_sub_cancel' h1] at this
    by_cases h0 : i < 34; · exact h 0 34 rows0 (by omega) h0
    by_cases h1 : i < 68; · exact h 34 34 rows1 (by omega) h1
    by_cases h2 : i < 104; · exact h 68 36 rows2 (by omega) h2
    by_cases h3 : i < 142; · exact h 104 38 rows3 (by omega) h3
    by_cases h4 : i < 181; · exact h 142 39 rows4 (by omega) h4
    by_cases h5 : i < 223; · exact h 181 42 rows5 (by omega) h5
    by_cases h6 : i < 267; · exact h 223 44 rows6 (by omega) h6
    by_cases h7 : i < 315; · exact h 267 48 rows7 (by omega) h7
    by_cases h8 : i < 367; · exact h 315 52 rows8 (by omega) h8
    by_cases h9 : i < 425; · exact h 367 58 rows9 (by omega) h9
    by_cases h10 : i < 490; · exact h 425 65 rows10 (by omega) h10
    by_cases h11 : i < 567; · exact h 490 77 rows11 (by omega) h11
    by_cases h12 : i < 668; · exact h 567 101 rows12 (by omega) h12
    by_cases h13 : i < 708; · exact h 668 40 rows13 (by omega) h13
    exact h 708 204 rows14 (by omega) (by omega)
  have key : ∀ i j, i < j → j < 912 →
      accept ((fm i).1 ^^ (fm j).1) ((fm i).2.1 ^^^ (fm j).2.1) ((fm i).2.2 ^^^ (fm j).2.2) =
        true := fun i j hlt hj => by
    have hi' : i < frs.length := by rw [frs_length]; omega
    have hj' : j < frs.length := by rw [frs_length]; omega
    have h := hrow i (by omega)
    rw [List.drop_eq_getElem_cons hi', rowOK, List.all_eq_true] at h
    have hmem : frs[j] ∈ frs.drop (i + 1) := List.mem_iff_getElem.2
      ⟨j - (i + 1), by rw [List.length_drop]; omega, by rw [List.getElem_drop]; congr 1; omega⟩
    have h2 := h _ hmem
    rw [fm, fm, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
    exact h2
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h hj
  · have := key j i h hi
    rwa [Bool.xor_comm, Nat.xor_comm (fm j).2.1, Nat.xor_comm (fm j).2.2] at this

end FlaggedCertificate
