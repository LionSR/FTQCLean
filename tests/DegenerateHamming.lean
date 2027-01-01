/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.DegenerateHamming

/-!
# Small rank changes and large support costs

The consequences below concern all stabilizers with the stated parameters.
They do not require a particular encoder or a syndrome extraction circuit.
-/

open Finset StabCode

namespace DegenerateHammingTests

variable {ι : Type*} [Fintype ι] {S : StabCode ι}

/-- Extend the old regression range `n ≤ 59` at distance five. -/
theorem distance_five (hd : S.DistGE 5) (hdeg : S.IsDegenerateFor 2) :
    2 ^ (S.numLogical + 1) * ∑ i ∈ range 3, 3 ^ i * (Fintype.card ι - 4).choose i ≤
      2 ^ Fintype.card ι :=
  degenerate_hamming hd hdeg

/-- One thousand qubits at distance three. Degeneracy alone costs at
least one check beyond the twelve-check sphere bound. -/
theorem costs_thirteen (hn : Fintype.card ι = 1000)
    (hd : S.DistGE 3) (hdeg : S.IsDegenerateFor 1) : 13 ≤ S.rank := by
  have h := degenerate_hamming_rank hd hdeg
  rw [hn] at h
  by_contra! hr
  exact (show 4096 < 2 * QCode.volume 1 (1000 - 2 * 1) by
    norm_num [QCode.volume, sum_range_succ]).not_ge
      (h.trans (Nat.pow_le_pow_right (by decide) (show S.rank ≤ 12 by omega)))

/-- With 988 logical qubits, *every* nonidentity check must touch at
least 318 sites, irrespective of the chosen generators. -/
theorem no_light_checks (hn : Fintype.card ι = 1000) (hk : S.numLogical = 988)
    (hd : S.DistGE 3) {v : Symp ι F2} (hv : v ∈ S.hat) (hv0 : v ≠ 0) :
    318 ≤ Symp.weight v := by
  by_contra! hwt
  have hr : S.rank = 12 := by have := S.rank_add_numLogical; omega
  have h := Symp.local_hamming_bound_of_le (t := 1) (distGE_iff_symp.mp hd)
    (show #(Symp.support v) ≤ 317 from Nat.le_of_lt_succ hwt)
    (Symp.one_le_localRank hv hv0) (by omega)
  change 2 ^ 1 * QCode.volume 1 (Fintype.card ι - 317) ≤ 2 ^ S.rank at h
  norm_num [hn, hr, QCode.volume, sum_range_succ] at h

/-- Twenty independent checks in one patch add twenty checks to the
twelve still needed on its complement. -/
theorem patch_cost (hn : Fintype.card ι = 1000) (hd : S.DistGE 3)
    {W : Finset ι} (hw : #W ≤ 120) (hb : 20 ≤ Symp.localRank S.hat W) : 32 ≤ S.rank := by
  have h := Symp.local_hamming_bound_of_le (t := 1) (distGE_iff_symp.mp hd) hw hb (by omega)
  change 2 ^ 20 * QCode.volume 1 (Fintype.card ι - 120) ≤ 2 ^ S.rank at h
  rw [hn] at h
  by_contra! hr
  exact (show 2 ^ 31 < 2 ^ 20 * QCode.volume 1 (1000 - 120) by
    norm_num [QCode.volume, sum_range_succ]).not_ge
      (h.trans (Nat.pow_le_pow_right (by decide) (show S.rank ≤ 31 by omega)))

end DegenerateHammingTests
