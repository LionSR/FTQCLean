/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.SevenSpreads
import FTQCLean.Stabilizer.CheckCost.Packets.SpreadPasting
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleHoles
import Mathlib.Data.Nat.Log

/-!
# Exact redundancy of one-error-correcting binary stabilizer codes

Yu, Bierbrauer, Dong, Chen and Oh, *All the stabilizer codes of
distance 3*, arXiv:0901.1968, Theorem 1. Here the distance
convention is `DistGE 3`, so a one-dimensional codespace qualifies.
The formulas also cover zero logical qubits and the short lengths
below five. The construction uses a variable even prefix and leaves
a suffix of ten or eleven sites in the middle of each interval.
-/

open Symp.Checks

namespace StabCode

variable {n r k : ℕ}

private theorem short6 (hn : 5 ≤ n) (h : SingleFits n 6) : Presented n 6 := by
  change 64 = 3 * n + 1 ∨ 64 = 3 * n + 8 ∨ 3 * n + 12 ≤ 64 at h
  rcases (show n = 5 ∨ n = 21 ∨ 6 ≤ n ∧ n ≤ 17 by omega) with rfl | rfl | ⟨hl, hu⟩
  · exact Presented.five.mono (by decide)
  · exact Presented.twenty_one
  exact Presented.six hl hu

private theorem short7 (hn : 5 ≤ n) (h : SingleFits n 7) : Presented n 7 := by
  change 128 = 3 * n + 1 ∨ 128 = 3 * n + 8 ∨ 3 * n + 12 ≤ 128 at h
  rcases (show n ≤ 17 ∨ n = 40 ∨ 18 ≤ n ∧ n ≤ 38 by omega) with hu | rfl | ⟨hl, hu⟩
  · exact (short6 hn (.inr (.inr (by change 3 * n + 12 ≤ 64; omega)))).mono (by decide)
  · exact Presented.forty
  exact Presented.seven hl hu

/-- The whole outer shell has size `2^r`. Filling it peels
off two rows while leaving the number of holes unchanged. -/
theorem SingleFits.peel (h : SingleFits n (r + 2)) (hn : 2 ^ r ≤ n) :
    SingleFits (n - 2 ^ r) r := by
  unfold SingleFits at *
  rw [pow_add, show 2 ^ 2 = 4 by rfl] at h
  omega

private theorem presentation_step (hr : 6 ≤ r) (hn : 5 ≤ n) (h : SingleFits n (r + 2))
    (ih : ∀ m, 5 ≤ m → SingleFits m r → Presented m r) : Presented n (r + 2) := by
  by_cases hs : n ≤ 17
  · exact (short6 hn (.inr (.inr (by change 3 * n + 12 ≤ 64; omega)))).mono (by omega)
  by_cases hh : 2 ^ r + 5 ≤ n
  · have he : 2 ∣ 2 ^ r := dvd_pow_self _ (by omega)
    have hl : 64 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    have hm := ih _ (by omega : 5 ≤ n - 2 ^ r) (h.peel (by omega))
    simpa only [Nat.add_sub_of_le (show 2 ^ r ≤ n by omega)] using
      hm.paste_even hr (by omega) he (.inr rfl)
  let m := 10 + n % 2
  have hm : Presented m r :=
    (Presented.six (n := m) (by unfold m; omega) (by unfold m; omega)).mono hr
  have he : 2 ∣ n - m := by unfold m; omega
  have ht := hm.paste_even hr (by unfold m; omega) he (.inl (by unfold m; omega))
  rwa [Nat.sub_add_cancel (by unfold m; omega : m ≤ n)] at ht

/-- All the pure presentations from Yu et al., Theorem 1, for a
budget of at least six. These include a six-row pure state on six sites. -/
theorem SingleFits.presentation (h : SingleFits n r) (hn : 5 ≤ n) (hr : 6 ≤ r) :
    Presented n r := by
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    rcases (show r = 6 ∨ r = 7 ∨ 8 ≤ r by omega) with rfl | rfl | hr'
    · exact short6 hn h
    · exact short7 hn h
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    exact presentation_step (by omega) hn h fun m hm ht => ih s (by omega) ht hm (by omega)

/-- The optimal presentation is pure except for the five-check
budget at length six, where the extra site is fixed. -/
theorem SingleFits.pure (h : SingleFits n r) (hn : 5 ≤ n) (he : n ≠ 6 ∨ 6 ≤ r) :
    Presented n r := by
  have hr := h.necessary_rank hn
  rcases (show r = 4 ∨ r = 5 ∨ 6 ≤ r by omega) with rfl | rfl | hr
  · have hv : 3 * n + 1 ≤ 16 := h.volume
    rw [show n = 5 by omega]
    exact Presented.five
  · change 32 = 3 * n + 1 ∨ 32 = 3 * n + 8 ∨ 3 * n + 12 ≤ 32 at h
    rcases (show n = 5 ∨ n = 8 by omega) with rfl | rfl
    · exact Presented.five.mono (by decide)
    exact Presented.eight
  exact h.presentation hn hr

/-- **Yu et al., Theorem 1**, check-budget form. The obstruction
includes all degenerate codes and the construction commutes. -/
theorem leastRank_three_iff (hn : 5 ≤ n) : leastRank n 3 ≤ r ↔ SingleFits n r := by
  refine ⟨singleFits_of_leastRank hn, fun h => ?_⟩
  by_cases he : n ≠ 6 ∨ 6 ≤ r
  · obtain ⟨S, hr, hd, _⟩ := (h.pure hn he).realize
    exact (leastRank_le hd).trans hr
  push Not at he
  have hv := h.volume
  have hr : 5 ≤ r := by
    by_contra! hr
    have : 2 ^ r ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 4 by omega)
    omega
  obtain ⟨S, hs, hd, _⟩ := Presented.five.realize
  exact (leastRank_pad hn).trans (by have := leastRank_le hd; omega)

/-- **Yu et al., Theorem 1** for every prescribed logical dimension
`2^k` with `n = k + r` and distance at least three. -/
theorem exists_single_iff (hn : 5 ≤ n) (hk : k + r = n) :
    (∃ S : StabCode (Fin n), S.numLogical = k ∧ S.DistGE 3) ↔ SingleFits n r := by
  rw [← leastRank_iff, ← leastRank_three_iff hn]
  omega

/-- Executable exact check count. Below length five only a fixed
state can satisfy the distance specification. -/
def singleRank (n : ℕ) : ℕ :=
  if n < 5 then n else
    let r := Nat.clog 2 (3 * n + 1)
    if SingleFits n r then r else r + 1

theorem leastRank_three (n : ℕ) : leastRank n 3 = singleRank n := by
  unfold singleRank
  split
  · rename_i hn
    obtain ⟨S, hs, hd⟩ := leastRank_attained n 3
    have hh := S.rank_add_numLogical
    rw [Fintype.card_fin] at hh
    by_cases hk : 1 ≤ S.numLogical
    · have := rains_odd_all (t := 1) hk hd
      rw [Fintype.card_fin] at this
      omega
    omega
  rename_i hn
  have hn' : 5 ≤ n := by omega
  let r := Nat.clog 2 (3 * n + 1)
  have hv : 3 * n + 1 ≤ 2 ^ r := Nat.le_pow_clog (by decide) _
  have hl : r ≤ leastRank n 3 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (singleFits_of_leastRank hn' le_rfl).volume
  change leastRank n 3 = if SingleFits n r then r else r + 1
  split
  · rename_i h
    exact le_antisymm ((leastRank_three_iff hn').mpr h) hl
  rename_i h
  exact le_antisymm ((leastRank_three_iff hn').mpr (.next hn' hv))
    (Nat.lt_of_not_ge (fun h' => h ((leastRank_three_iff hn').mp h')))

end StabCode
