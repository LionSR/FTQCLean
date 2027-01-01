/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.LongSelection
import FTQCLean.Stabilizer.CheckCost.Priority.Grid
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerRank

/-!
# Filling a priority region without rounding to a power of two

A new application of divisible selection to the quaternary
commutation constraints. At odd degree `m` we may retain all but
`m²+1` of the circle triples. The result protects any prescribed
set of at most the guaranteed size.
-/

open Finset Symp.Checks

namespace StabCode

variable {n m s a M : ℕ}

/-- Truncate the candidate list to `M` and use any even zero
sum of at least `a` positions. This removes the lower cutoff of
the exact-size selection method. -/
theorem priority_long (hm : Odd m) (hs : 6 ≤ s) (he : 2 ∣ n) (hn : n ≤ 2 ^ s)
    (hM : 3 * M ≤ 2 ^ m + 1) (hr : M + 6 ≤ n)
    (ha : 6 ≤ a) (ha' : 2 ∣ a) (hw : a + m ^ 2 ≤ M) :
    ∃ (S : StabCode (Fin n)) (X : Finset (Fin n)),
      S.rank ≤ 2 + max (2 * m) s ∧ a ≤ #X ∧ #X ≤ M ∧ S.Prioritizes X 2 := by
  obtain ⟨g, hp, hg, hu⟩ := Symp.Checks.Circle.exists_paired hm
  have hx : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [sq]
  obtain ⟨l, u, h₁, h₂, h₃, h₄⟩ :=
    F2.PowerSelection.long_embedding (cross g) 1
      (show M ≤ Fintype.card (Fin ((2 ^ m + 1) / 3)) by rw [Fintype.card_fin]; omega)
  rw [hx, pow_one] at h₁
  rw [pow_one] at h₃
  have hl : a ≤ l := by omega
  obtain ⟨S, X, hv, hb, ht⟩ := priority_grid (t := 2) (by decide)
    (fun v h w => (hu.pick u).pure (hg.pick u) v h (by omega)) (hp.commute h₄)
    hs (show 6 ≤ n - l by omega) (by omega) (.inl (by omega))
  let e : Fin (l + (n - l)) ≃ Fin n := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨_, _, ?_, by rw [card_map, hb]; omega, by rw [card_map, hb]; omega, ht.reindex e⟩
  rw [rank_reindex]
  simpa only [Fintype.card_sum, Fintype.card_fin, two_mul] using hv

/-- Largest even size guaranteed after paying for at most
`m²+1` discarded candidates. -/
def circleFill (m : ℕ) := 2 * (((2 ^ m + 1) / 3 - m ^ 2) / 2)

theorem circleFill_bounds (hm : 9 ≤ m) :
    84 ≤ circleFill m ∧ circleFill m + m ^ 2 ≤ (2 ^ m + 1) / 3 ∧
      2 ^ m ≤ 6 * (circleFill m + 1) := by
  have he : 6 * m ^ 2 + 2 ≤ 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ 2 m]; nlinarith
  have hx : 512 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  unfold circleFill
  omega

/-- An arbitrary designated set at no more than the stated
budget. No relabeling information is required at decode time. -/
theorem priority_fill (hm : Odd m) (hl : 9 ≤ m) (hs : 6 ≤ s) (he : 2 ∣ n) (hn : n ≤ 2 ^ s)
    (hr : (2 ^ m + 1) / 3 + 6 ≤ n) (X : Finset (Fin n)) (hx : #X ≤ circleFill m) :
    ∃ S : StabCode (Fin n), S.rank ≤ 2 + max (2 * m) s ∧ S.Prioritizes X 2 := by
  obtain ⟨ha, hb, _⟩ := circleFill_bounds hl
  obtain ⟨S, Y, hv, hy, _, ht⟩ := priority_long hm hs he hn (by omega) hr
    (show 6 ≤ circleFill m by omega) (dvd_mul_right _ _) hb
  obtain ⟨T, hh, hu⟩ := ht.select (hx.trans hy)
  exact ⟨T, hh.trans_le hv, hu⟩

theorem layerRank_fill (hm : Odd m) (hl : 9 ≤ m) (hs : 6 ≤ s) (he : 2 ∣ n) (hn : n ≤ 2 ^ s)
    (hr : (2 ^ m + 1) / 3 + 6 ≤ n) (hb : a ≤ (circleFill m).choose 2) :
    layerRank n 1 a ≤ 2 + max (2 * m) s := by
  obtain ⟨ha, hc, _⟩ := circleFill_bounds hl
  obtain ⟨S, X, hv, hx, _, ht⟩ := priority_long hm hs he hn (by omega) hr
    (show 6 ≤ circleFill m by omega) (dvd_mul_right _ _) hc
  exact (layerRank_le (ht.pairs.mono (hb.trans (Nat.choose_le_choose 2 hx)))).trans hv

end StabCode
