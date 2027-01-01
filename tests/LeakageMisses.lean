/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.Savings

/-!
# Finite leakage budgets with incomplete detection

Ten million rounds, lifetime ten, target `2⁻⁴⁰`.
These certificates use the block OR alone for the construction.
The converse permits the full list of individual reports.
-/

open Toric Toric.Extraction Toric.Extraction.Leakage

namespace LeakageMissTests

private theorem works {p μ s : ℝ} {L a b : ℕ}
    (hp : 0 ≤ p) (hp' : p < 1) (hu : 0 ≤ μ) (hu' : μ ≤ 1)
    (hs : 0 ≤ s) (hz : 40 * Partial.unseen p μ ≤ s ^ 2)
    (hab : a < b) (hr : 8050 * Partial.seen p μ + 403 * s ≤ (a : ℝ) / b)
    (fit : Flags.Fits a b 1000000 40 L) :
    Partial.Achievable 10000000 10 p μ 40 L := by
  have hv := Partial.seen_nonneg hp hu'
  refine ⟨_, Partial.reliable_of_fits (T := 10000000) (ℓ := 10) (m := 10) (by decide) (by decide)
    hv ((Partial.seen_le hp hu).trans hp'.le) (Partial.unseen_nonneg hp hp'.le hu)
    (Partial.unseen_le hp hp' hu) hab ?_ fit⟩
  refine (Partial.ratio_le hv hs ?_).trans ?_
  · norm_num
    exact hz
  · norm_num
    exact hr

-- At rate 10⁻⁷, miss probabilities from one percent down to one in ten million.
example : Partial.Achievable 10000000 10 (1 / 10 ^ 7) (1 / 100) 40 33 := by
  apply works (s := 0.00020000001) (a := 814) (b := 10000)
  all_goals norm_num [Partial.unseen, Partial.seen]
  decide +kernel

example : Partial.Achievable 10000000 10 (1 / 10 ^ 7) (1 / 1000) 40 21 := by
  apply works (s := 0.00006324556) (a := 263) (b := 10000)
  all_goals norm_num [Partial.unseen, Partial.seen]
  decide +kernel

example : Partial.Achievable 10000000 10 (1 / 10 ^ 7) (1 / 10000) 40 17 := by
  apply works (s := 0.00002000001) (a := 887) (b := 100000)
  all_goals norm_num [Partial.unseen, Partial.seen]
  decide +kernel

example : Partial.Achievable 10000000 10 (1 / 10 ^ 7) (1 / 10 ^ 6) 40 13 := by
  apply works (s := 0.00000200001) (a := 162) (b := 100000)
  all_goals norm_num [Partial.unseen, Partial.seen]
  decide +kernel

example : Partial.Achievable 10000000 10 (1 / 10 ^ 7) (1 / 10 ^ 7) 40 11 := by
  apply works (s := 0.00000063246) (a := 106) (b := 100000)
  all_goals norm_num [Partial.unseen, Partial.seen]
  decide +kernel

-- At 10⁻¹⁰, a one-in-a-million miss probability still saves wires
-- compared to any record-only decoder (side at least nine).
example : Partial.Achievable 10000000 10 (1 / 10 ^ 10) (1 / 10 ^ 6) 40 7 := by
  apply works (s := 0.00000006325) (a := 263) (b := 10000000)
  all_goals norm_num [Partial.unseen, Partial.seen]
  decide +kernel

-- A one-in-a-billion miss probability permits the exact optimum of 100 wires.
theorem exact_five : Partial.optimum 10000000 10 (1 / 10 ^ 10) (1 / 10 ^ 9) 40 = 5 := by
  let p : ℝ := 1 / 10 ^ 10
  let μ : ℝ := 1 / 10 ^ 9
  have he : Partial.Achievable 10000000 10 p μ 40 5 := by
    apply works (s := 0.00000000201) (a := 162) (b := 100000000)
    all_goals norm_num [p, μ, Partial.unseen, Partial.seen]
    decide +kernel
  obtain ⟨⟨hL,hr⟩,hup⟩ := he.optimal
  have hw := hr.reported (by norm_num [Partial.seen, p, μ]) (by norm_num [Partial.seen, p, μ])
    (by norm_num [Partial.unseen, Partial.seen, p, μ])
    (by norm_num [Partial.unseen, Partial.seen, p, μ])
  rw [show Partial.seen p μ = ((999999999 : ℕ) : ℝ) / ((10 ^ 19 : ℕ) : ℝ) by
    norm_num [Partial.seen, p, μ]] at hw
  apply le_antisymm hup
  exact Feasible.lower (a := 999999999) (b := 10 ^ 19) ⟨hL,hw⟩
    (by decide) (by decide) (by decide) (by decide : 2 ≤ 10) (by decide) (by decide)
    (by decide +kernel)

example : Fintype.card (Wire (Partial.optimum 10000000 10 (1 / 10 ^ 10) (1 / 10 ^ 9) 40)) =
    100 := by rw [exact_five, card_wire]; decide

end LeakageMissTests
