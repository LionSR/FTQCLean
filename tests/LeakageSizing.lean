/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageResources

/-!
# Leakage sizing regressions

Ten million rounds, lifetime ten, equal rates of one in a billion, and
target failure probability `2⁻⁴⁰`. These are tests of sufficient certificates.
-/

open Toric Toric.Extraction Toric.Extraction.Leakage

example : sideFor 44440000 1000000000 1000000 40 (by decide) = 53 := by
  rw [sideFor, Nat.find_eq_iff]
  refine ⟨by decide +kernel, fun n hn => ?_⟩
  exact (by decide +kernel : ∀ i : Fin 53, ¬ Fits 44440000 1000000000 1000000 40 i) ⟨n,hn⟩

example : sideFor 32693700 1000000000 1000000 40 (by decide) = 45 := by
  rw [sideFor, Nat.find_eq_iff]
  refine ⟨by decide +kernel, fun n hn => ?_⟩
  exact (by decide +kernel : ∀ i : Fin 45, ¬ Fits 32693700 1000000000 1000000 40 i) ⟨n,hn⟩

example : sideFor 4444000 1000000000 1000000 40 (by decide) = 29 := by
  rw [sideFor, Nat.find_eq_iff]
  refine ⟨by decide +kernel, fun n hn => ?_⟩
  exact (by decide +kernel : ∀ i : Fin 29, ¬ Fits 4444000 1000000000 1000000 40 i) ⟨n,hn⟩

example {Ω : Type} [Fintype Ω] (A : Ω → FaultAssignment 53 10000000)
    (M : Ω → Finset (Mech 53 10000000)) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hexp : ∀ ω, Mechanism.Explains (footprint 10) (A ω) (M ω))
    (noise : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate (1 / 10 ^ 9) (1 / 10 ^ 9))) :
    Mechanism.failureMass (by decide) (footprint 10) A w ≤ 1 / 2 ^ 40 :=
  failureMass_le_of_fits (by decide) A M w hw hexp (by norm_num) (by norm_num) noise
    (u := 44440000) (v := 1000000000) (by decide) (by norm_num [blockRate]) (by decide +kernel)

example {Ω : Type} [Fintype Ω] (A : Ω → FaultAssignment 45 10000000)
    (M : Ω → Finset (Mech 45 10000000)) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hexp : ∀ ω, Mechanism.Explains (footprint 10) (A ω) (M ω))
    (noise : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate (1 / 10 ^ 9) (1 / 10 ^ 9))) :
    Mechanism.failureMass (by decide) (blockFootprint 10) A w ≤ 1 / 2 ^ 40 :=
  block_failureMass_le_of_fits (by decide) A M w hw hexp (by norm_num) (by norm_num) noise
    (u := 32693700) (v := 1000000000) (by decide) (by norm_num [blockRate]) (by decide +kernel)

-- A partial last time block, a lifetime exceeding the run, and no rounds at all.
example : Fintype.card (Block 7 11 10) = 98 := by simp [Block, Site]
example : Fintype.card (Block 7 1 10) = 49 := by simp [Block, Site]
example : Fintype.card (Block 7 0 10) = 0 := by simp [Block, Site]

-- Counts include both families of ancillas.
example : Fintype.card (Wire 53) = 11236 := by rw [card_wire]; decide
example : Fintype.card (Wire 45) = 8100 := by rw [card_wire]; decide
example : Fintype.card (Wire 29) = 3364 := by rw [card_wire]; decide

-- A necessary and a sufficient hardware cost for the same reliability task.
example {L : ℕ} {hL : 2 ≤ L}
    (h : ReliableAt hL 10000000 10 (1 / 10 ^ 9) (1 / 10 ^ 9) (1 / 2 ^ 40)) :
    324 ≤ Fintype.card (Wire L) := by
  have lower := h.wireCost_ge (m := 9) (b := 26) (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by decide)
  exact (show 324 ≤ 4 * sideLower ((10000000 - 1) / 9) 40 26 ^ 2 by decide +kernel).trans lower

example : ReliableAt (L := 45) (by decide) 10000000 10 (1 / 10 ^ 9) (1 / 10 ^ 9)
    (1 / 2 ^ 40) :=
  reliableAt_of_fits (u := 32693700) (v := 1000000000) (by decide) (by norm_num)
    (by norm_num) (by decide) (by norm_num [blockRate]) (by decide +kernel)
