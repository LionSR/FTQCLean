/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.VoteSizing

/-!
# Near-random readout regression tests

One billion noisy rounds, a perfect terminal reading, readout rate 0.499,
and a total Pauli failure target of 2⁻⁴⁰. The first comparison is against
the elementary fourth-power region from the repository's R6 note.
-/

open Toric Toric.Spacetime Toric.Spacetime.Vote IsLocalStochastic Finset

example : (1 / 10 ^ 10 : ℝ) = 6400 * (1 / 2 - 499 / 1000) ^ 4 / 64 := by norm_num

example : Supports 4000000 1 (1 / 10 ^ 10) (499 / 1000) := by norm_num [Supports]

example : Supports 5050000 4 (1 / 10 ^ 11) (499 / 1000) := by norm_num [Supports]

example : Supports 6100000 7 (1 / 10 ^ 12) (499 / 1000) := by norm_num [Supports]

example : sideFor (bins 1000000000 4000000) 40 1 le_rfl = 113 := by
  rw [sideFor, Nat.find_eq_iff]
  refine ⟨by decide +kernel, fun n hn => ?_⟩
  exact (by decide +kernel : ∀ i : Fin 113, ¬ Fits 250 40 1 i) ⟨n,hn⟩

example : sideFor (bins 1000000000 5050000) 40 4 (by decide) = 27 := by
  rw [sideFor, Nat.find_eq_iff]
  refine ⟨by decide +kernel, fun n hn => ?_⟩
  exact (by decide +kernel : ∀ i : Fin 27, ¬ Fits 199 40 4 i) ⟨n,hn⟩

example : sideFor (bins 1000000000 6100000) 40 7 (by decide) = 15 := by
  rw [sideFor, Nat.find_eq_iff]
  refine ⟨by decide +kernel, fun n hn => ?_⟩
  exact (by decide +kernel : ∀ i : Fin 15, ¬ Fits 164 40 7 i) ⟨n,hn⟩

example : Fintype.card (Edge 113) = 25538 ∧
    Fintype.card (Link 113 (bins 1000000000 4000000)) = 28730250 ∧
    Fintype.card (Location 113 1000000000) = 38307000000000 := by
  norm_num [Edge, Link, Location, Site, bins]

example : Fintype.card (Edge 15) = 450 ∧
    Fintype.card (Link 15 (bins 1000000000 6100000)) = 332100 := by
  norm_num [Edge, Link, Site, bins]

open Classical in
example {Ω : Type} [Fintype Ω] (run : Ω → PauliRun 15 1000000000)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (zNoise : IsLocalStochastic (fiberWeight (fun ω => (run ω).sectorSupports.1) w)
      (Sum.elim (fun _ => 1 / 10 ^ 12) fun _ => 499 / 1000))
    (xNoise : IsLocalStochastic (fiberWeight (fun ω => (run ω).sectorSupports.2) w)
      (Sum.elim (fun _ => 1 / 10 ^ 12) fun _ => 499 / 1000)) :
    ∑ ω with fails (by decide) (correction (correct 6100000) (correct 6100000)) (run ω),
      w ω ≤ 1 / 2 ^ 40 :=
  prob_fails_of_fits run hw zNoise xNoise (by norm_num) (by norm_num) (by norm_num)
    (b := 7) (by norm_num [Supports]) (by decide +kernel)

-- At the same readout rate, no decoder gives a guarantee below 50% at this
-- larger data rate under the local stochastic assumptions, whatever the side.
example {L : ℕ} (hL : 2 ≤ L) : Hard hL 1000000000 (1 / 8000) (499 / 1000) (1 / 2) :=
  hard_half hL (by decide) (by norm_num) (by norm_num) (by norm_num [scale])

-- At exactly random readout, the switch to terminal matching handles short runs.
example {w : Finset (Location 17 10) → ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => 1 / 10 ^ 6) fun _ => 1 / 2)) :
    failure (by decide) terminal w ≤ 1 / 2 ^ 40 / 2 :=
  failure_terminal_of_fits noise (by norm_num) (b := 6) (by decide) (by norm_num)
    (by decide +kernel)

-- Both odd and shortened final windows are permitted.
example : bins 1 8 = 1 ∧ bins 11 5 = 3 ∧ bins 0 7 = 0 := by decide
