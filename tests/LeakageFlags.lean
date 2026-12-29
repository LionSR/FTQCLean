/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageIndependent

/-!
# Memory sizing with and without leakage flags

Ten million rounds, lifetime ten, logical error target `2⁻⁴⁰` and
leakage rate `10⁻⁷`. Sides minimize the stated integer certificates.
The second comparison includes ordinary noise at rate `10⁻¹¹`.
-/

open Toric Toric.Extraction Toric.Extraction.Leakage

set_option maxRecDepth 4096 in
example : sideFor 6474 10000 1000000 40 (by decide) = 405 := by
  rw [sideFor, Nat.find_eq_iff]
  refine ⟨by decide +kernel, fun n hn => ?_⟩
  exact (by decide +kernel : ∀ i : Fin 405, ¬ Fits 6474 10000 1000000 40 i) ⟨n, hn⟩

example : Flags.sideFor 805 1000000 1000000 40 (by decide) = 11 := by
  rw [Flags.sideFor, Nat.find_eq_iff]
  refine ⟨by decide +kernel, fun n hn => ?_⟩
  exact (by decide +kernel : ∀ i : Fin 11, ¬ Flags.Fits 805 1000000 1000000 40 i) ⟨n, hn⟩

example : IndependentAt (L := 405) (by decide) 10000000 10 false
    (1 / 10 ^ 7) (1 / 2 ^ 40) :=
  independentAt_blind (m := 10) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide : 6474 < 10000) (by norm_num) (by decide +kernel)

example : IndependentAt (L := 11) (by decide) 10000000 10 true
    (1 / 10 ^ 7) (1 / 2 ^ 40) :=
  independentAt_flags (m := 10) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide : 805 < 1000000) (by norm_num) (by decide +kernel)

example : Fintype.card (Wire 405) = 656100 := by rw [card_wire]; decide
example : Fintype.card (Wire 11) = 484 := by rw [card_wire]; decide
example : Fintype.card (Block 11 10000000 10) = 121000000 := by rw [Flags.flag_bits]; decide

set_option maxRecDepth 4096 in
example : sideFor 6477 10000 1000000 40 (by decide) = 405 := by
  rw [sideFor, Nat.find_eq_iff]
  refine ⟨by decide +kernel, fun n hn => ?_⟩
  exact (by decide +kernel : ∀ i : Fin 405, ¬ Fits 6477 10000 1000000 40 i) ⟨n, hn⟩

example : Flags.sideFor 171 10000 1000000 40 (by decide) = 19 := by
  rw [Flags.sideFor, Nat.find_eq_iff]
  refine ⟨by decide +kernel, fun n hn => ?_⟩
  exact (by decide +kernel : ∀ i : Fin 19, ¬ Flags.Fits 171 10000 1000000 40 i) ⟨n, hn⟩

example : ReliableAt (L := 405) (by decide) 10000000 10
    (1 / 10 ^ 11) (1 / 10 ^ 7) (1 / 2 ^ 40) :=
  reliableAt_of_fits (by decide) (by norm_num) (by norm_num)
    (by decide : 6477 < 10000) (by norm_num [blockRate]) (by decide +kernel)

open Classical in
example {Ω : Type} [Fintype Ω] (A : Ω → FaultAssignment 19 10000000)
    (M : Ω → Finset (Mech 19 10000000)) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (he : ∀ ω, Mechanism.Explains (footprint 10) (A ω) (M ω))
    (hn : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate (1 / 10 ^ 11) (1 / 10 ^ 7))) :
    ∑ ω with RecordFailure (by decide) (A ω)
      (Flags.recover (by decide) (Flags.flags (by decide : 1 ≤ 10) (M ω))), w ω ≤
        1 / 2 ^ 40 := by
  refine Flags.failure_le_of_fits (by decide) A M w hw he (by norm_num) (by norm_num) hn
    (by decide : 171 < 10000) ?_ (by decide +kernel)
  refine (Flags.ratio_le (s := 0.00004025) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num

example : Fintype.card (Wire 19) = 1444 := by rw [card_wire]; decide
example : Fintype.card (Block 19 10000000 10) = 361000000 := by rw [Flags.flag_bits]; decide

-- At ten times the leakage rate, flags suffice with 1,156 wires.
example : IndependentAt (L := 17) (by decide) 10000000 10 true
    (1 / 10 ^ 6) (1 / 2 ^ 40) :=
  independentAt_flags (m := 10) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide : 805 < 100000) (by norm_num) (by decide +kernel)

example : Fintype.card (Wire 17) = 1156 := by rw [card_wire]; decide
