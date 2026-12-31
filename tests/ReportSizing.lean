/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.ReportSizing
import FTQCLean.FT.Counting.LeakageTraffic

/-!
# Nearly optimal word size for ten million rounds of leakage flags

Both tests are for all local-stochastic laws at rate `1/250000` on
121 million report positions. The allowed reconstruction error is
`2⁻⁴¹`. Recovery of the entire set is required, without the syndrome.
-/

open SparseReports

namespace ReportSizingTests

set_option maxRecDepth 4096

theorem cap_bits : bits 121000000 658 = 12451 := by
  apply le_antisymm
  · exact bits_le (by decide) (by decide +kernel)
  · exact bits_gt (b := 12450) (by decide +kernel)

theorem tail : Tail 1 250000 121000000 658 176 41 := by decide +kernel

theorem lower : TooShort 1 250000 121000000 12448 658 175 41 := by decide +kernel

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem upper (hn : Fintype.card X = 121000000) :
    ∃ C : Code X 12451, C.Reliable (1 / 250000) (1 / 2 ^ 41) := by
  obtain ⟨C,hc⟩ := (exists_cover_iff X 658 12451).mpr (by rw [hn, cap_bits])
  refine ⟨C,hc.of_test (u := 1) (v := 250000) (j := 176) (by decide) (by norm_num) ?_⟩
  rw [hn]
  exact tail

example (hn : Fintype.card X = 121000000) {b : ℕ} {C : Code X b}
    (hc : C.Reliable (1 / 250000) (1 / 2 ^ 41)) : 12449 ≤ b := by
  have he : C.Reliable ((1 : ℕ) / ((250000 : ℕ) : ℝ)) (1 / 2 ^ 41) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using hc
  exact he.gt_of_test (b := 12448) (t := 658) (j := 175) (by rw [hn]; exact lower)

open Toric Toric.Extraction Toric.Extraction.Leakage

open Classical in
/-- A single `12451`-bit classical word suffices for the entire run
with ten million rounds and 484 wires. Half of the total failure budget
pays for the possibility that the receiver gets a wrong flag set. -/
theorem memory :
    ∃ C : SparseReports.Code (Block 11 10000000 10) 12451,
    ∀ (Ω : Type) [Fintype Ω] (A : Ω → FaultAssignment 11 10000000)
      (M : Ω → Finset (Mech 11 10000000)) (w : Ω → ℝ),
      (∀ ω, 0 ≤ w ω) →
      (∀ ω, Mechanism.Explains (footprint 10) (A ω) (M ω)) →
      IsLocalStochastic (Mechanism.mechanismLaw M w) (rate 0 (1 / 10 ^ 7)) →
      ∑ ω with RecordFailure (by decide) (A ω)
        (Flags.fromWord (by decide) C (C.send (Flags.flags (by decide : 1 ≤ 10) (M ω)))),
          w ω ≤ 1 / 2 ^ 40 := by
  obtain ⟨C, hc⟩ := upper (X := Block 11 10000000 10) (by rw [Flags.flag_bits]; decide)
  refine ⟨C, ?_⟩
  intro Ω _ A M w hw he hn
  refine Flags.compressed_le (by decide : 1 ≤ 10) A M w hw he le_rfl (by norm_num) hn
    (by decide : 805 < 1000000) ((Flags.ratio_pure_le (by norm_num) _).trans ?_)
    (by decide +kernel) ?_
  · norm_num
  · norm_num at hc ⊢
    exact hc

/-! ## Tune the split and run the encoder in time order -/

theorem tuned_bits : bits 121000000 656 = 12416 := by
  apply le_antisymm
  · exact bits_le (by decide) (by decide +kernel)
  · exact bits_gt (b := 12415) (by decide +kernel)

/-- At least 12,413 bits for report reconstruction alone, even with
the entire failure allowance available to the classical code. -/
theorem tuned_lower (hn : Fintype.card X = 121000000) {b : ℕ} {C : Code X b}
    (hc : C.Reliable (1 / 250000) (1 / 2 ^ 40)) : 12413 ≤ b := by
  have he : C.Reliable ((1 : ℕ) / ((250000 : ℕ) : ℝ)) (1 / 2 ^ 40) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using hc
  exact he.gt_of_test (b := 12412) (t := 656) (j := 173) (by rw [hn]; decide +kernel)

/-- A concrete implementation with one `12416`-bit rolling word. -/
def sender : Code (Block 11 10000000 10) 12416 :=
  Enumerative.streamCodec (Flags.timeOrder 11 10000000 10) 656 12416

theorem tuned_reports : sender.Reliable (1 / 250000) (7 / 2 ^ 43) := by
  have hc : sender.Covers 656 := Enumerative.stream_covers _ tuned_bits.le
  refine hc.reliable (j := 174) (by decide) ?_
  rw [Flags.flag_bits]
  change IsLocalStochastic.Count.bound 121000000 657 174
    (((1 : ℕ) : ℝ) / (250000 : ℕ)) ≤ 7 / 2 ^ 43
  rw [bound_eq,div_le_div_iff₀ (by exact_mod_cast (show 0 < Nat.chooseFast 657 174 * 250000 ^ 174
    by decide +kernel)) (by positivity)]
  exact_mod_cast (show Nat.chooseFast 121000000 174 * 1 ^ 174 * 2 ^ 43 ≤
    7 * (Nat.chooseFast 657 174 * 250000 ^ 174) by decide +kernel)

open Classical in
/-- End-to-end risk, allowing the classical transmission seven eighths
of the budget. No independence between the two risks is assumed. -/
theorem tuned_memory {Ω : Type} [Fintype Ω] (A : Ω → FaultAssignment 11 10000000)
    (M : Ω → Finset (Mech 11 10000000)) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (he : ∀ ω, Mechanism.Explains (footprint 10) (A ω) (M ω))
    (hn : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate 0 (1 / 10 ^ 7))) :
    ∑ ω with RecordFailure (by decide) (A ω)
      (Flags.fromWord (by decide) sender
        (sender.send (Flags.flags (by decide : 1 ≤ 10) (M ω)))), w ω ≤ 1 / 2 ^ 40 := by
  refine (Flags.compressed_add (k := 43) (ε := 7 / 2 ^ 43) (by decide : 1 ≤ 10)
    A M w hw he le_rfl (by norm_num) hn
    (by decide : 805 < 1000000) ((Flags.ratio_pure_le (by norm_num) _).trans ?_)
    (by decide +kernel) (C := sender) ?_).trans_eq (by norm_num)
  · norm_num
  · convert tuned_reports using 1
    norm_num

end ReportSizingTests
