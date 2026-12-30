/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.PanelStep
import FTQCLean.FT.Readout.TripartiteLatin.Unequal
import FTQCLean.Stabilizer.TripartiteLatin.Square

/-!
# Unequal panels at one trillion logical qubits

Small layout certificates charge for the complete circuit.
The threshold tests use the general sufficient premiums, even
when a separate hand-sized board is cheaper.
-/

open Symp.Checks.TripartiteLatin StabCode.Work PauliReadout

namespace UnequalLatinTests

private theorem root : Nat.sqrt 1000000000000 = 1000000 := Nat.sqrt_eq 1000000

/-- The previous balanced formula is retained below the cutoff. -/
example : unequalPrice 4294967296 65536 0 = 503222 := by decide +kernel

/-- A second rounding on the reduced board. -/
example : reducedPrice 1000000000000 12 = 7674728 ∧ panelPrice 1000000000000 12 = 7674624 := by
  unfold reducedPrice panelPrice
  rw [root]
  decide +kernel

example : reducedPrice (10 ^ 24) 1000 = 7666735024173 ∧
    panelPrice (10 ^ 24) 1000 = 7666735022989 := by
  unfold reducedPrice panelPrice
  rw [show Nat.sqrt (10 ^ 24) = 10 ^ 12 from Nat.sqrt_eq (10 ^ 12)]
  decide +kernel

/-- The saving is 2,944 gates for a million fewer layers. -/
example : reducedPrice (10 ^ 24) 1000000 = 7668824489514 ∧
    panelPrice (10 ^ 24) 1000000 = 7668824486570 := by
  unfold reducedPrice panelPrice
  rw [show Nat.sqrt (10 ^ 24) = 10 ^ 12 from Nat.sqrt_eq (10 ^ 12)]
  decide +kernel

theorem compact : BatchDesign 1000000000000 1000000 0 7669171 := by
  have m := Component.unequal (l := 493) (r := 565) (a := 367) (q := 166839)
    (by decide) (by decide) (by decide)
  have s := Component.square (q := 2) (by decide)
  apply (m.add (s.add (s.add s))).batches (w := 333686) <;> decide

theorem trillion : Direct 1000003000001 1000000000000 3000001 3000010669172 3000001 :=
  .of_latin_batches compact (by decide) (by decide)

/-- Only a single unequal panel, with 681 and 687 vertex pairs. -/
theorem one_panel : BatchDesign 1000000000000 999999 1 7669965 := by
  have m := Component.unequal (l := 681) (r := 687) (a := 511) (q := 166895)
    (by decide) (by decide) (by decide)
  apply m.batches (w := 333789) <;> decide

example : Direct 1000003000000 1000000000000 3000000 3000010669965 3000000 :=
  .of_latin_batches one_panel (by decide) (by decide)

/-- Twelve fewer gates than the earlier circuit at the same time. -/
theorem same_time : BatchDesign 1000000000000 999994 3 7674531 := by
  have m := Component.unequal (l := 1643) (r := 1773) (a := 1099) (q := 1667235)
    (by decide) (by decide) (by decide)
  have s := Component.square (q := 2) (by decide)
  apply (m.add s).batches (w := 334470) <;> decide

theorem twelve : Direct 1000002999989 1000000000000 2999989 3000010674520 2999989 :=
  .of_latin_batches same_time (by decide) (by decide)

theorem twelve_exact :
    spare 1000000000000 7674531 = 2999989 ∧
    depthAtPremium 1000000000000 7674531 = 2999989 ∧
    wiresAtPremium 1000000000000 7674531 = 5999978 := by
  apply exact_at_price (ρ := 13) (s := 2999989) twelve
    (by rw [root]; decide) (by rw [root])
  rw [show (peakDemand 1000000000000 13 - 1).sqrt = 24535 by decide +kernel, root]
  decide

/-- Thirty-one batches per side, with one small rectangle. -/
theorem fast : BatchDesign 1000000000000 999890 31 7701477 := by
  have m := Component.unequal (l := 7358) (r := 7442) (a := 5399) (q := 39667810)
    (by decide) (by decide) (by decide)
  have b := Component.one (x := 2) (y := 2) (by decide) (by decide)
  apply (m.add b).batches (w := 338230) <;> decide

theorem fast_circuit : Direct 1000002999733 1000000000000 2999733 3000010701210 2999733 :=
  .of_latin_batches fast (by decide) (by decide)

/-- The sufficient power law already certifies five saved layers
at the first width covered by the uniform price comparison. -/
example :
    spare (172000 ^ 2) 1321007 = 515996 ∧
    depthAtPremium (172000 ^ 2) 1321007 = 515996 ∧
    wiresAtPremium (172000 ^ 2) 1321007 = 1031992 := by
  have ht : Nat.sqrt (172000 ^ 2) = 172000 := Nat.sqrt_eq 172000
  have hp := panel_exact (k := 172000 ^ 2) (ρ := 5) (by decide) (by rw [ht])
    (by rw [ht]; decide) (by rw [ht]; decide)
  rwa [ht, show panelPrice (172000 ^ 2) 5 = 1321007 by decide +kernel] at hp

example :
    spare 1000000000000 7679876 = 2999965 ∧
    depthAtPremium 1000000000000 7679876 = 2999965 ∧
    wiresAtPremium 1000000000000 7679876 = 5999930 := by
  have hp := panel_exact (k := 1000000000000) (ρ := 36) (by decide) (by rw [root]; decide)
    (by rw [root]; decide) (by rw [root]; decide)
  rwa [root, show panelPrice 1000000000000 36 = 7679876 by decide +kernel] at hp

private theorem fifty :
    (peakDemand 1000000000000 50).sqrt + PanelStep.loss 1000000 50 ≤
      (peakDemand 1000000000000 51).sqrt := by
  unfold peakDemand
  rw [root]
  decide +kernel

/-- The integer test certifies fifty simultaneous savings.
The next layer costs at least two more gates in premium. -/
theorem fifty_step :
    freeExcess 1000000000000 2999951 ≤ 7682120 ∧
    7682122 ≤ freeExcess 1000000000000 2999950 := by
  have hp := freeExcess_panel_step (k := 1000000000000) (ρ := 50) (by decide)
    (by rw [root]; decide) (by rw [root]; decide) (by rw [root]; exact fifty)
  rwa [root, show panelPrice 1000000000000 50 = 7682120 by decide +kernel] at hp

example {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (r : ResourceCost R w) :
    resourceAtPremium 1000000000000 7682121 R = w * 2999951 := by
  have he : panelPrice 1000000000000 50 = 7682120 := by decide +kernel
  have hp := r.panel_exact (k := 1000000000000) (ρ := 50) (e := 7682121)
    (by decide) (by rw [root]; decide) (by rw [root]; decide) (by rw [root]; exact fifty)
    (by rw [he]; decide) (by rw [he])
  rwa [root] at hp

/-- A larger instance with all three minima at the same price. -/
theorem large :
    spare (10 ^ 24) 7666930281175 = 2999999985107 ∧
    depthAtPremium (10 ^ 24) 7666930281175 = 2999999985107 ∧
    wiresAtPremium (10 ^ 24) 7666930281175 = 5999999970214 := by
  have ht : Nat.sqrt (10 ^ 24) = 10 ^ 12 := Nat.sqrt_eq (10 ^ 12)
  have hp := panel_exact_at (k := 10 ^ 24) (ρ := 14894) (by decide)
    (by rw [ht]; decide) (by rw [ht]; decide)
    (by unfold peakDemand; rw [ht]; decide +kernel)
  have he : panelPrice (10 ^ 24) 14894 = 7666930281175 := by
    unfold panelPrice
    rw [ht]
    decide +kernel
  rwa [ht, he] at hp

end UnequalLatinTests
