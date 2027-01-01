/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Thirds
import FTQCLean.FT.Readout.Bounds.EdgeTest
import FTQCLean.FT.Readout.TotalGates.Weights
import FTQCLean.FT.Readout.TripartiteLatin.PanelStep
import FTQCLean.FT.Readout.TripartiteLatin.Unequal
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Square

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

/-- Against all register lengths the gaps are at most 1,317 gates in
premium and 1,316 in total cost. -/
theorem trillion_intervals :
    premium 1000000000000 ∈ Set.Icc 7667854 7669171 ∧
    totalWork 1000000000000 ∈ Set.Icc 3000010667856 3000010669172 := by
  have hk : 65536 ≤ Nat.sqrt 1000000000000 := by rw [root]; decide
  have hp := premium_thirds_lower hk
  have hg := totalWork_thirds hk
  rw [root, show positionRoot 1000000000000 = 3742 by decide +kernel] at hp hg
  have := trillion.payload_bound
  exact ⟨⟨by omega, by omega⟩, by omega, trillion.work_bound.totalWork_le⟩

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

section Total

variable {G w : ℕ} {R : ℕ → ℕ → ℕ → ℕ}

theorem fifty_total (r : ResourceCost R w) :
    resourceAtGates 1000000000000 3000010682071 R = w * 2999951 := by
  have hs := GateStep.of_panel (k := 1000000000000) (ρ := 50) (by decide)
    (by rw [root]; decide) (by rw [root]; decide) (by rw [root]; exact fifty)
  have hp := r.panel_total (by decide) hs
  unfold panelGates at hp
  rwa [root, show panelPrice 1000000000000 50 = 7682120 by decide +kernel] at hp

/-- A single unequal panel saves 125 layers from the tight cap. -/
theorem single : BatchDesign 1000000000000 999947 17 7690645 := by
  have m := Component.unequal (l := 5070) (r := 5164) (a := 3614) (q := 18168120)
    (by decide) (by decide) (by decide)
  apply m.batches (w := 336727) <;> decide

theorem single_circuit : Direct 1000002999876 1000000000000 2999876 3000010690521 2999876 :=
  .of_latin_batches single (by decide) (by decide)

private theorem region {d : ℕ} (hl : 10669000 ≤ d) (hu : d ≤ 10701279) :
    PeakRegion 1000000000000 d 150000 2996100 930000 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [totalSlack, root]
  all_goals norm_num
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 hu) 32000000) _)).trans (by decide)
  · omega
  · linarith only [hl, hu, Nat.pow_le_pow_left (Nat.add_le_add_right hu 3) 2]
  · omega
  · omega
  · omega

private theorem lower {e ρ Y n A T : ℕ} (h : Relaxed n 1000000000000 A G T)
    (hl : 10669000 ≤ 3000001 - ρ + e) (hu : 3000001 - ρ + e ≤ 10701279)
    (hs : PeakShift 1000000000000 e ρ (ρ + 3) Y 1 140001 (3000001 - ρ - 2996100))
    (hf : ¬HasEdges 1000000000000 e ρ Y)
    (ht : min T (min A (n - 1000000000000)) ≤ 3000001 - ρ) :
    3000000000000 + (3000001 - ρ + e) < G := by
  have p : TotalPeakTest 1000000000000 e ρ 150000 2996100 930000 (ρ + 3) Y := by
    refine ⟨?_, ?_⟩ <;> rw [root]
    · exact region hl hu
    · exact hs
  have hh := h.total_gates_of_failed_test p hf (by rw [root]; exact ht)
  rw [root] at hh
  exact hh

private theorem single_floor {n A T : ℕ} (h : Relaxed n 1000000000000 A G T)
    (hu : G ≤ 3000010690525) :
    2999876 ≤ min T (min A (n - 1000000000000)) := by
  by_contra! hn
  have := lower (e := 7690650) (ρ := 126) (Y := 146180) h (by decide) (by decide)
    (by constructor <;> rw [root] <;> decide) (by unfold HasEdges; rw [root]; decide) (by omega)
  omega

/-- At most 88 register lengths can compete. Each additional
gate saved removes one length from consideration. -/
theorem single_length {n A T : ℕ} (h : Relaxed n 1000000000000 A G T)
    (hu : G ≤ 3000010690521) (ht : min T (min A (n - 1000000000000)) ≤ 2999876) :
    1000002999876 ≤ n ∧ n + (3000010690521 - G) ≤ 1000002999963 := by
  have := single_floor h (by omega)
  have p : PeakTest 1000000000000 7690557 125 128 145604 := by
    constructor <;> simp only [slack, root] <;> decide
  have := h.gates_of_failed_test (by decide) p
    (by unfold HasEdges; rw [root]; decide) (by rw [root]; exact ht)
  omega

/-- At the cap met by `single_circuit` the total gate gap is at most 87. -/
theorem single_bound {n A T : ℕ} (h : Relaxed n 1000000000000 A G T)
    (ht : min T (min A (n - 1000000000000)) ≤ 2999876) :
    3000010690434 ≤ G := by
  by_contra! hn
  have := single_length h (by omega) ht
  omega

/-- Each resource minimum is exact over a five-gate interval,
even if a competing schedule can change its register length. -/
theorem single_exact (r : ResourceCost R w) (hl : 3000010690521 ≤ G) (hu : G ≤ 3000010690525) :
    resourceAtGates 1000000000000 G R = w * 2999876 :=
  r.total_match (single_circuit.mono le_rfl le_rfl hl le_rfl) (fun h => single_floor h hu)

/-- Positive weights with two units left over. -/
example :
    gatesAtCost 1000000000000 44998142 (fun b a t => 3 * b + 5 * a + 7 * t) =
      deadlineGates 1000002999876 1000000000000 2999876 2999876 :=
  single_circuit.weighted_deadline (u := 3) (v := 5) (z := 7) (d := 2)
    (by decide) (fun h => single_floor h.relaxed (by decide)) (by decide) (by decide) (by decide)

/-- Two distinct prices for hardware with no charge for time. -/
example :
    gatesAtCost 1000000000000 14999380 (fun b a _ => 2 * b + 3 * a) =
      gatesAtCost 1000000000000 5999752 (fun b a _ => b + a) := by
  simpa using single_circuit.weighted_support (u := 2) (v := 3) (z := 0)
    (x := 1) (y := 1) (w := 0) (by decide) (fun h => single_floor h.relaxed (by decide))
    (by decide) (by decide) (by decide)

/-- At the new gate count the uncertainty in each resource
is down to two units. -/
theorem fast_interval (r : ResourceCost R w) (hl : 3000010701210 ≤ G) (hu : G ≤ 3000010701218) :
    resourceAtGates 1000000000000 G R ∈ Set.Icc (w * 2999731) (w * 2999733) := by
  apply r.total_interval (fast_circuit.mono le_rfl le_rfl hl le_rfl)
  intro n A T h
  by_contra! hn
  have := lower (e := 7701488) (ρ := 271) (Y := 213818) h (by decide) (by decide)
    (by constructor <;> rw [root] <;> decide) (by unfold HasEdges; rw [root]; decide) (by omega)
  omega

end Total

end UnequalLatinTests
