/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Thirds
import FTQCLean.FT.Readout.TotalGates.Savings
import FTQCLean.FT.Readout.TotalGates.Step
import FTQCLean.FT.Readout.TotalGates.EdgeTest
import FTQCLean.FT.Readout.TotalGates.Power
import FTQCLean.Stabilizer.CheckCost.TotalGates.Oscillation
import FTQCLean.FT.Readout.TotalGates.Cost
import FTQCLean.FT.Readout.TripartiteLatin.PowerBudget
import FTQCLean.FT.Readout.TripartiteLatin.Reduced
import FTQCLean.FT.Readout.TripartiteLatin.FineStep
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Cluster
import FTQCLean.FT.Readout.TripartiteLatin.FastOptimal
import FTQCLean.FT.Readout.TripartiteLatin.Savings
import FTQCLean.FT.Readout.TripartiteLatin.Faster
import FTQCLean.FT.Readout.TripartiteLatin.Oscillation
import FTQCLean.FT.Readout.TripartiteLatin.Optimal
import FTQCLean.FT.Readout.TripartiteLatin.Limits
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Envelope
import FTQCLean.FT.Readout.TripartiteLatin.Certificate
import FTQCLean.FT.Readout.Bounds.EdgeTest
import FTQCLean.FT.Readout.Bounds.PeakPrice
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Parity
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Square
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Flexible

/-!
# Readout near and at one trillion logical qubits

An explicit panel with classes of sizes 534, 534 and 357 leaves
a gap of at most 64 gates in premium and 66 in total work.
-/

open Symp.Checks.TripartiteLatin StabCode.Work

namespace TripartiteLatinTests

theorem panel : Design 998228118565 999114 7661118 :=
  Sharp.design (v := 89) (by decide)

example : StabCode.Work 998231115908 998228118565 3 2994695014156 :=
  panel.work

example : PauliReadout.Direct 998231115908 998228118565 2997343 2994695014156 2997343 :=
  .of_tripartite panel (by decide) (by decide)

example : 7661054 ≤ premium 998228118565 ∧ premium 998228118565 ≤ 7661118 := by
  have h : 7661118 ≤ premium 998228118565 + 64 := Sharp.premium_gap (v := 89) (by decide)
  exact ⟨by omega, panel.fits.premium_le⟩

example : totalWork 998228118565 ∈ Set.Icc 2994695014090 2994695014156 := by
  have h : 2994695014156 ≤ totalWork 998228118565 + 66 := Sharp.total_gap (v := 89) (by decide)
  exact ⟨by omega, panel.work.totalWork_le⟩

open PauliReadout

/-- Keep 166,839 groups of four triangles. The two rectangles
supply the 20 remaining positions on each side. -/
theorem compact : Design 1000000000000 1000000 7669175 := by
  have a := Component.flexible (l := 523) (a := 376) (q := 166839) (by decide) (by decide)
  have b := Component.one (x := 2) (y := 2) (by decide) (by decide)
  have c := Component.one (x := 2) (y := 3) (by decide) (by decide)
  have d := Component.square (q := 2) (by decide)
  apply (((a.add b).add c).add d).design <;> decide

theorem trillion : Direct 1000003000001 1000000000000 3000001 3000010669176 3000001 :=
  .of_tripartite compact (by decide) (by decide)

private theorem root : Nat.sqrt 1000000000000 = 1000000 := Nat.sqrt_eq 1000000

theorem trillion_price : 7667854 ≤ premium 1000000000000 ∧ premium 1000000000000 ≤ 7669175 := by
  have hh := premium_uniform_lower (k := 1000000000000) (by rw [root]; decide)
  rw [root, show Nat.sqrt (14 * 1000000 - 1) = 3741 by decide +kernel] at hh
  exact ⟨by omega, compact.fits.premium_le⟩

private theorem total_floor : 3000010667856 ≤ totalWork 1000000000000 := by
  have hh := totalWork_thirds (k := 1000000000000) (by rw [root]; decide)
  rw [root, show positionRoot 1000000000000 = 3742 by decide +kernel] at hh
  omega

theorem trillion_lower {n A G T : ℕ} (h : Relaxed n 1000000000000 A G T) :
    3000010667856 ≤ G :=
  total_floor.trans h.total_work.totalWork_le

private theorem depth_test :
    3 * 7669175 + 58 < 23 * Nat.sqrt 1000000000000 +
      (peakDemand 1000000000000 1 - 1).sqrt + 1 := by
  rw [show (peakDemand 1000000000000 1 - 1).sqrt = 9899 by decide +kernel, root]
  decide

/-- A cap on any one of spare sites, controls or depth
raises the necessary price, even with free sign repairs. -/
theorem priced_cap {n A T G : ℕ} (h : Relaxed n 1000000000000 A G T)
    (hu : min T (min A (n - 1000000000000)) ≤ 3000001) :
    n + 2000000000000 + 7669147 ≤ G := by
  have p : PeakTest 1000000000000 7669146 0 3 14888 := by
    constructor <;> simp only [slack, root] <;> decide
  exact h.gates_of_failed_test (by decide) p
    (by unfold HasEdges; rw [root]; decide) (by rw [root]; exact hu)

/-- The price on the compact length, allowing any width or time. -/
theorem compact_gate_interval {A T : ℕ} (ha : 3000001 ≤ A) (ht : 3000001 ≤ T) :
    3000010669148 ≤ deadlineGates 1000003000001 1000000000000 A T ∧
    deadlineGates 1000003000001 1000000000000 A T ≤ 3000010669176 := by
  obtain ⟨h, hu⟩ := deadlineGates_spec (trillion.mono le_rfl ha le_rfl ht)
  exact ⟨priced_cap h.relaxed (by omega), hu⟩

theorem compact_limits {n A T : ℕ}
    (h : Relaxed n 1000000000000 A (n + 2000000000000 + 7669175) T) :
    3000001 ≤ T ∧ 3000001 ≤ A ∧ 3000001 ≤ n - 1000000000000 := by
  have hh := h.peak_floor (ρ := 1) (by rw [root]; decide) depth_test
  rw [root] at hh
  omega

/-- All three minima over arbitrary lengths. -/
theorem compact_exact :
    spare 1000000000000 7669175 = 3000001 ∧
    depthAtPremium 1000000000000 7669175 = 3000001 ∧
    wiresAtPremium 1000000000000 7669175 = 6000002 := by
  exact exact_at_price (ρ := 1) trillion (by rw [root]; decide) (by rw [root]) depth_test

example {n A : ℕ} (hn : 1000003002567 ≤ n) (ha : n - 1000000000000 ≤ A) :
    leastGates n 1000000000000 A = n + 2000000000000 + premium 1000000000000 :=
  leastGates_compressed trillion_price.2
    ((by decide +kernel : 1000000000000 + allowance 1000000000000 7669175 ≤ 1000003002567).trans hn)
    ha

/-- Saving six units of board width and adding three batches
per side gives the earlier deadline with a single rectangle. -/
theorem same_time : BatchDesign 1000000000000 999994 3 7674543 := by
  have a := Component.flexible (l := 1645) (a := 1204) (q := 1667215) (by decide) (by decide)
  have b := Component.one (x := 4) (y := 5) (by decide) (by decide)
  apply (a.add b).batches (w := 334428) <;> decide

example : Direct 1000002999989 1000000000000 2999989 3000010674532 2999989 :=
  .of_latin_batches same_time (by decide) (by decide)

example : Direct 1000003008988 1000000000000 3008988 3000010683531 2999989 :=
  .of_latin_batches same_time (by decide) (by decide)

/-- The same deadline forces the premium to within 38 gates
of the batched example, even with arbitrary length. -/
theorem same_time_lower {n A T G : ℕ} (h : Relaxed n 1000000000000 A G T)
    (hu : min T (min A (n - 1000000000000)) ≤ 2999989) :
    n + 2000000000000 + 7674505 ≤ G := by
  have p : PeakTest 1000000000000 7674504 12 15 47252 := by
    constructor <;> simp only [slack, root] <;> decide
  exact h.gates_of_failed_test (by decide) p
    (by unfold HasEdges; rw [root]; decide) (by rw [root]; exact hu)

/-- The same circuit attains all three minimum resources
at its premium, even when competitors can choose the length. -/
theorem same_time_exact :
    spare 1000000000000 7674543 = 2999989 ∧
    depthAtPremium 1000000000000 7674543 = 2999989 ∧
    wiresAtPremium 1000000000000 7674543 = 5999978 := by
  apply exact_at_price (ρ := 13) (s := 2999989)
    (Direct.of_latin_batches same_time (by decide) (by decide))
    (by rw [root]; decide) (by rw [root])
  rw [show (peakDemand 1000000000000 13 - 1).sqrt = 24535 by decide +kernel, root]
  decide

/-- Save 135 checks, staying within the earlier premium. -/
theorem faster : BatchDesign 1000000000000 999865 135 7691799 := by
  have a := Component.bulk (l := 5086) (z := 34) (m := 5052) (c := 4125) (by decide) rfl
  have b := Component.one (x := 13) (y := 13) (by decide) (by decide)
  have c := Component.square (q := 12) (by decide)
  have d := Component.square (q := 2) (by decide)
  apply (((a.add b).add c).add (d.add d)).batches (w := 336679) <;> decide

example : Direct 1000002999866 1000000000000 2999866 3000010691665 2999866 :=
  .of_latin_batches faster (by decide) (by decide)

/-- Save 130 layers relative to the paired circuit and
stay within its premium even at the smaller length. -/
theorem faster_at_premium : BatchDesign 1000000000000 999928 37 7692215 := by
  have a := Component.flexible (l := 5617) (a := 3571) (q := 17668575) (by decide) (by decide)
  have c := Component.square (q := 2) (by decide)
  have t := c.add c
  apply (a.add (c.add (t.add t))).batches (w := 337054) <;> decide

theorem short_clock : Direct 1000002999859 1000000000000 2999859 3000010692074 2999859 :=
  .of_latin_batches faster_at_premium (by decide) (by decide)

/-- At every premium in this interval, including the earlier
paired price of 7,692,258, the optimal depth and spare count
are each determined to one unit. -/
theorem short_clock_minima {e : ℕ} (hl : 7692215 ≤ e) (hu : e ≤ 7692262) :
    spare 1000000000000 e ∈ Set.Icc 2999858 2999859 ∧
    depthAtPremium 1000000000000 e ∈ Set.Icc 2999858 2999859 ∧
    wiresAtPremium 1000000000000 e ∈ Set.Icc 5999716 5999718 := by
  apply near_minima (k := 1000000000000) (s := 2999858) (e := e)
    (short_clock.mono le_rfl le_rfl (by omega) le_rfl)
  intro n A T h
  have p : PeakTest 1000000000000 7692262 144 147 156176 := by
    constructor <;> simp only [slack, root] <;> decide
  have hh := h.peak_of_failed_test (by decide) p
    (by unfold HasEdges; rw [root]; decide) (by omega)
  rw [root] at hh
  exact hh

/-- Another layer fits within the paired circuit's total gate budget. -/
theorem fastest_example : BatchDesign 1000000000000 999939 20 7692291 := by
  have a := Component.flexible (l := 5388) (a := 4003) (q := 20668141) (by decide) (by decide)
  have b := Component.one (x := 2) (y := 2) (by decide) (by decide)
  apply ((a.add b).add Component.odd).batches (w := 336905) <;> decide

example : Direct 1000002999858 1000000000000 2999858 3000010692149 2999858 :=
  .of_latin_batches fastest_example (by decide) (by decide)

section Total

variable {n A T G w : ℕ} {R : ℕ → ℕ → ℕ → ℕ}

/-- An absolute gate limit, even if a competitor changes length. -/
theorem compact_total_floor (h : Relaxed n 1000000000000 A G T) (hg : G ≤ 3000010669176) :
    3000001 ≤ min T (min A (n - 1000000000000)) := by
  have p : TotalTest 1000000000000 10669176 8200 2999946 := by
    constructor <;> (try simp only [totalSlack, root]) <;> decide
  have hx := h.total_peak (ρ := 1) hg p (by rw [root]; decide)
    (by rw [show (peakDemand 1000000000000 1 - 1).sqrt = 9899 by decide +kernel, root]; decide)
  rw [root] at hx
  exact hx

/-- The 28-gate gap at this deadline holds over all lengths. -/
theorem compact_total_cap (h : Relaxed n 1000000000000 A G T)
    (hu : min T (min A (n - 1000000000000)) ≤ 3000001) :
    3000010669148 ≤ G := by
  by_contra! hn
  have := compact_total_floor h (by omega)
  have := priced_cap h hu
  omega

/-- With all resources free this layout leaves a 1,320-gate interval. -/
theorem trillion_total : totalWork 1000000000000 ∈ Set.Icc 3000010667856 3000010669176 :=
  ⟨total_floor, trillion.work_bound.totalWork_le⟩

theorem compact_total_exact (r : ResourceCost R w) :
    resourceAtGates 1000000000000 3000010669176 R = w * 3000001 :=
  r.total_match trillion (fun h => compact_total_floor h le_rfl)

theorem same_time_total_floor (h : Relaxed n 1000000000000 A G T) (hg : G ≤ 3000010674532) :
    2999989 ≤ min T (min A (n - 1000000000000)) := by
  have p : TotalTest 1000000000000 10674532 25400 2999849 := by
    constructor <;> (try simp only [totalSlack, root]) <;> decide
  have hx := h.total_peak (ρ := 13) hg p (by rw [root]; decide)
    (by rw [show (peakDemand 1000000000000 13 - 1).sqrt = 24535 by decide +kernel, root]; decide)
  rw [root] at hx
  exact hx

theorem same_time_total_cap (h : Relaxed n 1000000000000 A G T)
    (hu : min T (min A (n - 1000000000000)) ≤ 2999989) :
    3000010674494 ≤ G := by
  by_contra! hn
  have := same_time_total_floor h (by omega)
  have := same_time_lower h hu
  omega

theorem same_time_total_exact (r : ResourceCost R w) :
    resourceAtGates 1000000000000 3000010674532 R = w * 2999989 :=
  r.total_match (Direct.of_latin_batches same_time (by decide) (by decide))
    (fun h => same_time_total_floor h le_rfl)

/-- Two successive peak tests at the same absolute price. -/
private theorem fast_total_floor (h : Relaxed n 1000000000000 A G T) (hg : G ≤ 3000010692149) :
    2999833 ≤ min T (min A (n - 1000000000000)) := by
  have p : TotalTest 1000000000000 10692149 95100 2998449 := by
    constructor <;> (try simp only [totalSlack, root]) <;> decide
  have hx := h.total_peak (ρ := 169) hg p (by rw [root]; decide)
    (by rw [show (peakDemand 1000000000000 169 - 1).sqrt = 84581 by decide +kernel, root]; decide)
  rw [root] at hx
  exact hx

theorem short_clock_total (r : ResourceCost R w) :
    resourceAtGates 1000000000000 3000010692074 R ∈ Set.Icc (w * 2999858) (w * 2999859) := by
  apply r.total_interval short_clock
  intro n A T h
  have := fast_total_floor h (by decide)
  have p : PeakTest 1000000000000 7692262 144 147 156176 := by
    constructor <;> simp only [slack, root] <;> decide
  have hh := h.peak_of_failed_test (by decide) p
    (by unfold HasEdges; rw [root]; decide) (by omega)
  rw [root] at hh
  exact hh

theorem fastest_total (r : ResourceCost R w) :
    resourceAtGates 1000000000000 3000010692149 R ∈ Set.Icc (w * 2999857) (w * 2999858) := by
  apply r.total_interval (Direct.of_latin_batches fastest_example (by decide) (by decide))
  intro n A T h
  have := fast_total_floor h le_rfl
  have p : PeakTest 1000000000000 7692349 145 148 156716 := by
    constructor <;> simp only [slack, root] <;> decide
  have hh := h.peak_of_failed_test (by decide) p
    (by unfold HasEdges; rw [root]; decide) (by omega)
  rw [root] at hh
  exact hh

/-- Hold the entire gate budget of the paired example fixed.
Save 256 layers, 9,255 controls, 9,255 spare sites and 24 gates. -/
theorem paired_total_design : BatchDesign 1000000000000 999884 40 7701489 := by
  have a := Component.flexible (l := 7433) (a := 5342) (q := 38168099) (by decide) (by decide)
  have b := Component.one (x := 2) (y := 2) (by decide) (by decide)
  have c := Component.square (q := 2) (by decide)
  apply ((a.add (b.add b)).add c).batches (w := 338250) <;> decide

theorem paired_total_circuit : Direct 1000002999733 1000000000000 2999733 3000010701222 2999733 :=
  .of_latin_batches paired_total_design (by decide) (by decide)

/-- Optimize the depth, hardware or a weighted sum at the
paired circuit's total gate count. The possible interval has
width three for each resource considered separately. -/
theorem paired_total_interval (r : ResourceCost R w) :
    resourceAtGates 1000000000000 3000010701246 R ∈ Set.Icc (w * 2999730) (w * 2999733) := by
  apply r.total_interval (paired_total_circuit.mono le_rfl le_rfl (by decide) le_rfl)
  intro n A T h
  have p : TotalPeakTest 1000000000000 7701550 272 150000 2996100 930000 275 214208 := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals (try simp only [totalSlack, root])
    all_goals decide
  have hh := h.total_peak_of_failed_test p (by unfold HasEdges; rw [root]; decide)
    (by rw [root]; decide)
  rw [root] at hh
  exact hh

/-- At the new circuit's deadline the total gate gap is 188. -/
theorem paired_total_cap (h : Relaxed n 1000000000000 A G T)
    (hu : min T (min A (n - 1000000000000)) ≤ 2999733) :
    3000010701034 ≤ G := by
  have p : TotalPeakTest 1000000000000 7701300 268 150000 2996100 930000 271 212636 := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals (try simp only [totalSlack, root])
    all_goals decide
  have hh := h.total_gates_of_failed_test p (by unfold HasEdges; rw [root]; decide)
    (by rw [root]; exact hu)
  rw [root] at hh
  exact hh

/-- Equality at the improved eighth-power threshold. -/
example (r : ResourceCost R w) :
    resourceAtGates (56 ^ 8) (tightGates (56 ^ 8)) R = w * 29503489 := by
  have hf : Nat.sqrt (56 ^ 8) = 9834496 := Nat.sqrt_eq 9834496
  rw [r.tight_total (by rw [hf]; decide +kernel), hf]

private theorem nineteen : GateStep 1000000000000 19 (reducedPrice 1000000000000 19) := by
  apply GateStep.reduced (by decide) (by rw [root]; decide)
  unfold peakDemand
  rw [root]
  decide +kernel

private theorem nineteen_circuit :
    Direct 1000002999982 1000000000000 2999982
      (1000002999982 + 2 * 1000000000000 + reducedPrice 1000000000000 19) 2999982 := by
  have hd := Direct.reduced (k := 1000000000000) (ρ := 19) (by decide) (by rw [root]; decide)
    (A := 2999982) (n := 1000002999982) (by rw [root]) (by decide)
  rw [root] at hd
  exact hd

theorem nineteen_total (r : ResourceCost R w) :
    resourceAtGates 1000000000000 3000010676546 R = w * 2999982 ∧
      resourceAtPremium 1000000000000 7676564 R = w * 2999982 := by
  have he := nineteen.optimal (s := 2999982) (by rw [root]) nineteen_circuit r
  rw [show reducedPrice 1000000000000 19 = 7676564 by decide +kernel] at he
  exact he

/-- A strict jump in the minimum total gate count. -/
theorem nineteen_step (r : ResourceCost R w) (hw : 0 < w) :
    gatesAtCost 1000000000000 (w * 2999982) R ≤ 3000010676546 ∧
      3000010676546 < gatesAtCost 1000000000000 (w * 2999981) R := by
  have he := nineteen.gates (s := 2999982) (by rw [root]) nineteen_circuit r hw
  rw [show reducedPrice 1000000000000 19 = 7676564 by decide +kernel] at he
  exact he

private theorem large_root : Nat.sqrt (10 ^ 24) = 10 ^ 12 := Nat.sqrt_eq (10 ^ 12)

example : GateStep (10 ^ 24) 9994 (reducedPrice (10 ^ 24) 9994) :=
  GateStep.uniform (by decide) (by rw [large_root]; decide) (by rw [large_root]; decide)

example : GateStep (10 ^ 24) 13033 (reducedPrice (10 ^ 24) 13033) := by
  apply GateStep.reduced (by decide) (by rw [large_root]; decide)
  apply ReducedWindow.root_step
  rw [large_root]
  decide +kernel

end Total

/-- The first admissible square and the two consecutive payloads
on opposite sides of the rounding threshold. -/
example : Design 4294967296 65536 503594 := by
  have h := Design.tight (k := 4294967296) (by decide +kernel)
  rwa [show tight 4294967296 = 503594 by decide +kernel,
    show Nat.sqrt 4294967296 = 65536 by decide +kernel] at h

example : Design 4295054677 65536 503966 := by
  have h := Design.economy (k := 4295054677) (by decide +kernel)
  rwa [show economy 4295054677 = 503966 by decide +kernel,
    show width 4295054677 = 65536 by decide +kernel] at h

example : Design 4295054678 65537 503282 := by
  have h := Design.economy (k := 4295054678) (by decide +kernel)
  rwa [show economy 4295054678 = 503282 by decide +kernel,
    show width 4295054678 = 65537 by decide +kernel] at h

/-- Last payload before the next square. Both designs use
one control per spare site. -/
example : Direct 4295294977 4295098368 196609 12885995820 196609 := by
  have h := Design.tight (k := 4295098368) (by decide +kernel)
  rw [show tight 4295098368 = 504107 by decide +kernel,
    show Nat.sqrt 4295098368 = 65536 by decide +kernel] at h
  exact .of_tripartite h (by decide) (by decide)

example : Direct 4295294980 4295098368 196612 12885995317 196612 := by
  have h := Design.economy (k := 4295098368) (by decide +kernel)
  rw [show economy 4295098368 = 503601 by decide +kernel,
    show width 4295098368 = 65537 by decide +kernel] at h
  exact .of_tripartite h (by decide) (by decide)

/-- The improved formula saves 372 gates at the first square,
with the same length, controls and depth. -/
example : BatchDesign 4294967296 65536 0 503222 := by
  have h := (Balanced.at_floor (k := 4294967296) (ρ := 0)
    (by decide +kernel) (by intro _; decide +kernel)).design
  rwa [show Nat.sqrt 4294967296 = 65536 by decide +kernel,
    show finePrice 4294967296 65536 0 = 503222 by decide +kernel] at h

/-- Both ends of the first interval covered by the new uniform
separation test at `3t` layers. -/
example :
    spare 347892350976 4524697 = 1769472 ∧
    depthAtPremium 347892350976 4524697 = 1769472 ∧
    wiresAtPremium 347892350976 4524697 = 3538944 := by
  have h := fine_exact (k := 347892350976) (ρ := 1) (by decide +kernel)
    (by decide +kernel) (by omega)
  rwa [show Nat.sqrt 347892350976 = 589824 by decide +kernel,
    show finePrice 347892350976 589824 1 = 4524697 by decide +kernel] at h

example :
    spare 347893530624 4525995 = 1769472 ∧
    depthAtPremium 347893530624 4525995 = 1769472 ∧
    wiresAtPremium 347893530624 4525995 = 3538944 := by
  have h := fine_exact (k := 347893530624) (ρ := 1) (by decide +kernel)
    (by decide +kernel) (by omega)
  rwa [show Nat.sqrt 347893530624 = 589824 by decide +kernel,
    show finePrice 347893530624 589824 1 = 4525995 by decide +kernel] at h

/-- The generic formula and the hand-sized panel both certify
the same resource minima at their respective premiums. -/
example :
    spare 1000000000000 7674756 = 2999989 ∧
    depthAtPremium 1000000000000 7674756 = 2999989 ∧
    wiresAtPremium 1000000000000 7674756 = 5999978 := by
  have h := Balanced.at_floor (k := 1000000000000) (ρ := 12) (by rw [root]; decide) (by omega)
  have he := fine_exact_at h (by rw [root]; decide)
    (FineWindow.step_test h.room (by unfold FineWindow.loss peakDemand; rw [root]; decide +kernel))
  rwa [root, show finePrice 1000000000000 1000000 12 = 7674756 by decide +kernel] at he

/-- Dropping nine batches per side costs no extra layers. -/
example :
    spare 1000000000000 7674728 = 2999989 ∧
    depthAtPremium 1000000000000 7674728 = 2999989 ∧
    wiresAtPremium 1000000000000 7674728 = 5999978 := by
  have he : reducedPrice 1000000000000 12 = 7674728 := by
    unfold reducedPrice
    rw [root]
    decide +kernel
  have h := reduced_exact_at (k := 1000000000000) (ρ := 12) (by decide) (by rw [root]; decide)
    (by rw [he]; unfold peakDemand; rw [root]; decide +kernel)
  rwa [he, root] at h

/-- A deadline beyond the old range. -/
example : Direct 1000002999832 1000000000000 2999832 3000010694523 2999832 := by
  have h := Direct.reduced (k := 1000000000000) (ρ := 169) (A := 2999832)
    (n := 1000002999832) (by decide) (by rw [root]; decide) (by rw [root]) (by decide)
  rw [root, show reducedPrice 1000000000000 169 = 7694691 by
    unfold reducedPrice; rw [root]; decide +kernel] at h
  exact h

/-- At a saving of one million layers the change of board
lowers the uniform gate budget by 763,507. -/
example :
    let k := 10 ^ 24
    reducedPrice k 1000000 + 763507 = finePrice k 1000000000000 1000000 ∧
    reducedPrice k 1000000 ≤ freeExcess k (3 * k.sqrt + 1 - 1000000) + 578261 := by
  intro k
  have hr : k.sqrt = 1000000000000 := Nat.sqrt_eq 1000000000000
  have h := (freeExcess_reduced (k := k) (ρ := 1000000) (by decide) (by rw [hr]; decide)).gap
  have hp : (reducedSpan 1000000000000 1000000).sqrt.sqrt.sqrt = 159 := by decide +kernel
  simp only [hr, hp, add_assoc] at h
  simp only [hr]
  refine ⟨?_, h⟩
  simp only [reducedPrice, hr]
  unfold k
  decide +kernel

example {k : ℕ} (hk : 65536 ≤ k.sqrt) (hq : 3 * k ≤ 3 * k.sqrt ^ 2 + 2 * k.sqrt) :
    finePrice k k.sqrt 0 ≤ freeExcess k (3 * k.sqrt + 1) + 20 * k.sqrt.sqrt.sqrt.sqrt + 77 :=
  tight_fine hk hq

example {k ρ : ℕ} (hp : 0 < ρ) (hk : 65536 * (ρ + 1) ≤ k.sqrt) :
    finePrice k k.sqrt ρ ≤ freeExcess k (3 * k.sqrt + 1 - ρ) +
      20 * (span k.sqrt ρ).sqrt.sqrt.sqrt + 2 * ρ + 77 :=
  (freeExcess_fine (Balanced.at_floor hk (by omega))).gap

example {k ρ n A : ℕ} (hp : 0 < ρ) (ht : 65536 * (ρ + 2) ^ 2 ≤ k.sqrt)
    (hr : 49 * (ρ + 2) ^ 3 ≤ k.sqrt) (hn : k + (3 * k.sqrt + 1 - ρ) ≤ n) (ha : n - k ≤ A) :
    let s := 3 * k.sqrt + 1 - ρ
    deadlineGates n k A s < deadlineGates n k A (s - 1) := by
  have h := deadlineGates_fine_step ht hr (by omega) hn ha
  exact h.1.trans_lt h.2

/-- The uniform result applies from the stated eighth power. -/
example {k : ℕ} (h : 60 ^ 8 ≤ k) :
    spare k (tight k) = 3 * k.sqrt + 1 ∧
    depthAtPremium k (tight k) = 3 * k.sqrt + 1 ∧
    wiresAtPremium k (tight k) = 6 * k.sqrt + 2 :=
  tight_exact (Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (Nat.le_sqrt.mpr h)))

open Filter Real

/-- The optimal lower coefficient persists with fixed
length and all three resource budgets imposed. -/
example :
    let s := fun k : ℕ => 3 * k.sqrt + 4
    let f := fun k => deadlineGates (k + s k) k (s k) (s k) - (k + s k + 2 * k)
    liminf (scaled f) atTop = √14 / 3 ∧ limsup (scaled f) atTop ≤ 29 * √6 / 18 := by
  intro s
  exact deadlineGates_envelope (n := fun k => k + s k) (A := s) (T := s)
    (Eventually.of_forall fun k => ⟨le_rfl, by omega, le_rfl⟩)

example {k : ℕ} (hk : 65536 ≤ k.sqrt) (hq : 3 * k ≤ 3 * k.sqrt ^ 2 + 2 * k.sqrt) :
    tight k ≤ freeExcess k (3 * k.sqrt + 1) + 24 * k.sqrt.sqrt.sqrt + 145 :=
  (freeExcess_window hk).gap hq

/-- At the first clock, even the least price over unrestricted
lengths has different lower and upper limiting coefficients. -/
example (a : ℝ) :
    ¬Tendsto (scaled fun k => freeExcess k (3 * k.sqrt + 1)) atTop (nhds a) :=
  freeExcess_no_limit a

example :
    let f := fun k => freeExcess k (3 * k.sqrt + 1)
    liminf (scaled f) atTop = √56 / 3 ∧ limsup (scaled f) atTop = √182 / 3 :=
  freeExcess_oscillation

example :
    let s := fun k : ℕ => 3 * k.sqrt + 1
    let f := fun k => deadlineGates (k + s k) k (s k) (s k) - (k + s k + 2 * k)
    liminf (scaled f) atTop = √56 / 3 ∧ limsup (scaled f) atTop = √182 / 3 := by
  intro s
  exact deadlineGates_oscillation (n := fun k => k + s k) (A := s) (T := s)
    (Eventually.of_forall fun k => ⟨by omega, by unfold s; omega⟩)

/-- Every saving from zero to the indicated scale has
a strictly higher optimal price for the next layer. -/
example {k m : ℕ} (h : 56 ^ 8 * (m + 2) ^ 6 ≤ k) :
    freeExcess k (3 * k.sqrt - m) < freeExcess k (3 * k.sqrt - (m + 1)) := by
  have hk : 56 ^ 4 * (m + 2) ^ 3 ≤ k.sqrt := Nat.le_sqrt'.mpr (by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact h)
  exact (freeExcess_step hk).1.trans_lt (freeExcess_step hk).2

example (x : ℝ) :
    MapClusterPt x atTop (scaled fun k => freeExcess k (3 * k.sqrt)) ↔
      √98 / 3 ≤ x ∧ x ≤ √224 / 3 := by
  simpa using freeExcess_spectrum 0 x

/-- Saving the integer fourth root in depth produces a
correction of order `k^(3/8)` with a sharp coefficient. -/
example :
    Tendsto (fun k : ℕ => correction k (freeExcess k (3 * k.sqrt - k.sqrt.sqrt)) /
      (√(k.sqrt.sqrt : ℝ) * √√(k : ℝ))) atTop (nhds (√42 / 3)) := by
  apply freeExcess_growing (m := fun k => k.sqrt.sqrt) _
    (FastWindow.root_tends.comp FastWindow.root_tends)
  have ht : Tendsto (fun k : ℕ => √(k.sqrt : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp FastWindow.root_tends)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.const_div_atTop 1)
    (.of_forall fun _ => by positivity) ?_
  filter_upwards [FastWindow.root_tends.eventually (eventually_gt_atTop 0)] with k hp
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right Real.nat_sqrt_le_real_sqrt (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

/-- No change of register length, circuit or schedule can improve
any weighted sum of these budgets at the compact price. -/
example (u v z : ℕ) :
    resourceAtPremium 1000000000000 7669175 (fun b a t => u * b + v * a + z * t) =
      (u + v + z) * 3000001 := by
  apply (ResourceCost.weighted u v z).exact_of_match trillion
  intro n A T h
  obtain ⟨ht, ha, hn⟩ := compact_limits h
  omega

/-- Budgeting an extra `2 k^(3/8)` buys a common saving of
`(6/7 + o(1)) k^(1/4)` in the three resources. -/
example :
    Tendsto (fun k : ℕ => (3 * √(k : ℝ) -
      resourceAtPremium k (powerBudget (3 / 8) 2 k) (fun b a t => max t (max a b))) /
      (k : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds (6 / 7)) := by
  convert simultaneous_power (α := 3 / 8) (c := 2) (by norm_num) (by norm_num)
    (by norm_num) using 1 <;> norm_num

/-- A non-power-law surplus in the same range gives the
corresponding inverse law for the extra wires. -/
example {e : ℕ → ℕ} (h : IntermediateBudget e) :
    Tendsto (fun k : ℕ => (6 * √(k : ℝ) - wiresAtPremium k (e k)) /
      (correction k (e k) ^ 2 / √(k : ℝ))) atTop (nhds (3 / 7)) :=
  wiresAtPremium_inverse h

/-- Even unlimited resources do not give a constant next term. -/
example (x : ℝ) : ¬ Tendsto (scaled premium) atTop (nhds x) :=
  premium_fourth_no_limit x

/-- In particular the coefficient `3/2` occurs along an
unbounded sequence of globally optimal gate budgets. -/
example : MapClusterPt (3 / 2 : ℝ) atTop (scaled premium) := by
  apply premium_cluster
  · have : √14 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have : 9 ≤ √98 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

example (x : ℝ) :
    ¬ Tendsto (scaled fun k => freeExcess k (3 * k.sqrt + 4)) atTop (nhds x) :=
  (admits_free (d := 4) (T := fun k => 3 * k.sqrt + 4) (.of_forall fun _ => le_rfl)).no_limit x

/-- With the *same total count* at every length, doubling a
`k^(3/8)` surcharge buys four times the leading saving. -/
example :
    Tendsto (fun k : ℕ => (3 * √(k : ℝ) -
      resourceAtGates k (powerGates (3 / 8) 2 k) (fun b a t => max t (max a b))) /
      (k : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds (6 / 7)) := by
  convert simultaneous_gates_power (α := 3 / 8) (c := 2) (by norm_num) (by norm_num)
    (by norm_num) using 1 <;> norm_num

/-- The reference price may instead be the exact optimum. -/
example {b : ℕ → ℕ} (hb : GateSurplus (fun k => b k)) :
    Tendsto (fun k : ℕ => (3 * √(k : ℝ) -
      resourceAtGates k (totalWork k + b k) (fun _ _ t => t)) /
      ((b k : ℝ) ^ 2 / √(k : ℝ))) atTop (nhds (3 / 14)) := by
  have r : ResourceCost (fun _ _ t => t) 1 := by simpa using ResourceCost.weighted 0 0 1
  simpa using extra_gates r (by decide) hb

example (x : ℝ) : MapClusterPt x atTop totalScaled ↔
    √14 / 3 ≤ x ∧ x ≤ limsup totalScaled atTop :=
  totalWork_spectrum x

end TripartiteLatinTests
