/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TripartiteLatin.Cluster
import FTQCLean.FT.Readout.TripartiteLatin.FastOptimal
import FTQCLean.FT.Readout.TripartiteLatin.Savings
import FTQCLean.FT.Readout.TripartiteLatin.Faster
import FTQCLean.FT.Readout.TripartiteLatin.Oscillation
import FTQCLean.FT.Readout.TripartiteLatin.Optimal
import FTQCLean.FT.Readout.TripartiteLatin.Limits
import FTQCLean.Stabilizer.TripartiteLatin.Envelope
import FTQCLean.FT.Readout.TripartiteLatin.Certificate
import FTQCLean.FT.Readout.PeakPrice
import FTQCLean.Stabilizer.TripartiteLatin.Parity
import FTQCLean.Stabilizer.TripartiteLatin.Square
import FTQCLean.Stabilizer.TripartiteLatin.Concentrated

/-!
# Readout near and at one trillion logical qubits

An explicit panel with classes of sizes 534, 534 and 357 leaves
a gap of at most 176 gates to the optimum over all lengths.
-/

open Symp.Checks.TripartiteLatin StabCode.Work

namespace TripartiteLatinTests

theorem panel : Design 998228118565 999114 7661118 :=
  Sharp.design (v := 89) (by decide)

example : StabCode.Work 998231115908 998228118565 3 2994695014156 :=
  panel.work

example : PauliReadout.Direct 998231115908 998228118565 2997343 2994695014156 2997343 :=
  .of_tripartite panel (by decide) (by decide)

example : 7660942 ≤ premium 998228118565 ∧ premium 998228118565 ≤ 7661118 := by
  have h : 7661118 ≤ premium 998228118565 + 176 := Sharp.gap (v := 89) (by decide)
  exact ⟨by omega, panel.fits.premium_le⟩

open PauliReadout

/-- The main panel supplies 667,340 triangles and leaves
28 edge positions on each side. One rectangle serves these.
Squares of orders 6 and 4 finish the payload exactly. -/
theorem compact : Design 1000000000000 1000000 7669199 := by
  have a := Component.bulk (l := 547) (z := 305) (m := 242) (c := 31) (by decide) rfl
  have b := Component.one (x := 2) (y := 7) (by decide) (by decide)
  have c := Component.square (q := 6) (by decide)
  have d := Component.square (q := 4) (by decide)
  apply (((a.add b).add c).add d).design <;> decide

theorem trillion : Direct 1000003000001 1000000000000 3000001 3000010669200 3000001 :=
  .of_tripartite compact (by decide) (by decide)

theorem trillion_price : 7667743 ≤ premium 1000000000000 ∧ premium 1000000000000 ≤ 7669199 := by
  have hh := premium_fourth_lower 1000000000000
  rw [show Nat.sqrt 1000000000000 = 1000000 from Nat.sqrt_eq 1000000,
    show Nat.sqrt (14 * 1000000 - 1) = 3741 by decide +kernel,
    ite_eq_right (by decide : ¬(1000000 : ℕ) = 0)] at hh
  exact ⟨by omega, compact.fits.premium_le⟩

theorem trillion_lower {A G T : ℕ} (h : Relaxed 1000003000001 1000000000000 A G T) :
    3000010667744 ≤ G := by
  have := h.payload_bound
  have := trillion_price.1
  omega

private theorem root : Nat.sqrt 1000000000000 = 1000000 := Nat.sqrt_eq 1000000

private theorem depth_test :
    3 * 7669199 + 62 < 23 * Nat.sqrt 1000000000000 +
      (peakDemand 1000000000000 1 - 1).sqrt + 1 := by
  rw [show (peakDemand 1000000000000 1 - 1).sqrt = 9899 by decide +kernel, root]
  decide

/-- A cap on any one of spare sites, controls or depth
raises the necessary price, even with free sign repairs. -/
theorem priced_cap {n A T G : ℕ} (h : Relaxed n 1000000000000 A G T)
    (hu : min T (min A (n - 1000000000000)) ≤ 3000001) :
    n + 2000000000000 + 7669145 ≤ G := by
  have hh := h.peak_price (ρ := 0) (by rw [root]; decide) (by rw [root]; exact hu)
  rw [show (peakDemand 1000000000000 0 - 1).sqrt = 7483 by decide +kernel, root] at hh
  by_contra! hn
  have hx : G + 1 ≤ n + 2000000000000 + 7669145 := hn
  linarith only [hh, hx]

/-- The price on the compact length, allowing any width or time. -/
theorem compact_gate_interval {A T : ℕ} (ha : 3000001 ≤ A) (ht : 3000001 ≤ T) :
    3000010669146 ≤ deadlineGates 1000003000001 1000000000000 A T ∧
    deadlineGates 1000003000001 1000000000000 A T ≤ 3000010669200 := by
  obtain ⟨h, hu⟩ := deadlineGates_spec (trillion.mono le_rfl ha le_rfl ht)
  exact ⟨priced_cap h.relaxed (by omega), hu⟩

theorem compact_limits {n A T : ℕ}
    (h : Relaxed n 1000000000000 A (n + 2000000000000 + 7669199) T) :
    3000001 ≤ T ∧ 3000001 ≤ A ∧ 3000001 ≤ n - 1000000000000 := by
  have hh := h.peak_floor (ρ := 1) (by rw [root]; decide) depth_test
  rw [root] at hh
  omega

/-- All three minima over arbitrary lengths. -/
theorem compact_exact :
    spare 1000000000000 7669199 = 3000001 ∧
    depthAtPremium 1000000000000 7669199 = 3000001 ∧
    wiresAtPremium 1000000000000 7669199 = 6000002 := by
  exact exact_at_price (ρ := 1) trillion (by rw [root]; decide) (by rw [root]) depth_test

example {n A : ℕ} (hn : 1000003002591 ≤ n) (ha : n - 1000000000000 ≤ A) :
    leastGates n 1000000000000 A = n + 2000000000000 + premium 1000000000000 :=
  leastGates_compressed trillion_price.2
    ((by decide +kernel : 1000000000000 + allowance 1000000000000 7669199 ≤ 1000003002591).trans hn)
    ha

/-- Keep the earlier deadline while placing twelve batches on
each axis. The same assignment also works with the earlier length. -/
theorem same_time : BatchDesign 1000000000000 999988 12 7674651 := by
  have a := Component.bulk (l := 1798) (z := 93) (m := 1705) (c := 862) (by decide) rfl
  have b := Component.one (x := 4) (y := 13) (by decide) (by decide)
  have c := Component.square (q := 18) (by decide)
  have d := Component.square (q := 5) (by decide)
  have f := Component.square (q := 2) (by decide)
  apply ((((a.add b).add c).add d).add (f.add (f.add f))).batches (w := 334528) <;> decide

example : Direct 1000002999989 1000000000000 2999989 3000010674640 2999989 :=
  .of_latin_batches same_time (by decide) (by decide)

example : Direct 1000003008988 1000000000000 3008988 3000010683639 2999989 :=
  .of_latin_batches same_time (by decide) (by decide)

/-- The same deadline forces the premium to within 157 gates
of the batched example, even with arbitrary length. -/
theorem same_time_lower {n A T G : ℕ} (h : Relaxed n 1000000000000 A G T)
    (hu : min T (min A (n - 1000000000000)) ≤ 2999989) :
    n + 2000000000000 + 7674494 ≤ G := by
  have hh := h.faster_lower (m := 11) (by rw [root]; decide) (by rw [root]; exact hu)
  rw [show (fastDemand 1000000000000 11 - 1).sqrt = 23664 by decide +kernel, root] at hh
  by_contra! hn
  have hx : G + 1 ≤ n + 2000000000000 + 7674494 := hn
  linarith only [hh, hx]

/-- The same circuit attains all three minimum resources
at its premium, even when competitors can choose the length. -/
theorem same_time_exact :
    spare 1000000000000 7674651 = 2999989 ∧
    depthAtPremium 1000000000000 7674651 = 2999989 ∧
    wiresAtPremium 1000000000000 7674651 = 5999978 := by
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

/-- A further four layers still fit at the earlier paired gate allowance. -/
theorem fastest_example : BatchDesign 1000000000000 999861 139 7692149 := by
  have a := Component.bulk (l := 5415) (z := 32) (m := 5383) (c := 3740) (by decide) rfl
  have b := Component.one (x := 12) (y := 19) (by decide) (by decide)
  have c := Component.square (q := 13) (by decide)
  have d := Component.square (q := 10) (by decide)
  apply (((a.add b).add c).add d).batches (w := 336897) <;> decide

example : Direct 1000002999862 1000000000000 2999862 3000010692011 2999862 :=
  .of_latin_batches fastest_example (by decide) (by decide)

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
    tight k ≤ freeExcess k (3 * k.sqrt + 1) + 24 * k.sqrt.sqrt.sqrt + 146 :=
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

end TripartiteLatinTests
