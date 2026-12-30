/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Limits
import FTQCLean.Stabilizer.TripartiteLatin.Envelope
import FTQCLean.FT.Readout.TripartiteLatin.Certificate
import FTQCLean.FT.Readout.FourthRoot
import FTQCLean.Stabilizer.TripartiteLatin.Parity
import FTQCLean.Stabilizer.TripartiteLatin.Square
import FTQCLean.Stabilizer.TripartiteLatin.Concentrated

/-!
# Readout near and at one trillion logical qubits

A single panel with classes of sizes 534, 534 and 357 leaves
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

theorem compact_limits {n A T : ℕ}
    (h : Relaxed n 1000000000000 A (n + 2000000000000 + 7669199) T) :
    2999959 ≤ T ∧ 2999959 ≤ A ∧ 2999959 ≤ n - 1000000000000 :=
  h.resources_ge (b := 7962) (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : 2999959 ≤ depthAtPremium 1000000000000 7669199 ∧
    depthAtPremium 1000000000000 7669199 ≤ 3000001 := by
  obtain ⟨n, A, h⟩ := depthAtPremium_spec trillion_price.2
  exact ⟨(compact_limits h.relaxed).1, Direct.depth_le (n := 1000003000001)
    (k := 1000000000000) (A := 3000001) (e := 7669199) trillion⟩

example : 5999918 ≤ wiresAtPremium 1000000000000 7669199 ∧
    wiresAtPremium 1000000000000 7669199 ≤ 6000002 := by
  obtain ⟨n, A, T, h, hw⟩ := wiresAtPremium_spec trillion_price.2
  have := compact_limits h.relaxed
  exact ⟨by omega, Direct.wires_le (n := 1000003000001)
    (k := 1000000000000) (A := 3000001) (e := 7669199) trillion⟩

example {n A : ℕ} (hn : 1000003002591 ≤ n) (ha : n - 1000000000000 ≤ A) :
    leastGates n 1000000000000 A = n + 2000000000000 + premium 1000000000000 :=
  leastGates_compressed trillion_price.2
    ((by decide +kernel : 1000000000000 + allowance 1000000000000 7669199 ≤ 1000003002591).trans hn)
    ha

/-- Keep the earlier deadline. -/
theorem same_time : Design 1000000000000 999996 7674741 := by
  have a := Component.bulk (l := 1524) (z := 1422) (m := 102) (c := 3) (by decide) rfl
  have b := Component.two (x := 31) (y := 34) (t := 2) (by decide) (by decide) (by decide)
  have c := Component.square (q := 12) (by decide)
  have d := Component.square (q := 2) (by decide)
  apply (((a.add b).add c).add ((d.add d).add (d.add d))).design <;> decide

example : Direct 1000002999989 1000000000000 2999989 3000010674730 2999989 :=
  .of_tripartite same_time (by decide) (by decide)

example : Direct 1000003008988 1000000000000 3008988 3000010683729 2999989 :=
  .of_tripartite same_time (by decide) (by decide)

/-- A faster design using an odd width and the six-vertex panel. -/
theorem faster : Design 1000000000000 999955 7692055 := by
  have a := Component.bulk (l := 4774) (z := 4748) (m := 26) (c := 4) (by decide) rfl
  have b := Component.two (x := 33) (y := 35) (t := 2) (by decide) (by decide) (by decide)
  have c := Component.square (q := 56) (by decide)
  have d := Component.square (q := 5) (by decide)
  apply ((((a.add b).add Component.odd).add c).add d).design <;> decide

example : Direct 1000002999866 1000000000000 2999866 3000010691921 2999866 :=
  .of_tripartite faster (by decide) (by decide)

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

end TripartiteLatinTests
