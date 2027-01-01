/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.OddDistance

/-!
# Necessary and sufficient patch sizes, one million rounds

These tests check every smaller distance using integer arithmetic.
The lower bounds concern any decoder of the output in either basis.
-/

open ComposableFT MatchingGraph FowlerCircuit FowlerCircuit.Sizing

variable {b : CheckBasis} {h : ℝ} {d : ℕ}

private theorem rule_out {A v p₀ : ℕ} (hv : 0 < v) (hu : 2 * 1 ≤ v) (hp : 2 ≤ p₀)
    (he : (1 : ℝ) / v = 2 * (1 / p₀) / 3)
    (hbad : ∀ m : Fin A, ¬ Necessary 1 v (2 * 1000000 * (m.val + 1)) 40 m.val)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hw : Attainable b (1 / p₀) h 999999 40 d) :
    A + 1 ≤ d := by
  cases d with
  | zero => exact False.elim (by have := hw.1; omega)
  | succ m =>
    have hp' : (2 : ℝ) ≤ p₀ := by exact_mod_cast hp
    by_contra! ha
    apply hbad ⟨m,by omega⟩
    exact hw.necessary (by positivity) (one_div_le_one_div_of_le (by norm_num) hp')
      hh hh1 (by decide) hv hu (by simpa using he)

example (hh : 0 ≤ h) (hh1 : h ≤ 1) (hw : Attainable b (1 / 1000) h 999999 40 d) :
    15 ≤ d ∧ 841 ≤ positions d := by
  have hd := rule_out (A := 14) (v := 1500) (by decide) (by decide) (by decide)
    (by norm_num) (by decide +kernel) hh hh1 hw
  exact ⟨hd,positions_mono hd⟩

example (hh : 0 ≤ h) (hh1 : h ≤ 1) (hw : Attainable b (1 / 5000) h 999999 40 d) :
    11 ≤ d :=
  rule_out (v := 7500) (by decide) (by decide) (by decide) (by norm_num) (by decide +kernel)
    hh hh1 hw

example (hh : 0 ≤ h) (hh1 : h ≤ 1) (hw : Attainable b (1 / 10000) h 999999 40 d) :
    11 ≤ d :=
  rule_out (v := 15000) (by decide) (by decide) (by decide) (by norm_num) (by decide +kernel)
    hh hh1 hw

private theorem eightStep_min (hw : Attainable b (1 / 100000) (1 / 100000) 999999 40 d) :
    9 ≤ d := by
  have hbad : ∀ m : Fin 8, ¬ Necessary 1 150000 (4 * 1000000 * (m.val + 1)) 40 m.val := by
    decide +kernel
  cases d with
  | zero => exact False.elim (by have := hw.1; omega)
  | succ m =>
    by_contra! ha
    exact hbad ⟨m,by omega⟩
      (hw.eightStep_necessary (by norm_num) (by norm_num) (by decide)
        (by decide) (by decide) (by norm_num))

private theorem thirteen (b : CheckBasis) (hh : 0 ≤ h) (hhp : h ≤ 1 / 100000) :
    Attainable b (1 / 100000) h 999999 40 13 := by
  refine ⟨by decide,blossomDecoder b 12 999999,?_⟩
  exact (unit_tvDist_interpolate (P := 1 / 97000) (t := 34)
    (by norm_num) hh hhp (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide)).trans (by norm_num)

example (b : CheckBasis) :
    let d := optimalDistance b (1 / 100000) (1 / 100000) 999999 40
    9 ≤ d ∧ d ≤ 13 ∧ 289 ≤ positions d ∧ positions d ≤ 625 := by
  have hw := thirteen b (by norm_num) le_rfl
  have hmin := eightStep_min hw.optimal.1
  exact ⟨hmin,hw.optimal.2,positions_mono hmin,positions_mono hw.optimal.2⟩

example (b : CheckBasis) (hh : 0 ≤ h) (hhp : h ≤ 1 / 1000000000) :
    let d := optimalDistance b (1 / 1000000000) h 999999 40
    Attainable b (1 / 1000000000) h 999999 40 d ∧ d = 5 ∧ positions d = 81 := by
  have hw : Attainable b (1 / 1000000000) h 999999 40 5 := by
    refine ⟨by decide,blossomDecoder b 4 999999,?_⟩
    exact (unit_tvDist_interpolate (P := 1 / 23000) (t := 15)
      (by norm_num) hh hhp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide)).trans (by norm_num)
  have hlo := rule_out (A := 4) (v := 1500000000) (by decide) (by decide) (by decide)
    (by norm_num) (by decide +kernel) hh (by linarith) hw.optimal.1
  have he := Nat.le_antisymm hw.optimal.2 hlo
  exact ⟨hw.optimal.1,he,by rw [he]; decide⟩

example (b : CheckBasis) {p : ℝ} (hlo : 1 / 2 ^ 42 ≤ p) (hhi : p ≤ 1 / 2 ^ 41)
    (hh : 0 ≤ h) (hhp : h ≤ p) : optimalDistance b p h 999999 40 = 3 := by
  obtain ⟨_,hl,hu⟩ := optimalDistance_odd_bounds b (a := 30) (k := 40)
    (by decide) (by decide) hlo hhi hh hhp 999999
  rw [show demandCeil 999999 40 = 60 by decide +kernel] at hl hu
  exact le_antisymm hu hl
