/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.Price
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sharp constants for the two deadline-constrained minima

Subtract the fractional price of the cut from the normalized
optimum. The errors vanish uniformly when the column allowance
and rounding cost are both small on the scale of the block.
-/

open Filter Topology

noncomputable section

namespace PauliReadout.Latin

/-- Unrounded control density times the effective number of full
ticks. This form also works for growing deadlines. -/
def load (a v : ℕ) : ℝ := ((v : ℝ) - 1) * a / v

variable {n r a v d T A E w : ℕ}

theorem Trade.control_error (h : Trade n r a v d T A E w)
    (hn : 0 < n) (hv : 0 < v) (hd : 2 ≤ d) :
    let b := leastControls n (n - r) T;
    -(E : ℝ) / n ≤ ((d : ℝ) - 1) * b / n - load a v ∧
      ((d : ℝ) - 1) * b / n - load a v ≤ ((d : ℝ) - 1) * r * w / n := by
  let b := leastControls n (n - r) T
  have hl : ((v : ℝ) - 1) * a * n ≤ ((d : ℝ) - 1) * v * b + v * (E : ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hv, ← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast h.controls.1
  have hu : ((d : ℝ) - 1) * v * b ≤
      ((v : ℝ) - 1) * a * n + ((d : ℝ) - 1) * v * r * (w : ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hv, ← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast h.controls.2
  unfold b at hl hu
  dsimp [load]
  constructor <;> field_simp <;> linarith

theorem Trade.gate_error (h : Trade n r a v d T A E w)
    (hn : 0 < n) (hv : 0 < v) (hd : 2 ≤ d) :
    let g := leastGatesAt n (n - r) T;
    -((r : ℝ) + 2 * E) / n ≤ (g : ℝ) / n - (a + load a v / (d - 1 : ℝ)) ∧
      (g : ℝ) / n - (a + load a v / (d - 1 : ℝ)) ≤ (r : ℝ) * w / n := by
  let g := leastGatesAt n (n - r) T
  have hl : (((v : ℝ) - 1) * a + ((d : ℝ) - 1) * v * a) * n ≤
      ((d : ℝ) - 1) * v * g + (((d : ℝ) - 1) * v * r + d * (v : ℝ) * E) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hv, ← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast h.gates.1
  have hu : ((d : ℝ) - 1) * v * g ≤
      (((v : ℝ) - 1) * a + ((d : ℝ) - 1) * v * a) * n +
        ((d : ℝ) - 1) * v * r * (w : ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hv, ← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast h.gates.2
  unfold g at hl hu
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd'' : 0 < (d : ℝ) - 1 := by linarith
  dsimp [load]
  constructor <;> field_simp <;>
    linarith [mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (v : ℝ) * E)]

/-- A uniform scaling theorem. The parameters, including the
data degree, the deadline and the number of checks, can all vary
with the sequence. Both minima are taken over all direct plans. -/
theorem trade_limits {n r a v d T A E w : ℕ → ℕ}
    (ht : ∀ᶠ i in atTop, Trade (n i) (r i) (a i) (v i) (d i) (T i) (A i) (E i) (w i) ∧
      0 < n i ∧ 0 < v i ∧ 2 ≤ d i ∧ 1 ≤ w i)
    (he : Tendsto (fun i => (E i : ℝ) / n i) atTop (𝓝 0))
    (hw : Tendsto (fun i => (d i : ℝ) * r i * w i / n i) atTop (𝓝 0)) :
    Tendsto (fun i => ((d i : ℝ) - 1) * leastControls (n i) (n i - r i) (T i) / n i -
      load (a i) (v i)) atTop (𝓝 0) ∧
    Tendsto (fun i => (leastGatesAt (n i) (n i - r i) (T i) : ℝ) / n i -
      (a i + load (a i) (v i) / (d i - 1 : ℝ))) atTop (𝓝 0) := by
  have hl := (hw.add (he.const_mul 2)).neg
  simp only [mul_zero, add_zero, neg_zero] at hl
  have hv := he.neg
  rw [neg_zero] at hv
  constructor
  · refine hv.squeeze' hw ?_ ?_
    · filter_upwards [ht] with i hi
      rw [← neg_div]
      exact (hi.1.control_error hi.2.1 hi.2.2.1 hi.2.2.2.1).1
    filter_upwards [ht] with i hi
    exact (hi.1.control_error hi.2.1 hi.2.2.1 hi.2.2.2.1).2.trans (by gcongr; linarith)
  refine hl.squeeze' hw ?_ ?_
  · filter_upwards [ht] with i hi
    obtain ⟨h, hn, hv, hd, hh⟩ := hi
    refine le_trans ?_ (h.gate_error hn hv hd).1
    have hr : (r i : ℝ) ≤ (d i : ℝ) * r i * w i := by
      exact_mod_cast (Nat.le_mul_of_pos_left (r i) (by omega : 0 < d i)).trans
        (Nat.le_mul_of_pos_right _ hh)
    rw [← mul_div_assoc, ← add_div, ← neg_div]
    gcongr
  filter_upwards [ht] with i hi
  obtain ⟨h, hn, hv, hd, hh⟩ := hi
  exact (h.gate_error hn hv hd).2.trans (by
    have hr : (r i : ℝ) ≤ (d i : ℝ) * r i :=
      by exact_mod_cast Nat.le_mul_of_pos_left (r i) (by omega : 0 < d i)
    gcongr)

end PauliReadout.Latin
