/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLiftLines

/-!
# Theorem 15.5 as a statistical distance with polylogarithmic overhead, for random outcomes

`FTQCLean.FT.Tower.CoherentCliffordLiftLines` proves Theorem 15.5 as a statistical distance for
every Clifford circuit under coherent non-Markovian noise (`QCoh.exists_level_statDist_le_clifford`)
as a threshold statement: some level reaches any accuracy. The overhead was stated together with
the distance only for deterministic answers (`QCoh.exists_level_polylog_statDist_det`). This file
states both together for every Clifford circuit, random outcomes included: the level that reaches
the accuracy is polylogarithmic in `T / δ`.

## Main statements

* `QCoh.exists_level_polylog_statDist_clifford` (**Theorem 15.5 with its overhead, as a
  statistical distance, for every Clifford circuit**): for every Clifford circuit acting on
  prepared qubits, every coherent amplitude `0 < q < 1 / 10484640` and every `0 < δ ≤ 1` there is
  a level `L` such that every isometric, bath-independent coherent noise of amplitude `q` on the
  level-`L` circuit gives an outcome distribution within statistical distance `5 δ` of the ideal
  one, and the level-`L` circuit has at most `450 x ^ (log₂ 450) T` locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5: "the overhead is polylogarithmic in `T / ε`", eqs.
(15.97)-(15.104)).
-/

open Finset

namespace QCoh

open CSSTower HTower STower

/-- **Theorem 15.5 with its overhead, as a statistical distance, for every Clifford circuit**
(Gottesman, Theorem 15.5: "the overhead is polylogarithmic in `T / ε`"), random outcomes included.
For a Clifford circuit `C` of `T` locations acting on prepared qubits, every coherent amplitude
`0 < q < 1 / 10484640` and every accuracy `0 < δ ≤ 1`, there is a level `L` such that every
isometric coherent non-Markovian noise of amplitude `q` with outcome-independent ideal bath
dynamics, from a normalized bath state, gives an outcome distribution of the level-`L` circuit
within statistical distance `5 δ` of the ideal one, and the level-`L` circuit has at most
`450 x ^ (log₂ 450) T` locations, `x = max 1 (log (e T / (c δ)) / log (1 / (c q)))`,
`c = 10484640`. -/
theorem exists_level_polylog_statDist_clifford {Out : Type} [Fintype Out] [DecidableEq Out]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (N : QNoise (towerS C L) H q), N.IsIsometric → N.BathIndep → ∀ h₀ : H,
        ‖h₀‖ = 1 →
        totalVariationDistance (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀)))
            (C.bornLaw 0) ≤
          5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  set x := max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
    Real.log (1 / (10484640 * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  refine ⟨⌈Real.logb 2 x⌉₊, fun N hN hB h₀ hn₀ => ?_, ?_⟩
  · have hth : q ≤ thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hq1.le
    have h := statDist_tower_le_of_liftStab C hC
      (fun k => liftStab_of_liftSymp _ (liftSymp_towerS C hC k)) _ hq.le
      (small_cohS hq.le hq1.le) hth N hN hB h₀ hn₀
    have he := polylog_level_le (Fintype.card C.L) hq hq1 hδ hδ1
    set e := (1 + NonMarkovianLevel.towerRate cohS 1 q ⌈Real.logb 2 x⌉₊) ^
      Fintype.card C.L - 1 with he_def
    have he0 : 0 ≤ e := by
      have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq.le ⌈Real.logb 2 x⌉₊
      have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q ⌈Real.logb 2 x⌉₊) ^
          Fintype.card C.L := one_le_pow₀ (by linarith)
      simp only [e]
      linarith
    refine h.trans ?_
    nlinarith
  · have h1 : (Fintype.card (towerS C ⌈Real.logb 2 x⌉₊).L : ℝ) ≤
        ((450 ^ ⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) * Fintype.card C.L := by
      exact_mod_cast card_towerS_le C _
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 450) hx1
    push_cast
    exact h2

end QCoh
