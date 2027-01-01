/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.BareExtraction.Reduction

/-! # One level of Steane concatenation against the bare circuit

The level-1 Steane simulation `allModel` of a schedule of H and CNOT gates, with faults at every
error-correction location, is compared with the unencoded two-qubit circuit `Bare.model`, whose
locations are the gates of the schedule. This file packages the explicit image of the noise from
`FTQCLean.FT.Threshold.Steane.BareExtraction.Reduction` as a level reduction in the sense of
`LevelReduces` (Gottesman, Theorem 10.4 and Theorem 14.6 of Section 14.6.2, one level of
concatenation):
adversarial local stochastic noise of rate `q` on the encoded circuit is simulated by adversarial
local stochastic noise of rate at most `138020805 q ^ 2` on the bare circuit, with the same
outcome distribution. The constant is the larger of the pair counts of the extended rectangles of
the two gate types (`Wiring.Ports.pairs`).

**Scope restriction:** the statement covers two logical qubits held in the two banks of a
`Resident` schedule, the gates H and CNOT only, Pauli faults with classical correlations at the
locations of the level-1 circuit, an ideal encoded input (`encodedInput`), and an ideal final
readout and decoding (`decodeZ`). Preparation, measurement and classically controlled locations of
the bare circuit, and the iteration of this reduction to higher levels, are not covered.

## Main statements

* `Steane713.Syndrome.Bare.one_level`: the level reduction with rate `138020805 q ^ 2`.
* `Steane713.Syndrome.Bare.statDist_out_ideal_le`: the encoded circuit under noise
  of rate at most `q` has outcome distribution within `n · 138020805 q ^ 2` of the ideal bare
  distribution in total variation distance, where `n` is the number of gates.
-/

open Finset ExRecWiring Steane713.Ancilla Steane713.Ancilla.FactoryHistory
open Steane713.Syndrome.Wiring Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.Bare

variable {E Ref : Type*} [DecidableEq E] [Fintype E] {n : ℕ} [Fintype Ref]
variable (s : Schedule E n) (l : Resident s) (z : Ref → Bits → ℂ)
  (hz : ∑ t, ∑ b, Complex.normSq (z t b) = 1)

/-- **One level of Steane concatenation** (Gottesman, Theorem 10.4 and Theorem 14.6 of Section
14.6.2, for one level): adversarial local stochastic noise of rate `q` on the level-1 Steane circuit
with faults at every location is simulated, with the same outcome distribution and the same hidden
variable, by adversarial local stochastic noise of rate at most `138020805 q ^ 2` on the bare
two-qubit circuit. -/
theorem one_level (I : Type*) [Fintype I] (q : ℝ) :
    LevelReduces I (allModel s l decodeZ (encodedInput z hz)) (model s l z hz) q
      (138020805 * q ^ 2) := by
  intro ν rates
  refine ⟨noise s l z hz ν, funext fun b => Finset.sum_congr rfl fun i _ =>
      congrArg (ν.w i * ·) (congrFun ((all_output s l decodeZ (encodedInput z hz)
        (ν.real i).property).trans (logical_born s l z hz _)).symm b),
    fun i => (noise_rate s l z hz ν rates i).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg q)
  cases s.ports i <;> norm_num [Ports.pairs]

/-- **Accuracy of one level of Steane concatenation** (Gottesman, Theorem 10.4, for one level):
under adversarial local stochastic noise of rate at most `q` on every location of the level-1
Steane circuit, the decoded outcome distribution is within `n · 138020805 q ^ 2` of the ideal
outcome distribution of the bare circuit of `n` gates, in total variation distance. -/
theorem statDist_out_ideal_le {I : Type*} [Fintype I]
    (ν : AdvNoise (allModel s l decodeZ (encodedInput z hz)) I) {q : ℝ}
    (rates : ∀ a, ν.rate a ≤ q) :
    statDist ν.out (model s l z hz).ideal ≤ n * (138020805 * q ^ 2) := by
  obtain ⟨ν', out, rate⟩ := one_level s l z hz I q ν rates
  rw [← out]
  simpa using ν'.statDist_out_ideal_le_card_mul rate

end Steane713.Syndrome.Bare
