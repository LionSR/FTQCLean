/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.PeriodHamiltonian
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.PeriodMemory

/-!
# The local memory with Hamiltonian noise

In every noise period of the syndrome extraction (`PeriodMemory.lean`) the qubits and one common
environment evolve with a time-dependent Hamiltonian `1 ⊗ HB t + ∑ s, H s t`. The term `H s t` acts
on the qubits of the location `s` and on the environment. All terms of a period act at the same
time.

* `RoundHamiltonian`: the Hamiltonians of the seven periods of a round.
* `hamiltonian_memory`: **the translation-invariant local memory for the toric code works for this
  noise**, if all terms `H s t` have norm at most `exp(-A)`, `A ≥ 578`, where the length of a period
  is the unit of time. The Hamiltonian of the environment is arbitrary, and the bound does not
  depend on the environment.

## Comparison

This is the local non-Markovian noise of P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, who prove a threshold for concatenated codes; see also B. Terhal and
G. Burkard, arXiv:quant-ph/0402104, for environments that are local. For local decoders of the toric
code S. Balasubramanian, M. Davydova and E. Lake, arXiv:2412.19803, say after Definition A.11
without a proof that such noise can be treated.

## Limits

* The ideal operations (preparations, gates, readouts) are instantaneous, between the noise periods.
  Noise during gates of finite duration is not treated.
* The environment has a finite dimension, and the Hamiltonians are continuous in every period.
* Every term acts on the qubits of one location. There is no direct interaction of distant qubits as
  in D. Aharonov, A. Kitaev and J. Preskill, arXiv:quant-ph/0510231.
* The input is a pure state of the code, without errors and without correlation with the
  environment. The last syndrome measurement and the decoder have no faults, and the environment
  does not act on the records.
-/

open Finset Matrix PeriodAmplitudes PeriodHamiltonian NonMarkovianModel
open scoped Kronecker Matrix.Norms.L2Operator

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot Wire dataPauli)

variable {L T : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The Pauli operators of a location, on the data qubits. -/
def slotData (s : Slot L) (a : Label) : Pauli (Toric.Edge L) := dataPauli (wirePauli s a)

theorem isLabelling_wirePauli : IsLabelling (wirePauli (L := L)) where
  zero s := by
    cases s <;> refine GenPauli.ext ?_ ?_ rfl <;> funext w <;>
      rcases w with (v | v) | e <;> simp [wirePauli, flipPauli]
  add s a b := by
    funext w
    rcases w with w | w
    · change (wirePauli s (a + b)).x w = (wirePauli s a).x w + (wirePauli s b).x w
      cases s <;> rcases w with (v | v) | e <;>
        simp [wirePauli, flipPauli, Pi.single_add]
      all_goals simp [Pi.single_apply]
    · change (wirePauli s (a + b)).z w = (wirePauli s a).z w + (wirePauli s b).z w
      cases s <;> rcases w with (v | v) | e <;>
        simp [wirePauli, flipPauli, Pi.single_add]
      all_goals simp [Pi.single_apply]

theorem isLabelling_slotData : IsLabelling (slotData (L := L)) where
  zero s := by
    unfold slotData
    rw [isLabelling_wirePauli.zero]
    rfl
  add s a b := by
    have h := isLabelling_wirePauli.add s a b
    funext w
    rcases w with e | e
    · exact congrFun h (.inl (.inr e))
    · exact congrFun h (.inr (.inr e))

/-- **The Hamiltonians of a round.** `HB k t` is the Hamiltonian of the environment in the period
`k`, and `∑ a, P a ⊗ h s t a` is the term of the location `s`, which acts in the period
`stepOf s`. The terms have norm at most `η`. -/
structure RoundHamiltonian (L : ℕ) (E : Type) [Fintype E] [DecidableEq E] (η : ℝ) where
  /-- the Hamiltonians of the environment -/
  HB : ℕ → ℝ → Matrix E E ℂ
  /-- the coefficients of the interactions of the locations -/
  h : Slot L → ℝ → Label → Matrix E E ℂ
  period : ∀ k < 6, IsPeriod wirePauli (stepSet L k) (HB k) h η
  period_data : IsPeriod slotData (stepSet L 6) (HB 6) h η

namespace RoundHamiltonian

variable {η : ℝ} (H : RoundHamiltonian L E η)

/-- The evolution in the period `k < 6`: the time-ordered exponential of the Hamiltonian. -/
noncomputable def U (k : ℕ) : Matrix (Bits L × E) (Bits L × E) ℂ :=
  timeOrderedExp (hamiltonian wirePauli (stepSet L k) (H.HB k) H.h) 1

/-- The evolution of data qubits and environment in the last period. -/
noncomputable def D : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ :=
  timeOrderedExp (hamiltonian slotData (stepSet L 6) (H.HB 6) H.h) 1

variable [NeZero L] [Nonempty E]

/-- The Hamiltonians give noise periods with locally bounded amplitudes. -/
theorem exists_periodNoise : ∃ N : PeriodNoise L E η, N.U = H.U ∧ N.D = H.D := by
  classical
  have : Nonempty (Slot L) := ⟨.finalIdle (.inl (0, 0))⟩
  have h1 : ∀ k, ∃ K : Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ, k < 6 →
      Amplitudes (R := Unit) (stepSet L k) η (fun Φ _ => K Φ) (fun _ => H.U k)
        fun _ => layerOp k := by
    intro k
    by_cases hk : k < 6
    · obtain ⟨K, hK⟩ := amplitudes_hamiltonian (q := fun s => stepOf s = k) (ls := slots L)
        isLabelling_wirePauli slots_nodup (H.period k hk)
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose K hK using h1
  obtain ⟨K', hK'⟩ := amplitudes_hamiltonian (q := fun s => stepOf s = 6) (ls := slots L)
    isLabelling_slotData slots_nodup H.period_data
  exact ⟨⟨H.U, H.D, K, K', hK, hK'⟩, rfl, rfl⟩

end RoundHamiltonian

/-- **A translation-invariant local memory for the toric code with Hamiltonian noise.** For every
`L ≥ 5000` there is one machine without positions and without a clock, with at most `2 (log₂ L)²`
bits for every site and latency at most `L`, such that for every number `T` of rounds the following
holds. In each of the seven noise periods of a round, qubits and one environment `E` of any finite
dimension evolve with `1 ⊗ HB t + ∑ s, H s t`. The environment is the same in all periods and
rounds, and `HB t` is arbitrary. The term `H s t` acts on the qubits of the location `s` and on the
environment, and has norm at most `exp(-A)`, `A ≥ 578`, where a period has the length `1`. All terms
are self-adjoint and continuous in time. Then the data qubits, corrected by two copies of the
machine, have trace distance at most `192 T L² exp(-A L^(1/7) / 8)` to the encoded pure state `ψ`,
for every initial state `e` of the environment. -/
theorem hamiltonian_memory [NeZero L] (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 578 ≤ A → ∀ (E : Type) [Fintype E] [DecidableEq E]
        (H : Fin T → RoundHamiltonian L E (Real.exp (-A))),
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
        ∀ e : E → ℂ, star e ⬝ᵥ e = 1 →
          traceDistance (vecMulVec ψ (star ψ))
            (periodState M ℓ (fun t => (H t).U) (fun t => (H t).D) ψ e) ≤
              192 * (T * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 8))) := by
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := period_memory hL
  refine ⟨B, hB, M, ℓ, h1, h2, fun T A hA E _ _ H ψ hψ hψ1 e he => ?_⟩
  have : Nonempty E := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simp [dotProduct] at he
  choose N hU hD using fun t => (H t).exists_periodNoise
  have h4 := h3 T A hA E N ψ hψ hψ1 e he
  simpa only [hU, hD] using h4

end LocalDecoder.Sweep.Circuit
