/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.GatePulses
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.PowerLawMemory

/-!
# The local memory with noise during gates of finite duration

In `PowerLawMemory.lean` all operations are instantaneous, between the noise periods. Here the four
layers of `CNOT` gates have a finite duration. In each of these four periods the Hamiltonian is

`∑ s, G s t ⊗ 1 + 1 ⊗ HB t + ∑ s s', H s s' t`,

where `G s t` is the Hamiltonian of the gate `s` on its two qubits (`GatePulses`), and `H s s' t` is
the noise, on the qubits of the locations `s` and `s'` and on one common environment.

* `gateState`: the state of the data qubits after the circuit and the correction.
* `gate_pair_memory`: **the translation-invariant local memory for the toric code works for this
  noise**, with the bound and the condition of `pair_memory`. The Hamiltonians of the gates are
  arbitrary, if they make the ideal `CNOT` gates without noise, and their size is not bounded.
* `gate_power_law_memory`: the case of a power law with an exponent larger than `2`.

Hamiltonians for the gates exist, for example `cnotPulses`.

## Proof

The evolution of a layer is the ideal layer, followed by an operator with locally bounded amplitudes
(`PeriodEvents.amplitudes_gates`). So the circuit is one with instantaneous gates and noise periods,
and `period_memory` applies.

## Comparison

That noise acts during the gates is part of the model of P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, and of D. Aharonov, A. Kitaev and J. Preskill, arXiv:quant-ph/0510231, for
concatenated codes. We found no earlier proof for a topological code; our search was short.

## Limits

* Only the gates have a finite duration. Preparations and readouts are ideal and instantaneous, with
  a noise period after the preparations, before the readouts, and at the end of the round.
* Only locations of the same period interact directly. In a layer of gates every location is one
  gate, and the noise acts on the qubits of one or two gates.
* The environment has a finite dimension, the interactions with it are bounded, and the Hamiltonians
  are continuous in every period.
* The input is a pure state of the code, without errors and without correlation with the
  environment. The last syndrome measurement and the decoder have no faults, and the environment
  does not act on the records.
* The bound for the noise is very small, and it is not optimized.
-/

open Finset Matrix BathFamilies PeriodAmplitudes PeriodHamiltonian PeriodEvents NonMarkovianModel
open scoped Kronecker Matrix.Norms.L2Operator

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot dataOperator matchK prepK readK recordEquiv)

variable {L T : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-! ### The circuit -/

/-- The operators of a round. `V 0` is the noise after the preparations, `V 1, …, V 4` are the
layers of gates with their noise, `V 5` is the noise before the readout, and `D` is the noise of the
data qubits at the end. -/
noncomputable def gateRound (V : ℕ → Matrix (Bits L × E) (Bits L × E) ℂ)
    (D : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ) (r : Anc L → F2) :
    Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ :=
  D * (onSystem E (readK r) * (V 5 * (V 4 * (V 3 * (V 2 * (V 1 * (V 0 *
    onSystem E (prepK L))))))))

/-- **The circuit** in all rounds, with a perfect syndrome measurement at the end. -/
noncomputable def gateMemory : ∀ {T : ℕ}, (Fin T → ℕ → Matrix (Bits L × E) (Bits L × E) ℂ) →
    (Fin T → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ) →
    (Fin (T + 1) → Anc L → F2) → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ
  | 0, _, _, rs => onSystem E (dataOperator ((recordEquiv L).symm (rs 0)))
  | _ + 1, V, D, rs => gateMemory (fun t => V t.succ) (fun t => D t.succ) (fun t => rs t.succ) *
      gateRound (V 0) (D 0) (rs 0)

/-- The operator for the records `rs`: the circuit and the correction. -/
noncomputable def gateKraus [NeZero L] {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (V : Fin T → ℕ → Matrix (Bits L × E) (Bits L × E) ℂ)
    (D : Fin T → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ)
    (rs : Fin (T + 1) → Anc L → F2) :
    Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ :=
  onSystem E (Pauli.toMatrix (correction M ℓ T (List.ofFn rs))) * gateMemory V D rs

/-- **The state of the data qubits** after the circuit and the correction, if the environment starts
in the state `e`. -/
noncomputable def gateState [NeZero L] {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (V : Fin T → ℕ → Matrix (Bits L × E) (Bits L × E) ℂ)
    (D : Fin T → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ)
    (ψ : (Toric.Edge L → F2) → ℂ) (e : E → ℂ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ∑ q : (Fin (T + 1) → Anc L → F2) × E,
    vecMulVec (fun x => (gateKraus M ℓ V D q.1 *ᵥ withBath ψ e) (x, q.2))
      (star fun x => (gateKraus M ℓ V D q.1 *ᵥ withBath ψ e) (x, q.2))

/-- The operators `V` are the operators `U` after the ideal gates. -/
structure IsAfterGates (V U : ℕ → Matrix (Bits L × E) (Bits L × E) ℂ) : Prop where
  prep : V 0 = U 0
  gate : ∀ d, V (layerOf d + 1) = U (layerOf d + 1) * onSystem E (matchK L d)
  read : V 5 = U 5

theorem gateRound_eq {V U : ℕ → Matrix (Bits L × E) (Bits L × E) ℂ} (h : IsAfterGates V U)
    (D : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ) (r : Anc L → F2) :
    gateRound V D r = periodRound U D r := by
  have h1 : V 1 = _ := h.gate .east
  have h2 : V 2 = _ := h.gate .north
  have h3 : V 3 = _ := h.gate .south
  have h4 : V 4 = _ := h.gate .west
  unfold gateRound periodRound
  rw [h.prep, h.read, h1, h2, h3, h4]
  simp only [Matrix.mul_assoc]
  rfl

theorem gateMemory_eq : ∀ {T : ℕ} {V U : Fin T → ℕ → Matrix (Bits L × E) (Bits L × E) ℂ}
    (_ : ∀ t, IsAfterGates (V t) (U t))
    (D : Fin T → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ)
    (rs : Fin (T + 1) → Anc L → F2), gateMemory V D rs = periodMemory U D rs
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, h, D, rs => by
      rw [gateMemory, periodMemory, gateRound_eq (h 0), gateMemory_eq fun t => h t.succ]

theorem gateState_eq [NeZero L] {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    {V U : Fin T → ℕ → Matrix (Bits L × E) (Bits L × E) ℂ} (h : ∀ t, IsAfterGates (V t) (U t))
    (D : Fin T → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ)
    (ψ : (Toric.Edge L → F2) → ℂ) (e : E → ℂ) :
    gateState M ℓ V D ψ e = periodState M ℓ U D ψ e := by
  simp only [gateState, periodState, gateKraus, periodKraus, gateMemory_eq h]

/-! ### The evolution of gates and noise -/

namespace PairHamiltonian

variable {g : Slot L → Slot L → ℝ} (H : PairHamiltonian L E g) (P : GatePulses L)

/-- **The evolution in the period `k < 6`** with the Hamiltonians of the gates and the noise. In the
periods `0` and `5` there are no gates. -/
noncomputable def V (k : ℕ) : Matrix (Bits L × E) (Bits L × E) ℂ :=
  timeOrderedExp (fun t => gateHamiltonian E (stepSet L k) P.term t +
    pairHamiltonian _ (stepSet L k) (H.HB k) H.H t) 1

variable [NeZero L] [Nonempty E]

/-- The evolution is an ideal circuit with noise periods, which have locally bounded amplitudes. -/
theorem exists_periodNoise_gates (hg : ∀ s s', 0 ≤ g s s') {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hsum : ∀ l, ∑ s, (g l s + g s l) ≤ ρ ^ 2) :
    ∃ N : PeriodNoise L E ρ, IsAfterGates (H.V P) N.U ∧ N.D = H.D := by
  classical
  have hs : ∀ k l, ∑ s ∈ stepSet L k, (g l s + g s l) ≤ ρ ^ 2 := fun k l =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ =>
      add_nonneg (hg _ _) (hg _ _)).trans (hsum l)
  let C : ℕ → Matrix (Bits L × E) (Bits L × E) ℂ := fun k =>
    timeOrderedExp (gateHamiltonian E (stepSet L k) P.term) 1
  have h1 : ∀ k, ∃ K : Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ, k < 6 →
      Amplitudes (R := Unit) (stepSet L k) ρ (fun Φ _ => K Φ) (fun _ => H.V P k * star (C k))
        fun _ => layerOp k := by
    intro k
    by_cases hk : k < 6
    · obtain ⟨K, hK⟩ := amplitudes_pairs_gates (q := fun s => stepOf s = k) (ls := slots L)
        isLabelling_wirePauli slots_nodup (stepSet_nonempty hk.le) (H.period k hk) hρ0 hρ1 (hs k)
        (P.isGatePeriod k)
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose K hK using h1
  obtain ⟨K', hK'⟩ := amplitudes_pairs (q := fun s => stepOf s = 6) (ls := slots L)
    isLabelling_slotData slots_nodup (stepSet_nonempty le_rfl) H.period_data hρ0 hρ1 (hs 6)
  refine ⟨⟨fun k => H.V P k * star (C k), H.D, K, K', hK, hK'⟩, ⟨?_, fun d => ?_, ?_⟩, rfl⟩
  · have h : C 0 = 1 := P.timeOrderedExp_noGate (.inl rfl)
    change _ = _ * star (C 0)
    rw [h, star_one, mul_one]
  · have h : C (layerOf d + 1) = onSystem E (matchK L d) := P.timeOrderedExp_layer d
    have h2 : star (onSystem E (matchK L d)) * onSystem E (matchK L d) = 1 := by
      rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, isometry_matchK,
        conjTranspose_one, Matrix.one_mul, one_kronecker_one]
    change _ = _ * star (C _) * _
    rw [h, mul_assoc, h2, mul_one]
  · have h : C 5 = 1 := P.timeOrderedExp_noGate (.inr rfl)
    change _ = _ * star (C 5)
    rw [h, star_one, mul_one]

end PairHamiltonian

/-! ### The memory -/

/-- **A translation-invariant local memory for the toric code with noise during gates of finite
duration.** The machine and the bound are those of `pair_memory`. In each of the four layers of
gates, qubits and one environment `E` of any finite dimension evolve for the time `1` with
`∑ s, G s t ⊗ 1 + 1 ⊗ HB t + ∑ s s', H s s' t`. The `G s t` are Hamiltonians of the gates, of any
size, which without noise make the ideal `CNOT` gates; they may be different in every round. The
noise `H s s' t` acts on the qubits of the gates `s` and `s'` and on the environment. The other
three noise periods of a round are those of `pair_memory`. The norms of all noise terms at one
location have a sum of at most `exp(-2A)`, `A ≥ 578`. Preparations and readouts are ideal and
instantaneous. -/
theorem gate_pair_memory [NeZero L] (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 578 ≤ A → ∀ g : Slot L → Slot L → ℝ, (∀ s s', 0 ≤ g s s') →
        (∀ l, ∑ s, (g l s + g s l) ≤ Real.exp (-(2 * A))) →
        ∀ (E : Type) [Fintype E] [DecidableEq E] (H : Fin T → PairHamiltonian L E g)
          (P : Fin T → GatePulses L),
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
        ∀ e : E → ℂ, star e ⬝ᵥ e = 1 →
          traceDistance (vecMulVec ψ (star ψ))
            (gateState M ℓ (fun t => (H t).V (P t)) (fun t => (H t).D) ψ e) ≤
              192 * (T * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 8))) := by
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := period_memory hL
  refine ⟨B, hB, M, ℓ, h1, h2, fun T A hA g hg hsum E _ _ H P ψ hψ hψ1 e he => ?_⟩
  have : Nonempty E := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simp [dotProduct] at he
  have hρ : Real.exp (-A) ^ 2 = Real.exp (-(2 * A)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  choose N hU hD using fun t => (H t).exists_periodNoise_gates (P t) hg (Real.exp_nonneg (-A))
    (Real.exp_le_one_iff.2 (by linarith)) (by simpa only [hρ] using hsum)
  have hD' : (fun t => (H t).D) = fun t => (N t).D := funext fun t => (hD t).symm
  rw [gateState_eq M ℓ hU, hD']
  exact h3 T A hA E N ψ hψ hψ1 e he

/-- **Long-range noise during gates of finite duration.** The setting is that of `gate_pair_memory`,
and the noise term of two locations `s` and `s'` has norm at most `lam (1 + d(s, s'))^(-α)`, where
`d` is the distance on the torus. The bound holds for every `α > 2` and `512 lam Z(α) ≤ exp(-2A)`,
`A ≥ 578`, where `Z(α) = ∑ r ≥ 0, (r + 1)^(1 - α)` does not depend on `L`. -/
theorem gate_power_law_memory [NeZero L] (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 578 ≤ A → ∀ α lam : ℝ, 2 < α → 0 ≤ lam →
        512 * lam * shellSum α ≤ Real.exp (-(2 * A)) →
        ∀ (E : Type) [Fintype E] [DecidableEq E]
          (H : Fin T → PairHamiltonian L E fun s s' => lam * (1 + (siteDist s s' : ℝ)) ^ (-α))
          (P : Fin T → GatePulses L),
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
        ∀ e : E → ℂ, star e ⬝ᵥ e = 1 →
          traceDistance (vecMulVec ψ (star ψ))
            (gateState M ℓ (fun t => (H t).V (P t)) (fun t => (H t).D) ψ e) ≤
              192 * (T * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 8))) := by
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := gate_pair_memory hL
  refine ⟨B, hB, M, ℓ, h1, h2, fun T A hA α lam hα hlam hle E _ _ H => ?_⟩
  exact h3 T A hA _ (fun s s' => mul_nonneg hlam (Real.rpow_nonneg (by positivity) _))
    (fun l => (sum_pair_powerLaw_le hα hlam l).trans hle) E H

end LocalDecoder.Sweep.Circuit
