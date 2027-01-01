/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.HamiltonianCollective
import FTQCLean.FT.Generic.Stabilizer.PrepHam

/-!
# The threshold theorem for environments that couple to several qubits at once

Gottesman, Section 15.8.5: Theorem 15.5 extends to environments that interact with several
computational qubits at once, if the strength of the interactions decays fast enough with the
distance between the qubits, as in Section 15.8.1. This file proves the extension for the
simulations of quantum circuits by the concatenation of any stabilizer code with a logical qubit and
distance at least `3`, with the preparation of the qubits by noisy gadgets.

The bound uses the total strength `Λ` of the coupling terms that act on one physical qubit in one
time step. For terms that act on at most `m` qubits the condition is `2 Λ ≤ p₀ ^ m`, where `p₀` is
the threshold `StabKit.towThreshold` of Theorem 15.5: a term that acts on `m` qubits can make `m`
locations faulty at once. For pairs of qubits with the strength `λ₀ d ^ (-α)` at the distance `d`,
in an arrangement in `D` dimensions, the total strength at a qubit is bounded under the condition
`D < α` of Section 15.8.1, and the threshold for `λ₀` does not depend on the size of the circuit.

A term acts on a qubit through the location of the time step on this qubit. The simulations have a
wait location on every idle qubit (`StabKit.prep_inTimeSteps`).

## Main definitions

* `StabKit.powerLawThreshold`: the threshold for the strength of couplings that decay with a power
  of the distance.

## Main statements

* `StabKit.threshold_collective_prep_gateSet`: **the threshold theorem for environments that couple
  to at most `m` qubits at once**, for all quantum circuits.
* `StabKit.threshold_powerLaw_prep_gateSet`: **the threshold theorem for environments that couple
  pairs of qubits at any distance**, with a strength that decays as a power of the distance.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 15.5, Sections 13.3-13.5, 15.8.1, 15.8.3 and 15.8.5.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open HilbertStrip CMCircuit Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh
  CoherentTower NonMarkovianModel Compile DistillTower CDist HamNoise PowerLawThreshold

universe w

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ]

omit [DecidableEq ι] in
/-- The threshold is at most `1`. -/
theorem towThreshold_le_one (hk : 0 < S.numLogical) (t : ℕ) : towThreshold S t ≤ 1 := by
  have h1 := one_le_size S t
  have h2 := one_le_growth hk
  unfold towThreshold seqThreshold
  rw [div_le_one (by positivity)]
  have h3 : (1 : ℝ) ≤ (4 * (6 * wL S t) * S.numLogical ^ 2) ^ (t + 1) :=
    one_le_pow₀ (by nlinarith)
  linarith

/-- **The threshold for the strength of couplings of pairs of qubits that decay with the distance**
(Sections 15.8.1 and 15.8.5): the strength `λ₀` for which the total strength at a qubit is at most
half the square of the threshold of Theorem 15.5, for the exponent `α` in an arrangement with at
most `c r ^ (D - 1)` qubits at the distance `r` from any qubit. It is used for `D < α`, when the sum
converges. -/
noncomputable def powerLawThreshold (S : StabCode ι) (t : ℕ) (c α D : ℝ) : ℝ :=
  towThreshold S t ^ 2 / (4 * (1 + c * ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α)))

omit [DecidableEq ι] in
/-- **The threshold is positive.** -/
theorem powerLawThreshold_pos (hk : 0 < S.numLogical) (t : ℕ) {c : ℝ} (hc : 0 ≤ c) (α D : ℝ) :
    0 < powerLawThreshold S t c α D := by
  have h1 := towThreshold_pos hk t
  have h2 : 0 ≤ ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α) :=
    tsum_nonneg fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _
  unfold powerLawThreshold
  positivity

/-- **The threshold theorem for environments that couple to several qubits at once** (Gottesman,
Section 15.8.5, with Theorem 15.5, Sections 13.3-13.5 and 15.1.1 and Theorem 15.1). Let `S` be a
stabilizer code with a logical qubit and distance at least `2 t + 1`, `t ≥ 1`, and let
`2 Λ ≤ StabKit.towThreshold S t ^ m`. For every finite family of unitary gates, every circuit `c` of
gates of the family and every `ε > 0` there are a word over `H`, `T`, `T†` and `CNOT`, a number of
rounds of distillation and a number of levels from which on, for every placement of the qubits of
the program in which the raw magic states are alone in their blocks, the outcome distribution of the
simulation of the program of the word is within `ε` of the measurement distribution of `c` on
`|0…0⟩`, for every environment whose coupling terms act on at most `m` physical qubits at once, with
the total strength at most `Λ` at every qubit in every time step, and from every mixed state of the
physical qubits and the bath (`Kit.KSpec.CollectiveClose`). All gadgets are subject to the noise. -/
theorem threshold_collective_prep_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {m : ℕ} (hm0 : 0 < m) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hle : 2 * Λ ≤ towThreshold S t ^ m)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
        (levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).CollectiveClose.{w}
          (prepCut hk t gl r L e) m Λ (gateSetLaw U c) ε := by
  have h0 := (towThreshold_pos hk t).le
  obtain ⟨gl, r, L₀, h⟩ := threshold_prep_gateSet.{w} hk hd ht h0 le_rfl U c hε
  exact ⟨gl, r, L₀, fun L hL V _ _ e he => (h L hL V e he).collectiveClose
    (prepCut_le hk t gl r L e) hm0 (N := 2)
    (fun i => ((card_map _).trans (card_fin _)).trans_le (ar_le_two _)) hΛ0 h0
    (towThreshold_le_one hk t) (by exact_mod_cast hle)⟩

/-- **The threshold theorem for environments that couple pairs of qubits at any distance**
(Gottesman, Section 15.8.5, with Theorem 15.5 and Section 15.8.1): under the hypotheses of
`StabKit.threshold_collective_prep_gateSet` on the code and the circuit, let the physical qubits be
arranged with at most `c r ^ (D - 1)` qubits at the distance `r` from any qubit, `D < α`, and let
the coupling terms act on pairs of qubits at the distance `d` with a strength at most `λ₀ d ^ (-α)`,
where `λ₀ ≤ StabKit.powerLawThreshold S t c α D`. Then the outcome distribution of the simulation is
within `ε` of the measurement distribution of the circuit on `|0…0⟩` (`Kit.KSpec.PowerLawClose`).
The threshold for `λ₀` does not depend on the circuit, on `ε`, or on the number of physical
qubits. -/
theorem threshold_powerLaw_prep_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {lam₀ cD α D : ℝ} (hD : D < α) (hcD : 0 ≤ cD) (hlam₀ : 0 ≤ lam₀)
    (hle : lam₀ ≤ powerLawThreshold S t cD α D)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
        (levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).PowerLawClose.{w}
          (prepCut hk t gl r L e) lam₀ cD α D (gateSetLaw U c) ε := by
  have h2 : 0 ≤ ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α) :=
    tsum_nonneg fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _
  have h3 := (le_div_iff₀ (by positivity)).1 hle
  obtain ⟨gl, r, L₀, h⟩ := threshold_collective_prep_gateSet.{w} hk hd ht (m := 2) two_pos
    (mul_nonneg zero_le_two (powerLawSum_nonneg hlam₀ hcD (α := α) (D := D)))
    (by unfold powerLawSum; linarith) U c hε
  exact ⟨gl, r, L₀, fun L hL V _ _ e he => (h L hL V e he).powerLawClose hD hcD hlam₀⟩

end StabKit

end HilbertMB
