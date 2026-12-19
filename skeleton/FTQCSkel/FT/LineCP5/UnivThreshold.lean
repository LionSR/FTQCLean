/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.UnivNoise
import FTQCSkel.FT.LineCP5.UnivPaths
import FTQCLean.FT.Tower.CoherentInputGram

/-!
# Universal circuits on a single line under coherent noise (Theorem 15.5, distance-5 code)

Gottesman, Section 15.2.2 (p. 284): a fault-tolerant quantum computer on a single line of
qubits, with a distance-5 code. This file proves the threshold of the universal `[[25, 1, 5]]`
line tower (`BS5Tower.ultower`: CSS gadgets on neighbours of the line, measurement and
preparation bases chosen by a classical controller on the decoded logical record, the
non-Clifford resources in an encoded input) for the noise of Theorem 15.5: coherent
non-Markovian noise with a shared bath and feed-forward (`BS5Tower.UNoise`). It is the form for
completely positive or coherent noise of `BS5Tower.uline_localize_toleratesRate`.

## Main statements

* `BS5Tower.recDistI_pos_of_pathOp_ne_zero` (**Lemma 14.5 in Hilbert space, the support form,
  on an input**).
* `BS5Tower.wrongRecU_le` (**Theorem 15.5 for universal circuits on a single line, the
  bound**): for amplitudes `q ≤ 10⁻⁶⁰` the logical records of ideal probability `0` have
  probability at most `((1 + q / 2 ^ m) ^ T - 1)²` at the level `m`.
* `BS5Tower.wrongProbU_le`, `BS5Tower.exists_level_wrongProbU`: the same for the outcomes, and
  the threshold.
* `BS5Tower.exists_level_statDistU_det`: a statistical distance for a deterministic outcome.
* `BS5Tower.exists_level_wrongProbU_loc`, `BS5Tower.exists_level_statDistU_loc_det`: every
  universal circuit, laid out on the line by SWAP gates.

## Restrictions

* The non-Clifford resources are a noiseless input encoded once more per level, a pure state.
* The statistical distance is proved for deterministic outcomes; the general statement is on
  impossible outcomes (the Gram form of Lemma 14.5 for `t = 2` is not available).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 15.8.3 (Theorem 15.5, Lemmas 15.6 and 15.7), Section 13.2.
-/

open Finset Matrix QCoh CoherentTower BS5Line CSSLine
open CSSTower (Circuit Op Fault)
open CSSInput (recDistI bornLawI rebase)

namespace BS5Tower

/-! ### Lemma 14.5 in Hilbert space on an input -/

section Support

variable {O : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

-- SKEL unit=g15.lu5_thm size=M route=QIn.mem_span_gensI_prod, exists_branch_of_mem_spanI
/-- **Lemma 14.5 in Hilbert space, the support form, on an input.** If the fault-path operator
of `Φ` of a coherent noise on a CSS circuit maps `|0⟩ ⊗ φ ⊗ h₀` to a vector with a nonzero
component at the register `s`, then the circuit with some Pauli fault pattern confined to `Φ`
gives the record read from `s` a positive Born probability on the input `|φ⟩⟨φ|`. -/
theorem recDistI_pos_of_pathOp_ne_zero (C : Circuit O) {q : ℝ} (N : QNoise (cssS C) H q)
    (Φ : Finset C.L) (φ : (C.Q → F2) → ℂ) (h₀ : H) (p : Cfg C.L C.Q)
    (hp : N.pathOp Φ (vec 0 φ h₀) p ≠ 0) :
    ∃ F : C.L → Fault, (∀ l, l ∉ Φ → F l = 0) ∧
      0 < recDistI C (vecMulVec φ (star φ)) F (regRec C.prog p.1) := by
  sorry

end Support

/-! ### The threshold -/

section Threshold

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

-- SKEL unit=g15.lu5_thm size=L route=as wrongProbQ_tower_le: pathOp_apply, support, recLaw_pos
/-- **Theorem 15.5 for universal circuits on a single line, the bound** (Gottesman,
Section 15.2.2 with Theorem 15.5). Let `A` be a universal circuit with `T` locations (a CSS
circuit with causal adaptive bases) whose `CNOT`s act on neighbours of a line, on the pure input
`ψ`, and let the level `m` of its `[[25, 1, 5]]` line tower undergo coherent non-Markovian noise
with a shared bath and feed-forward, of amplitude `q ≤ 10⁻⁶⁰` per location. From
`|0⟩ ⊗ enc_m ψ ⊗ h₀`, the final state gives a decoded logical record of ideal probability `0`
with probability at most `(((1 + q_m) ^ T - 1) ‖h₀‖) ^ 2`, `q_m = cohRate q m ≤ q / 2 ^ m`.
Nothing is assumed of the levels: a fault of a SWAP location is any operator on its two
qubits. -/
theorem wrongRecU_le (A : UCirc Out) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) (N : UNoise (ultower A e₀ m).lv H q) (h₀ : H) :
    ∑ p with A.recLaw ((ultower A e₀ m).lv.dec (regRec (ultower A e₀ m).lv.B.prog p.1)) = 0,
        ‖N.evolution (vec 0 (encU A e₀ m ψ) h₀) p‖ ^ 2 ≤
      (((1 + cohRate q m) ^ Fintype.card A.C.L - 1) * ‖h₀‖) ^ 2 := by
  sorry

variable [DecidableEq Out]

/-- **The outcome of a level**: the readout of the logical record that the controller decodes
from the register. -/
noncomputable def ULevel.readU {A : UCirc Out} (lv : ULevel A) (p : Cfg lv.B.L lv.B.Q) : Out :=
  A.C.readout (lv.dec (regRec lv.B.prog p.1))

-- SKEL unit=g15.lu5_thm size=S route=wrongRecU_le on a larger set, recLaw_eq_zero_of_bornLaw
/-- **Theorem 15.5 for universal circuits on a single line, on the outcomes**: the outcomes that
the ideal circuit never produces have probability at most `(((1 + q_m) ^ T - 1) ‖h₀‖) ^ 2`. -/
theorem wrongProbU_le (A : UCirc Out) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) (N : UNoise (ultower A e₀ m).lv H q) (h₀ : H) :
    ∑ p with A.bornLaw ((ultower A e₀ m).lv.readU p) = 0,
        ‖N.evolution (vec 0 (encU A e₀ m ψ) h₀) p‖ ^ 2 ≤
      (((1 + cohRate q m) ^ Fintype.card A.C.L - 1) * ‖h₀‖) ^ 2 := by
  sorry

-- SKEL unit=g15.lu5_thm size=S route=wrongProbU_le, cohRate_le, limit as in LineAmplitude
/-- **Theorem 15.5 for universal circuits on a single line, the threshold**: for every amplitude
`q ≤ 10⁻⁶⁰` and every `ε > 0`, from some level on, the universal line tower under every coherent
non-Markovian noise with feed-forward of amplitude `q` gives an impossible outcome with
probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbU (A : UCirc Out) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ (N : UNoise (ultower A e₀ m).lv H q) (h₀ : H),
      ∑ p with A.bornLaw ((ultower A e₀ m).lv.readU p) = 0,
          ‖N.evolution (vec 0 (encU A e₀ m ψ) h₀) p‖ ^ 2 ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  sorry

-- SKEL unit=g15.lu5_thm size=M route=as QCoh.exists_level_statDist_le_det, UNoise.norm_evolution
/-- **Theorem 15.5 for universal circuits on a single line as a statistical distance, for a
deterministic outcome**: if the ideal circuit has one outcome, the outcome distribution of every
high level of the universal line tower, under isometric coherent noise with feed-forward of
amplitude `q ≤ 10⁻⁶⁰`, is within `ε` of it. -/
theorem exists_level_statDistU_det [Fintype Out] (A : UCirc Out) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {o : Out}
    (hdet : ∀ o', o' ≠ o → A.bornLaw o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UNoise (ultower A e₀ m).lv H q,
      (∀ κ, (N.N κ).IsIsometric) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (ultower A e₀ m).lv.readU
          (N.evolution (vec 0 (encU A e₀ m ψ) h₀))) A.bornLaw ≤ ε := by
  sorry

/-! ### Every universal circuit, laid out on the line -/

variable {N₁ : ℕ}

/-- **Fault tolerance on a single line for every universal circuit under coherent noise**
(Gottesman, Section 15.2.2 with Theorem 15.5; the form for coherent noise of
`BS5Tower.uline_localize_toleratesRate`): lay the universal circuit `A` on the pure input `ψ`
out on a line (any enumeration `e` of its qubits, `CNOT`s routed by SWAP gates) and build the
universal line tower on it. For every amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0`, all high enough
levels, under every coherent non-Markovian noise with feed-forward of amplitude `q`, give an
outcome that `A` never produces with probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbU_loc (A : UCirc Out) (e : A.C.Q ≃ Fin N₁)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ (N : UNoise (ultower (A.loc e) e m).lv H q) (h₀ : H),
      ∑ p with A.bornLaw ((ultower (A.loc e) e m).lv.readU p) = 0,
          ‖N.evolution (vec 0 (encU (A.loc e) e m ψ) h₀) p‖ ^ 2 ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  have h := exists_level_wrongProbU (H := H) (A.loc e) e (isNN_lineConv A.C e) (ψ := ψ) hψ hq hq'
    hε
  rwa [UCirc.loc_bornLaw] at h

/-- **Every universal circuit on a single line under coherent noise, deterministic outcome**:
the outcome distribution of every high level is within statistical distance `ε` of the ideal
one. -/
theorem exists_level_statDistU_loc_det [Fintype Out] (A : UCirc Out) (e : A.C.Q ≃ Fin N₁)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1 / 10 ^ 60) {o : Out} (hdet : ∀ o', o' ≠ o → A.bornLaw o' = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UNoise (ultower (A.loc e) e m).lv H q,
      (∀ κ, (N.N κ).IsIsometric) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (ultower (A.loc e) e m).lv.readU
          (N.evolution (vec 0 (encU (A.loc e) e m ψ) h₀))) A.bornLaw ≤ ε := by
  have h := exists_level_statDistU_det (H := H) (A.loc e) e (isNN_lineConv A.C e) (ψ := ψ) hψ hq
    hq' (o := o) (by rwa [UCirc.loc_bornLaw]) hε
  rwa [UCirc.loc_bornLaw] at h

end Threshold

end BS5Tower
