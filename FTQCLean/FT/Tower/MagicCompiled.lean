/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CompilingEmbedded
import FTQCLean.FT.Tower.MagicTower

/-!
# The compiling budget run on the magic-state tower

Gottesman, Section 15.1.2 (the paragraph after Theorem 15.2) with Theorem 14.7 and Section 13.2.
`FTQCLean.FT.CompilingEmbedded` compiles a circuit of `T` small gates on a register `ι` into
Clifford + `T` register circuits `w i` (at most `K log^κ (2T/ε)` gates each, or `K log (2T/ε)`
under `NormEquationHyp`), with output distribution within `ε / 2` of the ideal one. The budget
there assumed the fault-tolerant simulation to fail with probability `q ≤ p_l ∑ |w_i|` (a
mixture of the compiled output distribution and an arbitrary one). This file replaces that
hypothesis by the threshold theorem for Clifford + `T` circuits with encoded magic states,
`MTower.magic_statDist_le`: the statistical distance between the physical output distribution
of the level `l` of the tower and the ideal one of the circuit it runs is at most
`|L| p_th (p / p_th) ^ (2 ^ l)`.

## The model

The compiled circuit is run by an `MTower.FCircuit` `A` (a Clifford circuit with causal
feed-forward: the `T` gates are injections of magic states with outcome-controlled `S`
corrections) on an input density matrix `ρ` (the input state and the magic states, as a
**noiseless encoded input**, the model of `MTower`). The realization is a hypothesis:

* `A.adaptLaw ρ = born (circuitOut (∏ w_i) ψ)` — the adaptive Born law of `A` on `ρ` is the
  output distribution of the compiled register circuit on `ψ`;
* `|L(A)| ≤ c ∑ |w_i|` — a bounded number of locations per compiled gate (`c ≥ 0`).

Building such an `A` for a given list of Clifford + `T` register gates (and its magic-state
input) is not done here.

## Results

* `MagicCompiled.magic_statDist_le_of_realizes`: for any target distribution `D`, the physical
  output of the magic tower is within `d(A.adaptLaw ρ, D) + |L| p_th (p / p_th) ^ (2 ^ l)` of
  `D`. Non-vacuity: `MagicCompiled.tInj_statDist_le_target`.
* `MagicCompiled.compiled_magic_statDist_lt_of_compiler`: from any per-gate compiler, the compiled
  circuit realized by `A` and run on the tower at level `l` with
  `c T f(ε/2T) p_th (p / p_th) ^ (2 ^ l) < ε / 2` has its physical output distribution within
  `ε` of the ideal one. The overhead `|L(level l)| ≤ 450 ^ l |L(A)|` is
  `MTower.card_ilevel_le`.
* `MagicCompiled.compiled_magic_statDist_lt` (Solovay–Kitaev, unconditional) and
  `MagicCompiled.compiled_magic_statDist_lt_log` (under `NormEquationHyp`), and
  `MagicCompiled.exists_level_compiled_magic`: since `p < p_th`, a level `l` meeting the budget
  exists.

## Restrictions

The realization of compiled circuits as `FCircuit`s, the magic states as a noiseless encoded
input (no fault-tolerant magic-state preparation), Pauli faults, sequential circuits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Sections 13.2, 14.7 and 15.1.2.
-/

open Finset CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded MTower CSSTower
  STower
open scoped Matrix.Norms.L2Operator

namespace MagicCompiled

/-! ### The tower against any target distribution -/

section Transfer

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : FCircuit Out} {I : Type} [Fintype I]

/-- **The magic tower against a target distribution**: the physical output distribution of the
level `l` on the encoded input is within `d(A.adaptLaw ρ, D) + |L| p_th (p / p_th) ^ (2 ^ l)` of
any `D`. -/
theorem magic_statDist_le_of_realizes {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : IsDensity ρ) (D : Out → ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (snoisy (ilevel A ρ l).B) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (ilevel A ρ l).physLaw (ν.real i).val x) D ≤
      totalVariationDistance (A.adaptLaw ρ) D +
        Fintype.card A.C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) := by
  refine (totalVariationDistance_triangle _ (A.adaptLaw ρ) D).trans ?_
  have h := magic_statDist_le hρ hp0 hp l ν hν
  linarith

/-- **Non-vacuity**: the `T` injection on its magic state against its ideal distribution. -/
theorem tInj_statDist_le_target {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (snoisy (ilevel tInj rhoA l).B) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (ilevel tInj rhoA l).physLaw (ν.real i).val x)
      (fun x : Bool => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
        0 + 6 * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) := by
  have h := magic_statDist_le_of_realizes (A := tInj) isDensity_rhoA
    (fun x : Bool => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) hp0 hp l ν hν
  rw [tInj_adaptLaw, totalVariationDistance_self] at h
  simpa using h

end Transfer

/-! ### The compiled circuit on the tower -/

section Compiled

variable (κ : Type) [Fintype κ] [DecidableEq κ]

theorem towerBound_nonneg {p : ℝ} (hp0 : 0 ≤ p) (l : ℕ) :
    0 ≤ towerThreshold * (p / towerThreshold) ^ (2 ^ l) := by
  have h : (0 : ℝ) < towerThreshold := by rw [towerThreshold_eq]; norm_num
  positivity

/-- **The compiled circuit on the magic tower, from any per-gate compiler** (Gottesman, Section
15.1.2 with Theorem 14.7). Compile a circuit of `T ≥ 1` gates `V i ∈ U(2^|κ|)` placed on the
qubits `e i κ` of a register `ι` gate by gate (`f δ` gates for accuracy `δ`). If an
`MTower.FCircuit` `A` on the input `ρ` realizes the compiled register circuit on `ψ` with at most
`c` locations per compiled gate, then for every Pauli noise of rate `p ≤ p_th` on the level `l`
of the magic tower with `c T f(ε/2T) p_th (p / p_th) ^ (2 ^ l) < ε / 2`, the physical output
distribution (on the input encoded `l` times) is within `ε` of the ideal output distribution
`born (V ψ)` of the circuit. This replaces the failure model `q ≤ p_l ∑ |w_i|` of
`CompilingEmbedded.compiled_budget` by `MTower.magic_statDist_le`. -/
theorem compiled_magic_statDist_lt_of_compiler {f : ℝ → ℝ}
    (hreg : ∀ (U : Matrix.unitaryGroup (κ → F2) ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      ∃ (μ : ℂ) (l : List (Matrix (κ → F2) (κ → F2) ℂ)), ‖μ‖ = 1 ∧
        (∀ M ∈ l, M ∈ cliffordTRegisterGates κ) ∧
        ‖μ • l.prod - (U : Matrix (κ → F2) (κ → F2) ℂ)‖ < δ ∧ (l.length : ℝ) ≤ f δ)
    (ι : Type) [Fintype ι] [DecidableEq ι] {T : ℕ} (e : Fin T → κ → ι)
    (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ) {ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
      (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
      (∀ i, ((w i).length : ℝ) ≤ f (ε / (2 * T))) ∧
      ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
        ∀ (A : FCircuit (ι → F2)) (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) (c : ℝ),
          IsDensity ρ → 0 ≤ c →
          A.adaptLaw ρ = born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) →
          (Fintype.card A.C.L : ℝ) ≤ c * ∑ i, ((w i).length : ℝ) →
          ∀ {I : Type} [Fintype I] {p : ℝ}, 0 ≤ p → p ≤ towerThreshold → ∀ (l : ℕ)
            (ν : AdvNoise (snoisy (ilevel A ρ l).B) I), (∀ L, ν.rate L ≤ p) →
            c * (T * f (ε / (2 * T))) * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) <
              ε / 2 →
            totalVariationDistance (fun x => ∑ i, ν.w i * (ilevel A ρ l).physLaw (ν.real i).val x)
              (born (circuitOut (List.ofFn fun i =>
                ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                  Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨w, hw, hlen, hsum, hψ⟩ := embedded_budget_of_compiler κ hreg ι e he V hT hε hε1
  refine ⟨w, hw, hlen, fun ψ hψ1 A ρ c hρ hc hreal hcard I _ p hp0 hp l ν hν hbud => ?_⟩
  have h := magic_statDist_le_of_realizes hρ (born (circuitOut (List.ofFn fun i =>
    ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
      Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) hp0 hp l ν hν
  rw [hreal] at h
  have h1 := (hψ ψ hψ1).1
  have hB := towerBound_nonneg hp0 l
  have h2 : (Fintype.card A.C.L : ℝ) * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) ≤
      c * (T * f (ε / (2 * T))) * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) := by
    gcongr
    exact hcard.trans (mul_le_mul_of_nonneg_left hsum hc)
  linarith

variable [Nonempty κ]

/-- **The compiled circuit on the magic tower, unconditionally** (Solovay–Kitaev): as
`compiled_magic_statDist_lt_of_compiler` with `K log^κ (2T/ε)` gates per compiled gate, `K`
independent of the register. -/
theorem compiled_magic_statDist_lt :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε) ^ skExponent) ∧
        ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
          ∀ (A : FCircuit (ι → F2)) (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ)
            (c : ℝ), IsDensity ρ → 0 ≤ c →
            A.adaptLaw ρ = born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) →
            (Fintype.card A.C.L : ℝ) ≤ c * ∑ i, ((w i).length : ℝ) →
            ∀ {I : Type} [Fintype I] {p : ℝ}, 0 ≤ p → p ≤ towerThreshold → ∀ (l : ℕ)
              (ν : AdvNoise (snoisy (ilevel A ρ l).B) I), (∀ L, ν.rate L ≤ p) →
              c * (T * (K * Real.log (2 * T / ε) ^ skExponent)) *
                (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) < ε / 2 →
              totalVariationDistance (fun x => ∑ i, ν.w i * (ilevel A ρ l).physLaw (ν.real i).val x)
                (born (circuitOut (List.ofFn fun i =>
                  ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                    Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨K, hK⟩ := exists_cliffordT_register_approx κ
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := compiled_magic_statDist_lt_of_compiler κ
    (f := fun δ => K * Real.log (1 / δ) ^ skExponent) hK ι e he V hT hε hε1
  simp only [hlog] at h
  exact h

/-- **The compiled circuit on the magic tower in `O(log 1/ε)` gates per compiled gate,
conditional only on `NormEquationHyp`.** -/
theorem compiled_magic_statDist_lt_log {A₀ B₀ : ℝ} (h : CliffordTExact.NormEquationHyp A₀ B₀) :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε)) ∧
        ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
          ∀ (A : FCircuit (ι → F2)) (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ)
            (c : ℝ), IsDensity ρ → 0 ≤ c →
            A.adaptLaw ρ = born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) →
            (Fintype.card A.C.L : ℝ) ≤ c * ∑ i, ((w i).length : ℝ) →
            ∀ {I : Type} [Fintype I] {p : ℝ}, 0 ≤ p → p ≤ towerThreshold → ∀ (l : ℕ)
              (ν : AdvNoise (snoisy (ilevel A ρ l).B) I), (∀ L, ν.rate L ≤ p) →
              c * (T * (K * Real.log (2 * T / ε))) *
                (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) < ε / 2 →
              totalVariationDistance (fun x => ∑ i, ν.w i * (ilevel A ρ l).physLaw (ν.real i).val x)
                (born (circuitOut (List.ofFn fun i =>
                  ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                    Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨K, hK⟩ := exists_register_compile_log_of_normEquationHyp κ h
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := compiled_magic_statDist_lt_of_compiler κ (f := fun δ => K * Real.log (1 / δ)) hK
    ι e he V hT hε hε1
  simp only [hlog] at h
  exact h

end Compiled

/-- **A level meeting the budget exists** below the threshold: for `0 ≤ p < p_th` and every
`M ≥ 0` (the number `c T f(ε/2T)` of locations), some level `l` has
`M p_th (p / p_th) ^ (2 ^ l) < ε / 2`. -/
theorem exists_level_compiled_magic {p : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold) {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ l : ℕ, M * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) < ε / 2 := by
  have hθ : (0 : ℝ) < towerThreshold := by rw [towerThreshold_eq]; norm_num
  have hq : p / towerThreshold < 1 := (div_lt_one hθ).mpr hp
  have hq0 : 0 ≤ p / towerThreshold := div_nonneg hp0 hθ.le
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (by positivity : (0 : ℝ) < 2 * (M * towerThreshold + 1))) hq
  refine ⟨n, ?_⟩
  have h1 : (p / towerThreshold) ^ (2 ^ n) ≤ (p / towerThreshold) ^ n :=
    pow_le_pow_of_le_one hq0 hq.le (Nat.lt_two_pow_self).le
  have hMθ : 0 ≤ M * towerThreshold := by positivity
  calc M * (towerThreshold * (p / towerThreshold) ^ (2 ^ n))
      = (M * towerThreshold) * (p / towerThreshold) ^ (2 ^ n) := by ring
    _ ≤ (M * towerThreshold + 1) * (p / towerThreshold) ^ n := by
      gcongr
      linarith
    _ < (M * towerThreshold + 1) * (ε / (2 * (M * towerThreshold + 1))) := by
      gcongr
    _ = ε / 2 := by field_simp

end MagicCompiled
