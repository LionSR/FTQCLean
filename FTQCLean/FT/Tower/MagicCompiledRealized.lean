/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.MagicRealize

/-!
# The compiled circuit on the magic tower, with its realization constructed

Gottesman, Section 15.1.2 (the paragraph after Theorem 15.2) with Theorem 14.7 and Section 13.2.
`FTQCLean.FT.Tower.MagicCompiled` ran the compiling budget of `FTQCLean.FT.CompilingEmbedded` on
the magic-state tower (`MTower`), under the hypothesis that some circuit with feed-forward
`A : MTower.FCircuit` on an input `ρ` realizes the compiled Clifford + `T` register word
(`A.adaptLaw ρ = born (w ψ)`, `|L(A)| ≤ c ∑ |wᵢ|`). This file discharges that hypothesis with
the construction of `FTQCLean.FT.Tower.MagicRealize`: the realizing circuit is
`MagicRealize.circ`, the `T` gates by magic-state injection, on the input
`MagicRealize.inp = |ψ⟩⟨ψ| ⊗ magic states`.

## Results

* `MagicRealize.realizes_word`: every Clifford + `T` register word (`cliffordTRegisterGates`) is
  realized by `circ`, with `3 |word| + |ι|` locations, for every input `ψ`.
* `MagicRealize.word_statDist_le`: the threshold theorem for the realized word: within
  `(3 |gl| + |ι|) p_th (p / p_th) ^ (2 ^ l)` of `born (word ψ)`.
* `MagicRealize.compiled_realized_of_compiler`, `MagicRealize.compiled_realized`
  (Solovay–Kitaev, unconditional) and `MagicRealize.compiled_realized_log` (under
  `NormEquationHyp`): for every circuit of `T` gates `Vᵢ ∈ U(2^|κ|)` on a register `ι`, the
  compiled words `wᵢ`, the gate symbols `gl` of their concatenation, and for every unit `ψ` and
  every Pauli noise of rate `p ≤ p_th` on the level `l` with
  `(3 T f(ε/2T) + |ι|) p_th (p / p_th) ^ (2 ^ l) < ε / 2`, the physical output distribution of
  the level `l` of the magic tower of `circ gl.get` is within `ε` of `born (V ψ)`.
* `MagicRealize.compiled_realized_level`, `MagicRealize.compiled_realized_level_log`: end to
  end, for every `p < p_th` some level meets the budget; it has at most
  `450 ^ l (3 |gl| + |ι|)` locations.

The location count of the realization is `3 ∑ |wᵢ| + |ι|`, not `c ∑ |wᵢ|`: the final
measurements of the register are counted separately (a compiled word may be empty). So the
budget of `MagicCompiled.compiled_magic_statDist_lt` is replaced by
`(3 T f + |ι|) p_th (p / p_th) ^ (2 ^ l)`.

## Restrictions

What remains is the model of `MTower`: the input `ψ` and the magic states are a noiseless input,
encoded `l` times (no fault-tolerant magic-state preparation or distillation inside the tower),
Pauli faults, sequential circuits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Sections 13.2, 14.7 and 15.1.2.
-/

open Finset CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded MTower CSSTower
  STower
open scoped Matrix.Norms.L2Operator

namespace MagicRealize

section Realize

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A global phase does not change the measurement distribution. -/
theorem born_circuitOut_smul {μ : ℂ} (hμ : ‖μ‖ = 1) (M : Matrix (ι → F2) (ι → F2) ℂ)
    (ψ : EuclideanSpace ℂ (ι → F2)) : born (circuitOut (μ • M) ψ) = born (circuitOut M ψ) := by
  funext x
  simp [born, circuitOut, Matrix.smul_mulVec, hμ]

theorem sum_norm_sq_of_norm {ψ : EuclideanSpace ℂ (ι → F2)} (hψ : ‖ψ‖ = 1) :
    ∑ u, ‖ψ u‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]

/-- **The circuit of a word of gate symbols realizes the word**: its adaptive Born law on
`|ψ⟩⟨ψ| ⊗ magic states` is the measurement distribution of the word applied to `ψ`. -/
theorem adaptLaw_word (gl : List (RGate ι)) (ψ : EuclideanSpace ℂ (ι → F2)) :
    (circ gl.get).adaptLaw (inp gl.get fun u => ψ u) =
      born (circuitOut (gl.reverse.map RGate.mat).prod ψ) := by
  rw [adaptLaw_circ, foldl_finRange_get]
  funext x
  simp only [born, circuitOut, prod_reverse_mulVec]
  rfl

/-- **Every Clifford + `T` register word is realized by a circuit with feed-forward on magic
states** (the gate set of `CompilingMultiQubit.cliffordTRegisterGates`: `H`, `H†`, `T`, `T†` in
`SU(2)` on any qubit, and `CNOT`): there are gate symbols `gl`, one per matrix, such that for
every input `ψ` the adaptive Born law of `circ gl.get` on `|ψ⟩⟨ψ| ⊗ magic states` is the
measurement distribution of the word applied to `ψ`. The circuit has `3 |word| + |ι|`
locations and uses one magic state per `T` or `T†`. -/
theorem realizes_word (ms : List (Matrix (ι → F2) (ι → F2) ℂ))
    (hms : ∀ M ∈ ms, M ∈ cliffordTRegisterGates ι) :
    ∃ gl : List (RGate ι), gl.length = ms.length ∧
      Fintype.card (circ gl.get).C.L = 3 * ms.length + Fintype.card ι ∧
      ∀ ψ : EuclideanSpace ℂ (ι → F2),
        (circ gl.get).adaptLaw (inp gl.get fun u => ψ u) = born (circuitOut ms.prod ψ) := by
  obtain ⟨gl, μ, hμ, hlen, hprod⟩ := exists_rgate_word ms hms
  refine ⟨gl, hlen, by rw [card_circ_L, hlen], fun ψ => ?_⟩
  rw [adaptLaw_word, hprod, born_circuitOut_smul hμ]

/-- **The threshold theorem for a realized Clifford + `T` word**: the level `l` of the magic
tower of `circ gl.get`, on its input encoded `l` times, under every Pauli noise of rate at most
`p ≤ p_th`, reproduces the measurement distribution of the word within
`(3 |gl| + |ι|) p_th (p / p_th) ^ (2 ^ l)`. -/
theorem word_statDist_le (gl : List (RGate ι)) {ψ : EuclideanSpace ℂ (ι → F2)} (hψ : ‖ψ‖ = 1)
    {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (snoisy (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i *
        (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).physLaw (ν.real i).val x)
      (born (circuitOut (gl.reverse.map RGate.mat).prod ψ)) ≤
      (3 * gl.length + Fintype.card ι) * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) := by
  have h := magic_statDist_le (isDensity_inp gl.get _ (sum_norm_sq_of_norm hψ)) hp0 hp l ν hν
  rw [adaptLaw_word, card_circ_L] at h
  exact_mod_cast h

end Realize

/-! ### The compiled circuit on the magic tower -/

section Compiled

variable (κ : Type) [Fintype κ] [DecidableEq κ]

theorem flatten_prod {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ)) :
    (List.ofFn w).flatten.prod = (List.ofFn fun i => (w i).prod).prod := by
  rw [List.prod_flatten, List.map_ofFn]
  rfl

theorem flatten_length {α : Type} {T : ℕ} (w : Fin T → List α) :
    ((List.ofFn w).flatten.length : ℝ) = ∑ i, ((w i).length : ℝ) := by
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  push_cast
  rfl

/-- **The compiled circuit on the magic tower, realized, from any per-gate compiler**
(Gottesman, Section 15.1.2 with Theorem 14.7 and Section 13.2). Compile a circuit of `T ≥ 1`
gates `V i ∈ U(2^|κ|)` on the qubits `e i κ` of a register `ι` gate by gate into Clifford + `T`
words `w i` (`f δ` gates for accuracy `δ`). The whole compiled word is realized by the circuit
`circ gl.get` with feed-forward on magic states (`|gl| = ∑ |w i| ≤ T f(ε/2T)` gadgets, the `T`
gates by injection), on the input `|ψ⟩⟨ψ| ⊗ magic states`. For every unit `ψ`, every Pauli noise
of rate `p ≤ p_th` on the level `l` of the magic tower with
`(3 T f(ε/2T) + |ι|) p_th (p / p_th) ^ (2 ^ l) < ε / 2`, the physical output distribution is
within `ε` of the ideal output distribution `born (V ψ)` of the circuit. -/
theorem compiled_realized_of_compiler {f : ℝ → ℝ}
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
      ∃ gl : List (RGate ι), (gl.length : ℝ) = ∑ i, ((w i).length : ℝ) ∧
        (gl.length : ℝ) ≤ T * f (ε / (2 * T)) ∧
        ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
          IsDensity (inp gl.get fun u => ψ u) ∧
          (circ gl.get).adaptLaw (inp gl.get fun u => ψ u) =
            born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) ∧
          ∀ {I : Type} [Fintype I] {p : ℝ}, 0 ≤ p → p ≤ towerThreshold → ∀ (l : ℕ)
            (ν : AdvNoise (snoisy (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).B) I),
            (∀ L, ν.rate L ≤ p) →
            (3 * (T * f (ε / (2 * T))) + Fintype.card ι) *
              (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) < ε / 2 →
            totalVariationDistance (fun x => ∑ i, ν.w i *
                (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).physLaw (ν.real i).val x)
              (born (circuitOut (List.ofFn fun i =>
                ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                  Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨w, hw, hlen, hsum, hψ⟩ := embedded_budget_of_compiler κ hreg ι e he V hT hε hε1
  have hms : ∀ M ∈ (List.ofFn w).flatten, M ∈ cliffordTRegisterGates ι := by
    intro M hM
    obtain ⟨l, hl, hMl⟩ := List.mem_flatten.mp hM
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact hw i M hMl
  obtain ⟨gl, μ, hμ, hgl, hprod⟩ := exists_rgate_word _ hms
  have hgl' : (gl.length : ℝ) = ∑ i, ((w i).length : ℝ) := by
    rw [← flatten_length, hgl]
  have hborn : ∀ ψ : EuclideanSpace ℂ (ι → F2),
      born (circuitOut (gl.reverse.map RGate.mat).prod ψ) =
        born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) := fun ψ => by
    rw [← flatten_prod, hprod, born_circuitOut_smul hμ]
  refine ⟨w, hw, hlen, gl, hgl', hgl'.trans_le hsum, fun ψ hψ1 => ⟨isDensity_inp gl.get _
    (sum_norm_sq_of_norm hψ1), by rw [adaptLaw_word, hborn], fun {I} _ {p} hp0 hp l ν hν hbud =>
      ?_⟩⟩
  have h1 := word_statDist_le gl hψ1 hp0 hp l ν hν
  rw [hborn] at h1
  have h2 := (hψ ψ hψ1).1
  have hB := MagicCompiled.towerBound_nonneg hp0 l
  have h3 : (3 * (gl.length : ℝ) + Fintype.card ι) *
      (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) ≤
      (3 * (T * f (ε / (2 * T))) + Fintype.card ι) *
        (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) := by
    gcongr
    linarith [hgl'.trans_le hsum]
  have h4 := (totalVariationDistance_triangle _ (born (circuitOut (List.ofFn fun i =>
      (w i).prod).prod ψ))
    _).trans (add_le_add (h1.trans h3) h2.le)
  linarith

/-- **The compiled circuit on the magic tower, realized, with a level meeting the budget**
(from any per-gate compiler): below the threshold, `p < p_th`, some level `l` of the magic tower
of the realizing circuit reproduces the ideal output distribution within `ε`, for every unit
input `ψ` and every Pauli noise of rate at most `p`; the level has at most
`450 ^ l (3 |gl| + |ι|)` locations. -/
theorem compiled_realized_level_of_compiler {f : ℝ → ℝ}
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
      ∃ gl : List (RGate ι), (gl.length : ℝ) ≤ T * f (ε / (2 * T)) ∧
        ∀ {p : ℝ}, 0 ≤ p → p < towerThreshold → ∃ l : ℕ,
          ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
          Fintype.card (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).B.L ≤
            450 ^ l * (3 * gl.length + Fintype.card ι) ∧
          ∀ {I : Type} [Fintype I]
            (ν : AdvNoise (snoisy (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).B) I),
            (∀ L, ν.rate L ≤ p) →
            totalVariationDistance (fun x => ∑ i, ν.w i *
                (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).physLaw (ν.real i).val x)
              (born (circuitOut (List.ofFn fun i =>
                ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                  Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨w, hw, hlen, gl, -, hgl, hmain⟩ :=
    compiled_realized_of_compiler κ hreg ι e he V hT hε hε1
  refine ⟨w, hw, hlen, gl, hgl, fun {p} hp0 hp => ?_⟩
  have hf : 0 ≤ f (ε / (2 * T)) := (Nat.cast_nonneg _).trans (hlen ⟨0, hT⟩)
  obtain ⟨l, hl⟩ := MagicCompiled.exists_level_compiled_magic hp0 hp
    (M := 3 * (T * f (ε / (2 * T))) + Fintype.card ι) (by positivity) hε
  refine ⟨l, fun ψ hψ => ⟨?_, fun {I} _ ν hν => (hmain ψ hψ).2.2 hp0 hp.le l ν hν hl⟩⟩
  rw [← card_circ_L]
  exact card_ilevel_le _ l

variable [Nonempty κ]

/-- **The compiled circuit on the magic tower, realized, unconditionally** (Solovay–Kitaev): as
`compiled_realized_of_compiler` with `K log^κ (2T/ε)` gates per compiled gate, `K` independent
of the register. Relative to the model of `MTower` (magic states and `ψ` as a noiseless encoded
input), no hypothesis remains: the realization of the compiled circuit is constructed. -/
theorem compiled_realized :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε) ^ skExponent) ∧
        ∃ gl : List (RGate ι), (gl.length : ℝ) = ∑ i, ((w i).length : ℝ) ∧
          (gl.length : ℝ) ≤ T * (K * Real.log (2 * T / ε) ^ skExponent) ∧
          ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
            IsDensity (inp gl.get fun u => ψ u) ∧
            (circ gl.get).adaptLaw (inp gl.get fun u => ψ u) =
              born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) ∧
            ∀ {I : Type} [Fintype I] {p : ℝ}, 0 ≤ p → p ≤ towerThreshold → ∀ (l : ℕ)
              (ν : AdvNoise (snoisy (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).B) I),
              (∀ L, ν.rate L ≤ p) →
              (3 * (T * (K * Real.log (2 * T / ε) ^ skExponent)) + Fintype.card ι) *
                (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) < ε / 2 →
              totalVariationDistance (fun x => ∑ i, ν.w i *
                  (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).physLaw (ν.real i).val x)
                (born (circuitOut (List.ofFn fun i =>
                  ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                    Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨K, hK⟩ := exists_cliffordT_register_approx κ
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := compiled_realized_of_compiler κ
    (f := fun δ => K * Real.log (1 / δ) ^ skExponent) hK ι e he V hT hε hε1
  simp only [hlog] at h
  exact h

/-- **End to end, unconditionally** (Solovay–Kitaev): below the threshold some level of the
magic tower of the constructed realization reproduces the ideal output distribution within `ε`
for every unit input and every Pauli noise of rate at most `p`. -/
theorem compiled_realized_level :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε) ^ skExponent) ∧
        ∃ gl : List (RGate ι), (gl.length : ℝ) ≤ T * (K * Real.log (2 * T / ε) ^ skExponent) ∧
          ∀ {p : ℝ}, 0 ≤ p → p < towerThreshold → ∃ l : ℕ,
            ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
            Fintype.card (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).B.L ≤
              450 ^ l * (3 * gl.length + Fintype.card ι) ∧
            ∀ {I : Type} [Fintype I]
              (ν : AdvNoise (snoisy (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).B) I),
              (∀ L, ν.rate L ≤ p) →
              totalVariationDistance (fun x => ∑ i, ν.w i *
                  (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).physLaw (ν.real i).val x)
                (born (circuitOut (List.ofFn fun i =>
                  ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                    Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨K, hK⟩ := exists_cliffordT_register_approx κ
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := compiled_realized_level_of_compiler κ
    (f := fun δ => K * Real.log (1 / δ) ^ skExponent) hK ι e he V hT hε hε1
  simp only [hlog] at h
  exact h

/-- **The compiled circuit on the magic tower, realized, in `O(log 1/ε)` gates per compiled
gate, conditional only on `NormEquationHyp`.** -/
theorem compiled_realized_log {A₀ B₀ : ℝ} (h : CliffordTExact.NormEquationHyp A₀ B₀) :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε)) ∧
        ∃ gl : List (RGate ι), (gl.length : ℝ) = ∑ i, ((w i).length : ℝ) ∧
          (gl.length : ℝ) ≤ T * (K * Real.log (2 * T / ε)) ∧
          ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
            IsDensity (inp gl.get fun u => ψ u) ∧
            (circ gl.get).adaptLaw (inp gl.get fun u => ψ u) =
              born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) ∧
            ∀ {I : Type} [Fintype I] {p : ℝ}, 0 ≤ p → p ≤ towerThreshold → ∀ (l : ℕ)
              (ν : AdvNoise (snoisy (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).B) I),
              (∀ L, ν.rate L ≤ p) →
              (3 * (T * (K * Real.log (2 * T / ε))) + Fintype.card ι) *
                (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) < ε / 2 →
              totalVariationDistance (fun x => ∑ i, ν.w i *
                  (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).physLaw (ν.real i).val x)
                (born (circuitOut (List.ofFn fun i =>
                  ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                    Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨K, hK⟩ := exists_register_compile_log_of_normEquationHyp κ h
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := compiled_realized_of_compiler κ (f := fun δ => K * Real.log (1 / δ)) hK ι e he V
    hT hε hε1
  simp only [hlog] at h
  exact h

/-- **End to end in `O(log 1/ε)` gates per compiled gate, conditional only on
`NormEquationHyp`.** -/
theorem compiled_realized_level_log {A₀ B₀ : ℝ} (h : CliffordTExact.NormEquationHyp A₀ B₀) :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε)) ∧
        ∃ gl : List (RGate ι), (gl.length : ℝ) ≤ T * (K * Real.log (2 * T / ε)) ∧
          ∀ {p : ℝ}, 0 ≤ p → p < towerThreshold → ∃ l : ℕ,
            ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
            Fintype.card (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).B.L ≤
              450 ^ l * (3 * gl.length + Fintype.card ι) ∧
            ∀ {I : Type} [Fintype I]
              (ν : AdvNoise (snoisy (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).B) I),
              (∀ L, ν.rate L ≤ p) →
              totalVariationDistance (fun x => ∑ i, ν.w i *
                  (ilevel (circ gl.get) (inp gl.get fun u => ψ u) l).physLaw (ν.real i).val x)
                (born (circuitOut (List.ofFn fun i =>
                  ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                    Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨K, hK⟩ := exists_register_compile_log_of_normEquationHyp κ h
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := compiled_realized_level_of_compiler κ (f := fun δ => K * Real.log (1 / δ)) hK ι e
    he V hT hε hε1
  simp only [hlog] at h
  exact h

end Compiled

end MagicRealize
