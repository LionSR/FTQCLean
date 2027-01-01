/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Compiling.Budget
import FTQCLean.FT.Synthesis.Compiling.MultiQubit

/-!
# The compiling budget for multi-qubit circuits

`FTQCLean.FT.Synthesis.Compiling.Budget` proves Gottesman's compiling budget `p_l m_δ T + δ T` and
the polylogarithmic overhead for circuits of single-qubit gates
(`CompilingBudget.cliffordT_compiled_statDist_lt`), and `FTQCLean.FT.Synthesis.Compiling.MultiQubit`
compiles every multi-qubit unitary into single-qubit Clifford + T gates and `CNOT`s with
`O(log^κ (1/δ))` gates, up to a global phase
(`CompilingMultiQubit.exists_cliffordT_register_approx`).
This file composes the two (Gottesman, Sections 15.1.1–15.1.2): a circuit of `T` gates on a
register of `n` qubits is compiled gate by gate into Clifford + T register circuits.

* The global phases of the compiled gates multiply to a global phase of the compiled circuit,
  which the Born rule does not see (`CompilingRegisterBudget.born_smul`,
  `CompilingRegisterBudget.circuitOut_smul`), so the compiled circuit itself, without phases, is
  what the fault-tolerant simulation runs.
* With accuracy `δ = ε / (2T)` per gate the output distribution of the compiled circuit is within
  `ε / 2` of the ideal one, each gate costs at most `K log^κ (2T/ε)` Clifford + T register gates,
  and a fault-tolerant simulation of the compiled circuit that fails with probability at most
  `p_l ∑ |w_i|`, with `p_l T K log^κ (2T/ε) < ε / 2`, is within `ε` of the ideal output
  distribution (`CompilingRegisterBudget.cliffordT_register_compiled_statDist_lt`).

## Main statements

* `CompilingRegisterBudget.mem_unitary_of_mem_cliffordTRegisterGates`: the Clifford + T register
  gates are unitary.
* `CompilingRegisterBudget.statDist_born_compiled_lt`: gate-by-gate compiling within `δ` up to
  phases moves the output distribution by less than `T δ`.
* `CompilingRegisterBudget.compiled_budget`: the budget from any gate-by-gate compiler.
* `CompilingRegisterBudget.cliffordT_register_compiled_statDist_lt` (**the compiling budget for
  multi-qubit circuits**).

## Restrictions

* The bound `q ≤ p_l ∑ |w_i|` on the failure probability of the fault-tolerant simulation is a
  hypothesis, as in `CompilingBudget.cliffordT_compiled_statDist_lt`: it is the guarantee of a
  concatenated Clifford + T tower (Theorem 10.4). The theorem without this hypothesis, for the
  tower with distilled magic states, is `CDist.compiled_distilled_level`
  (`FTQCLean.FT.Tower.Magic.CompiledDistilled`).
* Every gate of the circuit is a unitary on the whole register `ι`; the constant `K` depends on
  the register (it is uniform for a fixed number of qubits, in particular for the 2- and 3-qubit
  registers `Fin 2`, `Fin 3` of the book). Embedding a 2-qubit gate into a larger register is not
  done here.
* The exponent is `κ = log 5 / log (3/2)` of Solovay–Kitaev; `O(log 1/δ)` needs Theorem 15.2,
  which the library has only conditionally (`CompilingMultiQubit.exists_register_compile_log`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.1.1 (the budget `p_l m_δ T + δ T`) and Section 15.1.2 (multi-qubit gates and the
polylogarithmic overhead).
-/

open Finset Matrix CompilingBudget CompilingMultiQubit SolovayKitaev
open scoped Matrix.Norms.L2Operator

namespace CompilingRegisterBudget

/-! ### Global phases -/

section Phase

variable {n : Type*}

/-- **The Born rule does not see a global phase.** -/
theorem born_smul {c : ℂ} (hc : ‖c‖ = 1) (ψ : EuclideanSpace ℂ n) : born (c • ψ) = born ψ := by
  funext x
  simp [born, hc]

variable [Fintype n]

theorem circuitOut_smul (c : ℂ) (M : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) :
    circuitOut (c • M) ψ = c • circuitOut M ψ := by
  ext x
  simp [circuitOut, Matrix.smul_mulVec]

/-- A unitary times a phase is unitary. -/
theorem smul_mem_unitary {μ : ℂ} (hμ : ‖μ‖ = 1) [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A ∈ unitary (Matrix n n ℂ)) : μ • A ∈ unitary (Matrix n n ℂ) := by
  rw [Unitary.mem_iff]
  have hμμ : star μ * μ = 1 := by rw [Complex.star_def, Complex.conj_mul', hμ]; simp
  have hμμ' : μ * star μ = 1 := by rw [mul_comm, hμμ]
  constructor
  · rw [star_smul, smul_mul_smul_comm, hμμ, one_smul, Unitary.star_mul_self_of_mem hA]
  · rw [star_smul, smul_mul_smul_comm, hμμ', one_smul, Unitary.mul_star_self_of_mem hA]

end Phase

/-! ### The compiled circuit -/

section Compiled

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The Clifford + T register gates are unitary.** -/
theorem mem_unitary_of_mem_cliffordTRegisterGates {M : Matrix (ι → F2) (ι → F2) ℂ}
    (hM : M ∈ cliffordTRegisterGates ι) : M ∈ unitary (Matrix (ι → F2) (ι → F2) ℂ) := by
  rcases hM with ⟨j, g, -, rfl⟩ | ⟨c, t, hct, rfl⟩
  · exact Universality.onSite_mem_unitaryGroup j (coe_mem_unitary g)
  · exact Clifford.cnot_mem_unitaryGroup hct

theorem list_prod_mem_unitary {l : List (Matrix (ι → F2) (ι → F2) ℂ)}
    (hl : ∀ M ∈ l, M ∈ cliffordTRegisterGates ι) :
    l.prod ∈ unitary (Matrix (ι → F2) (ι → F2) ℂ) :=
  list_prod_mem fun M hM => mem_unitary_of_mem_cliffordTRegisterGates (hl M hM)

/-- **Gate-by-gate compiling up to phases moves the output distribution by less than `T δ`**:
if every gate `U i` of a circuit of `T ≥ 1` gates is within `δ`, up to a phase `μ i`, of the
product of a Clifford + T register circuit `l i`, then the Born-rule output distribution of the
compiled circuit (the `l i` in sequence, without phases) is within `T δ` of the ideal one. -/
theorem statDist_born_compiled_lt {T : ℕ} (hT : 0 < T)
    (U : Fin T → Matrix.unitaryGroup (ι → F2) ℂ) (μ : Fin T → ℂ)
    (l : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ)) (hμ : ∀ i, ‖μ i‖ = 1)
    (hl : ∀ i, ∀ M ∈ l i, M ∈ cliffordTRegisterGates ι) {δ : ℝ}
    (hδ : ∀ i, ‖μ i • (l i).prod - (U i : Matrix (ι → F2) (ι → F2) ℂ)‖ < δ)
    {ψ : EuclideanSpace ℂ (ι → F2)} (hψ : ‖ψ‖ = 1) :
    statDist (born (circuitOut (List.ofFn fun i => (l i).prod).prod ψ))
      (born (circuitOut (List.ofFn fun i => (U i : Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) <
        T * δ := by
  have hP : ∀ i, μ i • (l i).prod ∈ unitary (Matrix (ι → F2) (ι → F2) ℂ) := fun i =>
    smul_mem_unitary (hμ i) (list_prod_mem_unitary (hl i))
  have hU : ∀ i, (U i : Matrix (ι → F2) (ι → F2) ℂ) ∈ unitary (Matrix (ι → F2) (ι → F2) ℂ) :=
    fun i => (U i).property
  have hphase : ‖∏ i, μ i‖ = 1 := by
    rw [norm_prod]
    exact prod_eq_one fun i _ => hμ i
  have hprod : (List.ofFn fun i => μ i • (l i).prod).prod =
      (∏ i, μ i) • (List.ofFn fun i => (l i).prod).prod :=
    list_prod_ofFn_smul μ fun i => (l i).prod
  have hmemP := SolovayKitaev.list_prod_ofFn_mem_unitary hP
  have hmemU := SolovayKitaev.list_prod_ofFn_mem_unitary hU
  have hborn : born (circuitOut (List.ofFn fun i => (l i).prod).prod ψ) =
      born (circuitOut (List.ofFn fun i => μ i • (l i).prod).prod ψ) := by
    rw [hprod, circuitOut_smul, born_smul hphase]
  rw [hborn]
  refine (statDist_born_le (by rw [norm_circuitOut_of_unitary hmemP, hψ])
    (by rw [norm_circuitOut_of_unitary hmemU, hψ])).trans_lt ?_
  rw [circuitOut_sub]
  have hne : (univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, mem_univ _⟩
  calc ‖circuitOut ((List.ofFn fun i => μ i • (l i).prod).prod -
        (List.ofFn fun i => (U i : Matrix (ι → F2) (ι → F2) ℂ)).prod) ψ‖
      ≤ ‖(List.ofFn fun i => μ i • (l i).prod).prod -
          (List.ofFn fun i => (U i : Matrix (ι → F2) (ι → F2) ℂ)).prod‖ * ‖ψ‖ :=
        norm_circuitOut_le _ _
    _ ≤ ∑ i, ‖μ i • (l i).prod - (U i : Matrix (ι → F2) (ι → F2) ℂ)‖ := by
        rw [hψ, mul_one]
        exact norm_prod_ofFn_sub_le _ _ hU hP
    _ < ∑ _i : Fin T, δ := sum_lt_sum_of_nonempty hne fun i _ => hδ i
    _ = T * δ := by simp

/-- **The compiling budget from any gate-by-gate compiler** (Gottesman, Section 15.1.1): if every
gate `U i` of a circuit of `T ≥ 1` gates has, up to a phase, a Clifford + `T` register circuit
within `ε / (2T)` of at most `g` gates, then the compiled circuit (at most `T g` gates) has an
output distribution within `ε / 2` of the ideal one, and every fault-tolerant simulation of it
failing with probability `q ≤ p_l ∑ |w_i|`, `p_l T g < ε / 2`, is within `ε`. -/
theorem compiled_budget {T : ℕ} (hT : 0 < T) (U : Fin T → Matrix.unitaryGroup (ι → F2) ℂ)
    {ε g : ℝ} (hε : 0 < ε)
    (hcomp : ∀ i, ∃ (μ : ℂ) (l : List (Matrix (ι → F2) (ι → F2) ℂ)), ‖μ‖ = 1 ∧
      (∀ M ∈ l, M ∈ cliffordTRegisterGates ι) ∧
      ‖μ • l.prod - (U i : Matrix (ι → F2) (ι → F2) ℂ)‖ < ε / (2 * T) ∧
      (l.length : ℝ) ≤ g) :
    ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
      (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧ (∀ i, ((w i).length : ℝ) ≤ g) ∧
      (∑ i, ((w i).length : ℝ) ≤ T * g) ∧
      ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
        statDist (born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ))
            (born (circuitOut (List.ofFn fun i =>
              (U i : Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε / 2 ∧
        ∀ (D' : (ι → F2) → ℝ) (q pl : ℝ), IsProbDist D' → 0 ≤ q → q ≤ 1 →
          q ≤ pl * ∑ i, ((w i).length : ℝ) → pl * (T * g) < ε / 2 →
          statDist (fun x => q * D' x +
              (1 - q) * born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) x)
            (born (circuitOut (List.ofFn fun i =>
              (U i : Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  choose μ w hμ hw hdist hlen using hcomp
  have hsum : ∑ i, ((w i).length : ℝ) ≤ T * g := by
    calc ∑ i, ((w i).length : ℝ) ≤ ∑ _i : Fin T, g := sum_le_sum fun i _ => hlen i
      _ = T * g := by simp
  refine ⟨w, hw, hlen, hsum, fun ψ hψ => ?_⟩
  have hdist' := statDist_born_compiled_lt hT U μ w hμ hw hdist hψ
  have hTδ : (T : ℝ) * (ε / (2 * T)) = ε / 2 := by
    have : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
  rw [hTδ] at hdist'
  refine ⟨hdist', fun D' q pl hD' hq0 hq1 hq hpl => ?_⟩
  have hU : (List.ofFn fun i => (U i : Matrix (ι → F2) (ι → F2) ℂ)).prod ∈
      unitary (Matrix (ι → F2) (ι → F2) ℂ) :=
    SolovayKitaev.list_prod_ofFn_mem_unitary fun i => (U i).property
  exact statDist_mixture_lt (isProbDist_born (by rw [norm_circuitOut_of_unitary hU, hψ])) hD' hq0
    hq1 (sum_nonneg fun _ _ => Nat.cast_nonneg _) hsum hq hpl hε hdist'

/-- **The compiling budget for multi-qubit circuits** (Gottesman, Sections 15.1.1–15.1.2). For
every register `ι` of `n ≥ 1` qubits there is a constant `K` such that every circuit of `T ≥ 1`
gates `U i ∈ U(2^n)` and every `ε ∈ (0, 1]` have Clifford + T register circuits `w i`
(single-qubit `H, H†, T, T†` and `CNOT`s) with

* at most `K log^κ (2T/ε)` gates each, hence at most `T K log^κ (2T/ε)` in all;
* an output distribution (the `w i` in sequence, on any input state `ψ`) within `ε / 2` of the
  ideal one;
* and, for every fault-tolerant simulation of the compiled circuit whose output distribution is
  `q D' + (1 - q) D''`, with `D''` the output distribution of the compiled circuit and a
  failure probability `q ≤ p_l ∑ |w i|` (the guarantee of Theorem 10.4 for the `∑ |w i|` logical
  gates), an output distribution within `ε` of the ideal one as soon as
  `p_l T K log^κ (2T/ε) < ε / 2`. -/
theorem cliffordT_register_compiled_statDist_lt (ι : Type) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    ∃ K : ℝ, ∀ (T : ℕ) (U : Fin T → Matrix.unitaryGroup (ι → F2) ℂ) (ε : ℝ), 0 < T → 0 < ε →
      ε ≤ 1 → ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε) ^ skExponent) ∧
        (∑ i, ((w i).length : ℝ) ≤ T * (K * Real.log (2 * T / ε) ^ skExponent)) ∧
        ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
          statDist (born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ))
              (born (circuitOut (List.ofFn fun i =>
                (U i : Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε / 2 ∧
          ∀ (D' : (ι → F2) → ℝ) (q pl : ℝ), IsProbDist D' → 0 ≤ q → q ≤ 1 →
            q ≤ pl * ∑ i, ((w i).length : ℝ) →
            pl * (T * (K * Real.log (2 * T / ε) ^ skExponent)) < ε / 2 →
            statDist (fun x => q * D' x +
                (1 - q) * born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) x)
              (born (circuitOut (List.ofFn fun i =>
                (U i : Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨K, hK⟩ := exists_cliffordT_register_approx ι
  refine ⟨K, fun T U ε hT hε hε1 => ?_⟩
  obtain ⟨hδ, hδ2, hlog⟩ := div_two_mul_le_half hT hε hε1
  rw [← hlog]
  exact compiled_budget hT U hε fun i => hK (U i) _ hδ hδ2

end Compiled

end CompilingRegisterBudget
