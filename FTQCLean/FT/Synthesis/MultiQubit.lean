/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Statement
import FTQCLean.FT.Synthesis.Compiling.MultiQubit

/-!
# Theorem 15.2 for 2- and 3-qubit gates

After Theorem 15.2 the book approximates a 2- or 3-qubit gate `U` by writing it exactly as a
product of a constant number `m` of CNOT gates and single-qubit gates and approximating each
single-qubit gate to accuracy `δ / m` with Theorem 15.2, which gives a circuit of size
`O(log 1/δ)` approximating `U` to accuracy `δ`.

`CompilingMultiQubit.exists_register_compile` carries out this reduction for any single-qubit
compiler into `{H, H†, T, T†}` with any length bound `f δ`. This file feeds it clause (i) of
Theorem 15.2 as stated (`CliffordTLogApprox`, targets in `SU(2)` and no global phase): every
`U ∈ U(2^n)` on a finite register, in particular every 2- and 3-qubit gate, is approximated within
`δ`, up to a global phase, by `O(log 1/δ)` single-qubit Clifford + `R_{π/8}` gates and CNOTs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.1.2, Theorem 15.2 and the paragraph after it.

## Main statements

* `CliffordTExact.exists_register_approx_log_of_cliffordTLogApprox`: clause (i) of Theorem 15.2
  gives `O(log 1/δ)` circuits for every gate on a finite register.
* `CliffordTExact.exists_register_approx_log_of_normEquationHyp`: the same under the
  norm-equation hypothesis.
-/

open Matrix Universality SolovayKitaev CompilingMultiQubit
open scoped Matrix.Norms.L2Operator

namespace CliffordTExact

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-- **Theorem 15.2 for multi-qubit gates** (Gottesman, Section 15.1.2, the paragraph after
Theorem 15.2): if clause (i) of Theorem 15.2 holds, then on every finite register `ι` there is a
constant `K` such that every `U ∈ U(2^|ι|)` (for `|ι| = 2, 3` a 2- or 3-qubit gate) is
approximated within `δ ∈ (0, 1/2]`, up to a global phase, by a circuit of at most `K log (1/δ)`
single-qubit Clifford + `R_{π/8}` gates and CNOTs.

Clause (i) is a hypothesis here. Its known proofs rest on the Ramanujan bound (Parzanchevski–
Sarnak, arXiv:1704.02106, Proposition 3.1, via Deligne's theorem); the equivalence with the
norm-equation hypothesis, the deep input and a Deligne-free route through Kloosterman's method
are recorded in `docs/paper-gaps/thm15_2_clause_i.tex`. -/
theorem exists_register_approx_log_of_cliffordTLogApprox (h : CliffordTLogApprox) (ι : Type)
    [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ K : ℝ, ∀ (U : Matrix.unitaryGroup (ι → F2) ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      ∃ (μ : ℂ) (l : List (Matrix (ι → F2) (ι → F2) ℂ)), ‖μ‖ = 1 ∧
        (∀ M ∈ l, M ∈ cliffordTRegisterGates ι) ∧
        ‖μ • l.prod - (U : Matrix (ι → F2) (ι → F2) ℂ)‖ < δ ∧
        (l.length : ℝ) ≤ K * Real.log (1 / δ) := by
  obtain ⟨K, hK⟩ := h
  refine exists_register_compile_log ι (A := K) fun u δ hδ hδ2 => ?_
  obtain ⟨μ, hμn, hμU⟩ := exists_phase_mem_specialUnitaryGroup u
  obtain ⟨l, hl, hdist, hlen⟩ := hK ⟨_, hμU⟩ δ hδ hδ2
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμn
  refine ⟨μ, l, hμn, hl, ?_, hlen⟩
  have hsub : μ • ((l.prod : SU[F2]) : Matrix F2 F2 ℂ) - u =
      μ • (((l.prod : SU[F2]) : Matrix F2 F2 ℂ) - μ⁻¹ • (u : Matrix F2 F2 ℂ)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  rw [hsub, norm_smul, hμn, one_mul]
  exact hdist

/-- Theorem 15.2 for multi-qubit gates under the norm-equation hypothesis. -/
theorem exists_register_approx_log_of_normEquationHyp {A B : ℝ} (h : NormEquationHyp A B)
    (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ K : ℝ, ∀ (U : Matrix.unitaryGroup (ι → F2) ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      ∃ (μ : ℂ) (l : List (Matrix (ι → F2) (ι → F2) ℂ)), ‖μ‖ = 1 ∧
        (∀ M ∈ l, M ∈ cliffordTRegisterGates ι) ∧
        ‖μ • l.prod - (U : Matrix (ι → F2) (ι → F2) ℂ)‖ < δ ∧
        (l.length : ℝ) ≤ K * Real.log (1 / δ) :=
  exists_register_approx_log_of_cliffordTLogApprox (cliffordTLogApprox_of_normEquationHyp h) ι

end CliffordTExact
