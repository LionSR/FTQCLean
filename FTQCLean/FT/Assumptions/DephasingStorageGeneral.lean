/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorage
import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Channel.KrausMap.KrausFamily
import QICLean.Algebra.Kronecker.MaximallyEntangled

/-!
# The logarithm in the dephasing storage bound: a Pauli–Helstrom functional

Ben-Or, Gottesman and Hassidim, *Quantum refrigerator*, arXiv:1301.1995, Section 7, store one
qubit in `n` qubits that dephase, `ρ ↦ (1 - p) ρ + p Z ρ Z`, with an arbitrary unitary at every
step, no fresh qubits and no measurement. `DephasingStorage.storage_time_bound` proves that the
storage time is `T = O(n / p)`; the X-basis repetition code stores for `T = Ω(n / (p log(n / ε)))`
(`docs/new-results/bgh-dephasing.tex`, Proposition `prop:ach`). This file formalizes the parts of
`docs/new-results/bgh-log-general.tex` that reduce the logarithmic gap, for general (non-Clifford)
protocols, to one inequality on windows of steps.

The reference qubit `R` is the left factor `Fin 2`. For a unitary `V` on `R`, the
**Helstrom functional** `Λ_V(ρ) = ½ - ½ δ(ρ, (V ⊗ 1) ρ (V ⊗ 1)†)` is the least error of telling
`ρ` from `V ρ V†`; the **Pauli–Helstrom sum** is `Λ_Σ = Λ_X + Λ_Y + Λ_Z`.

## Main results

* `helstrom_le_idTensorMap`: `Λ_V` cannot decrease under a channel on the code register
  (note, Lemma `lem:func`(ii)).
* `helstrom_mix_logical`: mixing with an exact logical error `V` raises `Λ_V` by exactly
  `a (1 - 2 Λ_V)` (note, Lemma `lem:func`(iv)).
* `pauliSum_le_two_mul_infidelity`: after any decoder, `Λ_Σ ≤ 2 (1 - F)` with `F` the
  entanglement fidelity (note, Lemma `lem:func`(iii)).
* `storage_time_of_tradeoff`: **conditional theorem** (note, Theorem `thm:cond`). If every
  window of `K` steps that ends with `Λ_Σ ≤ λ₀` raises `Λ_Σ` by at least
  `c p K exp(-C E / (p K))`, `E` the entropy produced in the window (`WindowedTradeoff`), then a
  protocol with entanglement fidelity `1 - ε` after `T = m K` steps, `2 ε ≤ λ₀`, satisfies
  `T log(c p T / (2 ε)) ≤ C ((n + 1) log 2 - S(ρ₀)) / p`, so `T = O(n / (p log(n / ε)))`.

`WindowedTradeoff` is a hypothesis of the last theorem, not a theorem: it is the open
Conjecture `conj:window` of the note. Nothing here proves it, and nothing here closes the
logarithmic gap unconditionally. Its per-step case `K = 1` is false for small `p`: frame states
of long repetition codes whose law avoids the middle layers pay entropy at once and are damaged
only later (note, Proposition `prop:band`, after the Clifford note `bgh-log-clifford.tex`).

The Jensen step of the last theorem is `Real.mul_log_le_of_sum_exp_le`
(`FTQCLean.ForMathlib.Analysis.JensenTelescope`). The Pauli matrices `FinTwo.pauliX`,
`FinTwo.pauliY`, `FinTwo.pauliZ` are the
library's (`DephasingStorage`), and `|Φ⁺⟩⟨Φ⁺|` is QICLean's `Matrix.omegaProj 2`.
`traceDistance_le_of_isKrausCPTP` is `KrausFamily.traceDistance_map_le` of
`FTQCLean.Crypto.BB84Security` for `IsKrausCPTP` maps; both belong in QICLean next to
`Matrix.traceDistance`, or in `FTQCLean.Quantum.Channel.KrausFamily`.
-/

open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace DephasingStorageGeneral

open DephasingStorage EntropyFresh

section Contraction

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **Contractivity of the trace distance** under a Kraus CPTP map, for Hermitian `ρ, σ` of
equal trace. -/
theorem traceDistance_le_of_isKrausCPTP {S : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hS : IsKrausCPTP S) {ρ σ : Matrix α α ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (ht : ρ.trace = σ.trace) : traceDistance (S ρ) (S σ) ≤ traceDistance ρ σ := by
  obtain ⟨r, A, hA, hTP⟩ := hS
  let K : KrausFamily α β := ⟨Fin r, A⟩
  have hK : K.IsTP := hTP
  have hmap : ∀ X, S X = K.map X := fun X => by rw [hA, KrausFamily.map_apply]
  have herm : ∀ {X : Matrix α α ℂ}, X.IsHermitian → (K.map X).IsHermitian := by
    intro X hX
    unfold Matrix.IsHermitian
    rw [KrausFamily.map_apply, conjTranspose_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX.eq,
      Matrix.mul_assoc]
  rw [hmap, hmap]
  have hKρ := herm hρ
  have hKσ := herm hσ
  have hKt : (K.map ρ).trace = (K.map σ).trace := by
    rw [KrausFamily.trace_map hK, KrausFamily.trace_map hK, ht]
  have hY := hKρ.sub hKσ
  set P := hY.posPartSupportProj
  have hP0 : P.PosSemidef := hY.posPartSupportProj_posSemidef
  have hP1 : P ≤ 1 := hY.posPartSupportProj_le_one
  set E := K.adjoint.map P
  have hadj1 : K.adjoint.map 1 = 1 := by
    rw [KrausFamily.map_apply]
    simp only [KrausFamily.adjoint, conjTranspose_conjTranspose, Matrix.mul_one]
    exact hK
  have hE0 : 0 ≤ E := nonneg_iff_posSemidef.2 (K.adjoint.map_posSemidef hP0)
  have hE1 : E ≤ 1 := by
    rw [Matrix.le_iff] at hP1 ⊢
    have : 1 - E = K.adjoint.map (1 - P) := by rw [map_sub, hadj1]
    rw [this]
    exact K.adjoint.map_posSemidef hP1
  rw [← (re_trace_posPart_eq_traceDistance hKρ hKσ hKt).1, ← hY.posPartSupportProj_mul_self]
  have : (P * (K.map ρ - K.map σ)).trace = (E * ρ).trace - (E * σ).trace := by
    rw [trace_mul_comm, ← map_sub, KrausFamily.trace_map_mul, trace_mul_comm, Matrix.mul_sub,
      trace_sub]
  rw [this, Complex.sub_re]
  exact re_trace_mul_sub_le_traceDistance hρ hσ ht hE0 hE1

end Contraction

section Pauli

variable {β : Type} [Fintype β] [DecidableEq β]

/-- A unitary `V` on the reference qubit, as an operator `V ⊗ 1` on `R ⊗ β`. -/
noncomputable def onRef (V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
  V ⊗ₖ (1 : Matrix β β ℂ)

/-- The **Helstrom functional** of a unitary `V` on the reference: the minimum error probability
of telling `ρ` from `(V ⊗ 1) ρ (V ⊗ 1)ᴴ` with equal priors, `½ - ½ δ(ρ, V ρ V†)`. -/
noncomputable def helstrom (V : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    ℝ :=
  1 / 2 - traceDistance ρ (onRef V * ρ * (onRef V)ᴴ) / 2

/-- The blocks of `(V ⊗ 1) X (V ⊗ 1)†` are combinations of the blocks of `X`. -/
theorem bipartiteBlock_onRef_conj (V : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (i j : Fin 2) :
    bipartiteBlock (onRef V * X * (onRef V)ᴴ) i j =
      ∑ u, ∑ v, (V i u * star (V j v)) • bipartiteBlock X u v := by
  ext x y
  have hleft (v : Fin 2) (w : β) :
      (onRef (β := β) V * X) (i, x) (v, w) = ∑ u, V i u * X (u, x) (v, w) := by
    simp [onRef, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hright (Z : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
      (Z * (onRef (β := β) V)ᴴ) (i, x) (j, y) = ∑ v, Z (i, x) (v, y) * star (V j v) := by
    simp [onRef, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, conjTranspose_apply,
      apply_ite (starRingEnd ℂ)]
  simp only [bipartiteBlock_apply, hright, hleft, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- A map on the second factor commutes with a sandwich `(V ⊗ 1) · (V ⊗ 1)ᴴ` on the reference. -/
theorem idTensorMap_onRef_conj {γ : Type} [Fintype γ] [DecidableEq γ]
    (T : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    idTensorMap T (onRef V * X * (onRef V)ᴴ) = onRef V * idTensorMap T X * (onRef V)ᴴ := by
  ext ⟨i, x⟩ ⟨j, y⟩
  rw [idTensorMap_apply, bipartiteBlock_onRef_conj]
  change _ = bipartiteBlock (onRef V * idTensorMap T X * (onRef V)ᴴ) i j x y
  rw [bipartiteBlock_onRef_conj]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, bipartiteBlock_apply,
    idTensorMap_apply]

/-- `(V ⊗ 1)† (V ⊗ 1) = 1` for a unitary `V`. -/
theorem onRef_conjTranspose_mul {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1) :
    (onRef (β := β) V)ᴴ * onRef V = 1 := by
  rw [onRef, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hV, one_mul,
    one_kronecker_one]

/-- Conjugation by `V ⊗ 1` keeps the trace. -/
theorem trace_onRef_conj {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    (ρ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    (onRef V * ρ * (onRef V)ᴴ).trace = ρ.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, onRef_conjTranspose_mul hV, Matrix.one_mul]

/-- **The Helstrom functional cannot decrease under a channel on `C`**: for a channel `T` on the
second factor and a unitary `V` on the reference, `Λ_V(ρ) ≤ Λ_V((id ⊗ T) ρ)`. -/
theorem helstrom_le_idTensorMap {γ : Type} [Fintype γ] [DecidableEq γ]
    {T : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ} (hT : IsKrausCPTP T) {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) {ρ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hρ : ρ.IsHermitian) :
    helstrom V ρ ≤ helstrom V (idTensorMap T ρ) := by
  have hT' := idTensorMapLM_isKrausCPTP (δ := Fin 2) hT
  have h := traceDistance_le_of_isKrausCPTP hT' hρ (isHermitian_mul_mul_conjTranspose _ hρ)
    (trace_onRef_conj hV ρ).symm
  simp only [idTensorMapLM_apply] at h
  rw [idTensorMap_onRef_conj] at h
  unfold helstrom
  linarith

/-- `Re (z / 2) = Re z / 2`. -/
theorem re_half_mul (z : ℂ) : ((1 / 2 : ℂ) * z).re = z.re / 2 := by
  rw [Complex.mul_re]
  norm_num
  ring

/-- `Re tr(½ (1 + s O) ω) = (Re tr ω + s Re tr(O ω)) / 2` for real `s`. -/
theorem re_trace_half_one_add_mul (O ω : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (s : ℂ)
    (hs : s.im = 0) :
    (((1 / 2 : ℂ) • (1 + s • O)) * ω).trace.re = (ω.trace.re + s.re * (O * ω).trace.re) / 2 := by
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, re_half_mul, Matrix.add_mul, Matrix.one_mul,
    trace_add, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, hs,
    zero_mul, sub_zero]

/-- `½ (1 + s O)` is a projector, hence positive semidefinite, when `O` is a Hermitian
involution and `s = ±1`. -/
theorem posSemidef_half_one_add {O : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hO : O.IsHermitian)
    (hOO : O * O = 1) {s : ℂ} (hs : s * s = 1) (hss : star s = s) :
    ((1 / 2 : ℂ) • (1 + s • O)).PosSemidef := by
  set Q : Matrix (Fin 2 × β) (Fin 2 × β) ℂ := (1 / 2 : ℂ) • (1 + s • O) with hQ
  have hQh : Qᴴ = Q := by
    rw [hQ, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      hO.eq, hss]
    congr 1
    simp
  have hQQ : Q * Q = Q := by
    rw [hQ, smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
      smul_mul_smul_comm, hOO, hs, one_smul]
    have : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by norm_num
    rw [this]
    module
  have := posSemidef_conjTranspose_mul_self Q
  rwa [hQh, hQQ] at this

omit [Fintype β] in
/-- `1 - ½ (1 + O) = ½ (1 - O)`. -/
theorem one_sub_half_one_add (O : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    1 - (1 / 2 : ℂ) • (1 + O) = (1 / 2 : ℂ) • (1 + (-1 : ℂ) • O) := by
  module

/-- If `V ⊗ 1` anticommutes with `O`, conjugation by it takes `½ (1 + O)` to `½ (1 - O)`. -/
theorem conj_half_one_add {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {O : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hanti : (onRef V)ᴴ * O * onRef V = -O) :
    (onRef V)ᴴ * ((1 / 2 : ℂ) • (1 + O)) * onRef V = (1 / 2 : ℂ) • (1 + (-1 : ℂ) • O) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    onRef_conjTranspose_mul hV, hanti]
  module

/-- `(V ⊗ 1)² = 1` when `V² = 1`. -/
theorem onRef_mul_self {V : Matrix (Fin 2) (Fin 2) ℂ} (hVV : V * V = 1) :
    onRef (β := β) V * onRef V = 1 := by
  rw [onRef, ← mul_kronecker_mul, hVV, one_mul, one_kronecker_one]

/-- **Mixing with an exact logical error**: if `V² = 1` and `0 ≤ a ≤ 1/2`, then
`Λ_V((1 - a) σ + a V σ V†) = Λ_V(σ) + a (1 - 2 Λ_V(σ))`. This is the quantum form of the identity
`Λ_c(Y + B c) = Λ_c(Y) + p (1 - 2 Λ_c(Y))` for the stabilizer frame model. -/
theorem helstrom_mix_logical {V : Matrix (Fin 2) (Fin 2) ℂ} (hVV : V * V = 1)
    (σ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) {a : ℝ} (ha1 : a ≤ 1 / 2) :
    helstrom V (((1 - a : ℝ) : ℂ) • σ + (a : ℂ) • (onRef V * σ * (onRef V)ᴴ)) =
      helstrom V σ + a * (1 - 2 * helstrom V σ) := by
  set W := onRef (β := β) V
  have hWW : W * W = 1 := onRef_mul_self hVV
  have hWWh : Wᴴ * Wᴴ = 1 := by rw [← conjTranspose_mul, hWW, conjTranspose_one]
  have hτ : W * (W * σ * Wᴴ) * Wᴴ = σ := by
    rw [show W * (W * σ * Wᴴ) * Wᴴ = (W * W) * σ * (Wᴴ * Wᴴ) by
      simp only [Matrix.mul_assoc], hWW, hWWh, Matrix.one_mul, Matrix.mul_one]
  have hconj : W * (((1 - a : ℝ) : ℂ) • σ + (a : ℂ) • (W * σ * Wᴴ)) * Wᴴ =
      ((1 - a : ℝ) : ℂ) • (W * σ * Wᴴ) + (a : ℂ) • σ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hτ]
  have hdiff : ((1 - a : ℝ) : ℂ) • σ + (a : ℂ) • (W * σ * Wᴴ) -
      (((1 - a : ℝ) : ℂ) • (W * σ * Wᴴ) + (a : ℂ) • σ) =
      ((1 - 2 * a : ℝ) : ℂ) • (σ - W * σ * Wᴴ) := by
    push_cast; module
  unfold helstrom
  rw [hconj]
  unfold traceDistance
  rw [hdiff, CFC.abs_smul, trace_smul]
  have h12 : ‖((1 - 2 * a : ℝ) : ℂ)‖ = 1 - 2 * a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [h12]
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring

/-- If a Hermitian `O` with `O² = 1` anticommutes with `V ⊗ 1`, then the projector `(1 + O)/2`
tells `ω` from `V ω V†`, and `Λ_V(ω) ≤ (1 - tr(O ω))/2`. -/
theorem helstrom_le_of_anticomm {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {O : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hO : O.IsHermitian) (hOO : O * O = 1)
    (hanti : (onRef V)ᴴ * O * onRef V = -O)
    {ω : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hω : ω.IsHermitian) :
    helstrom V ω ≤ (1 - (O * ω).trace.re) / 2 := by
  have hQ0 : 0 ≤ (1 / 2 : ℂ) • (1 + O) := by
    rw [nonneg_iff_posSemidef]
    simpa using posSemidef_half_one_add hO hOO (s := 1) (by norm_num) (by simp)
  have hQ1 : (1 / 2 : ℂ) • (1 + O) ≤ 1 := by
    rw [Matrix.le_iff, one_sub_half_one_add]
    exact posSemidef_half_one_add hO hOO (by norm_num) (by simp)
  have h := re_trace_mul_sub_le_traceDistance hω (isHermitian_mul_mul_conjTranspose _ hω)
    (trace_onRef_conj hV ω).symm hQ0 hQ1
  have hc : ((1 / 2 : ℂ) • (1 + O) * (onRef V * ω * (onRef V)ᴴ)).trace =
      ((1 / 2 : ℂ) • (1 + (-1 : ℂ) • O) * ω).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, conj_half_one_add hV hanti]
  rw [hc] at h
  have e1 := re_trace_half_one_add_mul O ω 1 (by simp)
  have e2 := re_trace_half_one_add_mul O ω (-1) (by simp)
  rw [one_smul] at e1
  simp only [Complex.one_re, Complex.neg_re, one_mul, neg_mul] at e1 e2
  unfold helstrom
  linarith

end Pauli

section Bell

/-- The entanglement fidelity `⟨Φ⁺|ω|Φ⁺⟩` of a two-qubit state, with `|Φ⁺⟩⟨Φ⁺|` QICLean's
`Matrix.omegaProj 2` (`|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`). It is QICLean's `Matrix.maxEntangledOverlap 2`,
whose module is not among the QICLean modules built for this library. -/
noncomputable def bellFidelity (ω : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  (omegaProj 2 * ω).trace.re

/-- `|Φ⁺⟩⟨Φ⁺| = ¼ (1 + X⊗X - Y⊗Y + Z⊗Z)`. -/
theorem omegaProj_two_eq : omegaProj 2 =
    (1 / 4 : ℂ) • (1 + FinTwo.pauliX ⊗ₖ FinTwo.pauliX +
      (-1 : ℂ) • (FinTwo.pauliY ⊗ₖ FinTwo.pauliY) + FinTwo.pauliZ ⊗ₖ FinTwo.pauliZ) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [FinTwo.pauliX_eq, FinTwo.pauliY_eq, FinTwo.pauliZ_eq]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [omegaProj_apply, omegaVec_apply, kroneckerMap_apply, h] <;> norm_num

/-- Conjugating `A ⊗ B` by `V ⊗ 1` conjugates `A` by `V`. -/
theorem kron_conj_onRef (V A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (onRef (β := Fin 2) V)ᴴ * (A ⊗ₖ B) * onRef V = (Vᴴ * A * V) ⊗ₖ B := by
  rw [onRef, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, one_mul, mul_one]

/-- `(-A) ⊗ B = -(A ⊗ B)`. -/
theorem neg_kron (A B : Matrix (Fin 2) (Fin 2) ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  rw [show -A = (-1 : ℂ) • A by simp, smul_kronecker]; simp

/-- A Kronecker product of involutions is an involution. -/
theorem kron_mul_self {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * A = 1) (hB : B * B = 1) :
    (A ⊗ₖ B) * (A ⊗ₖ B) = 1 := by
  rw [← mul_kronecker_mul, hA, hB, one_kronecker_one]

/-- A Kronecker product of Hermitian matrices is Hermitian. -/
theorem isHermitian_kron {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_kronecker, hA.eq, hB.eq]

/-- `X Y X = -Y`. -/
theorem pX_conj_pY : FinTwo.pauliXᴴ * FinTwo.pauliY * FinTwo.pauliX = -FinTwo.pauliY := by
  rw [FinTwo.pauliX_eq, FinTwo.pauliY_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- `Y Z Y = -Z`. -/
theorem pY_conj_pZ : FinTwo.pauliYᴴ * FinTwo.pauliZ * FinTwo.pauliY = -FinTwo.pauliZ := by
  rw [FinTwo.pauliY_eq, FinTwo.pauliZ_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- `Z X Z = -X`. -/
theorem pZ_conj_pX : FinTwo.pauliZᴴ * FinTwo.pauliX * FinTwo.pauliZ = -FinTwo.pauliX := by
  rw [FinTwo.pauliX_eq, FinTwo.pauliZ_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The **Pauli–Helstrom sum** `Λ_Σ(ρ) = Λ_X(ρ) + Λ_Y(ρ) + Λ_Z(ρ)` of a state of a reference
qubit and a register `β`. -/
noncomputable def pauliSum {β : Type} [Fintype β] [DecidableEq β]
    (ρ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) : ℝ :=
  helstrom FinTwo.pauliX ρ + helstrom FinTwo.pauliY ρ + helstrom FinTwo.pauliZ ρ

/-- **The decoded error bounds the Pauli–Helstrom sum**: for every two-qubit Hermitian `ω` of
trace one, `Λ_X(ω) + Λ_Y(ω) + Λ_Z(ω) ≤ 2 (1 - ⟨Φ⁺|ω|Φ⁺⟩)`. -/
theorem pauliSum_le_two_mul_infidelity {ω : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hω : ω.IsHermitian) (hω1 : ω.trace = 1) : pauliSum ω ≤ 2 * (1 - bellFidelity ω) := by
  have hX := helstrom_le_of_anticomm (β := Fin 2) FinTwo.pauliX_conjTranspose_mul_self
      (O := (-1 : ℂ) • (FinTwo.pauliY ⊗ₖ FinTwo.pauliY))
    (by simpa using (isHermitian_kron pY_herm pY_herm).neg)
    (by rw [smul_mul_smul_comm]; norm_num
        exact kron_mul_self FinTwo.pauliY_mul_self FinTwo.pauliY_mul_self)
    (by rw [Matrix.mul_smul, Matrix.smul_mul, kron_conj_onRef, pX_conj_pY, neg_kron]; simp)
    hω
  have hY := helstrom_le_of_anticomm (β := Fin 2) FinTwo.pauliY_conjTranspose_mul_self
    (O := FinTwo.pauliZ ⊗ₖ FinTwo.pauliZ)
    (isHermitian_kron pZ_herm pZ_herm) (kron_mul_self FinTwo.pauliZ_mul_self FinTwo.pauliZ_mul_self)
    (by rw [kron_conj_onRef, pY_conj_pZ, neg_kron]) hω
  have hZ := helstrom_le_of_anticomm (β := Fin 2) FinTwo.pauliZ_conjTranspose_mul_self
    (O := FinTwo.pauliX ⊗ₖ FinTwo.pauliX)
    (isHermitian_kron pX_herm pX_herm) (kron_mul_self FinTwo.pauliX_mul_self FinTwo.pauliX_mul_self)
    (by rw [kron_conj_onRef, pZ_conj_pX, neg_kron]) hω
  have hF : bellFidelity ω = (1 + ((FinTwo.pauliX ⊗ₖ FinTwo.pauliX) * ω).trace.re - ((FinTwo.pauliY
      ⊗ₖ FinTwo.pauliY) * ω).trace.re +
      ((FinTwo.pauliZ ⊗ₖ FinTwo.pauliZ) * ω).trace.re) / 4 := by
    rw [bellFidelity, omegaProj_two_eq, Matrix.smul_mul, trace_smul, smul_eq_mul]
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, trace_add, trace_smul,
      smul_eq_mul, hω1]
    simp only [Complex.mul_re, Complex.add_re]
    norm_num
    ring
  have hYY : ((-1 : ℂ) • (FinTwo.pauliY ⊗ₖ FinTwo.pauliY) * ω).trace.re
      = -((FinTwo.pauliY ⊗ₖ FinTwo.pauliY) * ω).trace.re := by
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul]; simp
  rw [hYY] at hX
  unfold pauliSum
  rw [hF]
  linarith

end Bell

section Protocol

variable {n : ℕ}

/-- `Λ_Σ` cannot decrease under a channel on the code register. -/
theorem pauliSum_le_idTensorMap {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] {T : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ} (hT : IsKrausCPTP T)
    {ρ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hρ : ρ.IsHermitian) :
    pauliSum ρ ≤ pauliSum (idTensorMap T ρ) := by
  unfold pauliSum
  have h1 := helstrom_le_idTensorMap hT FinTwo.pauliX_conjTranspose_mul_self hρ
  have h2 := helstrom_le_idTensorMap hT FinTwo.pauliY_conjTranspose_mul_self hρ
  have h3 := helstrom_le_idTensorMap hT FinTwo.pauliZ_conjTranspose_mul_self hρ
  linarith

/-- `Λ_V ≥ 0` on states. -/
theorem helstrom_nonneg {β : Type} [Fintype β] [DecidableEq β] {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) {ρ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) : 0 ≤ helstrom V ρ := by
  have hc : (onRef V * ρ * (onRef V)ᴴ).PosSemidef := by
    simpa [Matrix.mul_assoc] using hρ.mul_mul_conjTranspose_same (onRef V)
  have := traceDistance_le_one hρ hc hρ1 ((trace_onRef_conj hV ρ).trans hρ1)
  unfold helstrom
  linarith

/-- `Λ_Σ ≥ 0` on states. -/
theorem pauliSum_nonneg {β : Type} [Fintype β] [DecidableEq β]
    {ρ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    0 ≤ pauliSum ρ := by
  unfold pauliSum
  have := helstrom_nonneg FinTwo.pauliX_conjTranspose_mul_self hρ hρ1
  have := helstrom_nonneg FinTwo.pauliY_conjTranspose_mul_self hρ hρ1
  have := helstrom_nonneg FinTwo.pauliZ_conjTranspose_mul_self hρ hρ1
  linarith

/-- The protocol restarted at time `s`: `K` more steps from the state at time `s`, with the
unitaries shifted by `s`, give the state at time `s + K`. -/
theorem storageState_add (c : ℕ → ℝ) (U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ρ₀ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ) (s : ℕ) :
    ∀ K, storageState c U ρ₀ (s + K) =
      storageState (fun t => c (s + t)) (fun t => U (s + t)) (storageState c U ρ₀ s) K
  | 0 => rfl
  | K + 1 => by
    change idTensorMap (dephN (c (s + K)) n) (idTensorMap (singleKrausMap (U (s + K)))
      (storageState c U ρ₀ (s + K))) = _
    rw [storageState_add c U ρ₀ s K]
    rfl

/-- **The windowed entropy–damage tradeoff** with window `K` (Conjecture `conj:window` of
`docs/new-results/bgh-log-general.tex`): for every state `σ` of the reference qubit and `n`
qubits and all unitaries, if after `K` steps of dephasing `p` the Pauli–Helstrom sum is at most
`lam0`, then these `K` steps raised it by at least `c p K exp(-C E / (p K))`, where `E` is the
entropy they produced. This is a hypothesis, not a theorem: it is open. For `K = 1` it is the
per-step form, which is false for small `p` (note, Proposition `prop:band`). -/
def WindowedTradeoff (n : ℕ) (p c C lam0 : ℝ) (K : ℕ) : Prop :=
  ∀ (V : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), (∀ t, (V t)ᴴ * V t = 1) →
    ∀ σ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ, σ.PosSemidef → σ.trace = 1 →
      pauliSum (storageState (fun _ => 1 - 2 * p) V σ K) ≤ lam0 →
        c * p * K * Real.exp (-(C * (stateEntropy (storageState (fun _ => 1 - 2 * p) V σ K) -
            stateEntropy σ) / (p * K))) ≤
          pauliSum (storageState (fun _ => 1 - 2 * p) V σ K) - pauliSum σ

/-- **Conditional storage-time bound** (`docs/new-results/bgh-log-general.tex`, Theorem
`thm:cond`). Assume the windowed tradeoff `WindowedTradeoff n p c C λ₀ K` (open; not proved).
Run the protocol of `DephasingStorage.storageState` with dephasing `p ∈ (0, 1/2]` for `T = m K`
steps (`m, K ≥ 1`) from `ρ₀`, then a decoder `Dec` to one qubit, and suppose the entanglement
fidelity is at least `1 - ε` with `0 < 2 ε ≤ λ₀`. Then
`T log(c p T / (2 ε)) ≤ C ((n + 1) log 2 - S(ρ₀)) / p`. -/
theorem storage_time_of_tradeoff {p c C lam0 ε : ℝ} {K m : ℕ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 < K) (hm : 0 < m)
    (hQC : WindowedTradeoff n p c C lam0 K)
    {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ} (hρ₀ : ρ₀.PosSemidef)
    (hρ₀1 : ρ₀.trace = 1)
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hDec : IsKrausCPTP Dec) (hε : 0 < ε) (hlam : 2 * ε ≤ lam0)
    (hF : 1 - ε ≤
      bellFidelity (idTensorMap Dec (storageState (fun _ => 1 - 2 * p) U ρ₀ (m * K)))) :
    ((m * K : ℕ) : ℝ) * Real.log (c * p * (m * K : ℕ) / (2 * ε)) ≤
      C * ((n + 1) * Real.log 2 - stateEntropy ρ₀) / p := by
  set ρ := storageState (fun _ => 1 - 2 * p) U ρ₀ with hρdef
  set σ := fun t => idTensorMap (singleKrausMap (U t)) (ρ t) with hσdef
  have hc0 : ∀ t : ℕ, 0 ≤ (fun _ : ℕ => 1 - 2 * p) t := fun _ => by simp only; linarith
  have hc1 : ∀ t : ℕ, (fun _ : ℕ => 1 - 2 * p) t ≤ 1 := fun _ => by simp only; linarith
  have hst := storageState_state hc0 hc1 hU hρ₀ hρ₀1
  have hmid := storageMid_state hc0 hc1 hU hρ₀ hρ₀1
  have hdeph : IsKrausCPTP (dephN (1 - 2 * p) n) :=
    isKrausCPTP_dephN (by linarith) (by linarith) n
  have hm1 : ∀ t, pauliSum (ρ t) ≤ pauliSum (σ t) := fun t =>
    pauliSum_le_idTensorMap (singleKrausMap_isKrausCPTP _ (hU t)) (hst t).1.isHermitian
  have hm2 : ∀ t, pauliSum (σ t) ≤ pauliSum (ρ (t + 1)) := fun t =>
    pauliSum_le_idTensorMap hdeph (hmid t).1.isHermitian
  have hmono : ∀ s t, pauliSum (ρ t) ≤ pauliSum (ρ (t + s)) := by
    intro s
    induction s with
    | zero => intro t; simp
    | succ s ih =>
      intro t
      have := (hm1 (t + s)).trans (hm2 (t + s))
      rw [show t + (s + 1) = t + s + 1 by ring]
      exact (ih t).trans this
  have hdecT := idTensorMapLM_isKrausCPTP (δ := Fin 2) hDec
  have hω : (idTensorMap Dec (ρ (m * K))).PosSemidef := hdecT.map_posSemidef (hst _).1
  have hω1 : (idTensorMap Dec (ρ (m * K))).trace = 1 := by
    change (idTensorMapLM Dec (ρ (m * K))).trace = 1
    rw [hdecT.trace_map, (hst _).2]
  have hfinal : pauliSum (ρ (m * K)) ≤ 2 * ε := by
    have h1 := pauliSum_le_idTensorMap hDec (hst (m * K)).1.isHermitian
    have h2 := pauliSum_le_two_mul_infidelity hω.isHermitian hω1
    linarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hpK : 0 < p * K := mul_pos hp0 hKpos
  have hd : ∀ i ∈ Finset.range m, c * (p * K) * Real.exp
      (-(C * (stateEntropy (ρ ((i + 1) * K)) - stateEntropy (ρ (i * K))) / (p * K))) ≤
      pauliSum (ρ ((i + 1) * K)) - pauliSum (ρ (i * K)) := by
    intro i hi
    have him : i + 1 ≤ m := Finset.mem_range.mp hi
    have hshift := storageState_add (fun _ => 1 - 2 * p) U ρ₀ (i * K) K
    rw [show i * K + K = (i + 1) * K by ring] at hshift
    have hle : pauliSum (ρ ((i + 1) * K)) ≤ lam0 := by
      have := hmono (m * K - (i + 1) * K) ((i + 1) * K)
      rw [show (i + 1) * K + (m * K - (i + 1) * K) = m * K by
        have : (i + 1) * K ≤ m * K := Nat.mul_le_mul_right K him
        omega] at this
      linarith
    have hq := hQC (fun t => U (i * K + t)) (fun t => hU _) (ρ (i * K)) (hst _).1 (hst _).2
      (by rw [← hshift]; exact hle)
    rw [← hshift] at hq
    linarith
  have hsd : ∑ i ∈ Finset.range m, (pauliSum (ρ ((i + 1) * K)) - pauliSum (ρ (i * K))) ≤
      2 * ε := by
    rw [Finset.sum_range_sub (fun i => pauliSum (ρ (i * K)))]
    have := pauliSum_nonneg (hst (0 * K)).1 (hst (0 * K)).2
    linarith
  have hse : ∑ i ∈ Finset.range m,
      (stateEntropy (ρ ((i + 1) * K)) - stateEntropy (ρ (i * K))) ≤
      (n + 1) * Real.log 2 - stateEntropy ρ₀ := by
    rw [Finset.sum_range_sub (fun i => stateEntropy (ρ (i * K)))]
    have := stateEntropy_le_mul_log_two (k := n + 1) (by simp [pow_succ, mul_comm])
      (hst (m * K)).1 (hst (m * K)).2
    push_cast at this
    have h0 : ρ (0 * K) = ρ₀ := by rw [zero_mul]; rfl
    rw [h0]
    linarith
  have hs : ∑ i ∈ Finset.range m, c * (p * K) * Real.exp (-(C / (p * K) *
      (stateEntropy (ρ ((i + 1) * K)) - stateEntropy (ρ (i * K))))) ≤ 2 * ε :=
    (Finset.sum_le_sum fun i hi => by rw [← mul_div_right_comm]; exact hd i hi).trans hsd
  have h := Real.mul_log_le_of_sum_exp_le hm (mul_pos hc hpK) (div_nonneg hC hpK.le)
    (by linarith) hs hse
  have hmK : ((m * K : ℕ) : ℝ) = (m : ℝ) * K := by push_cast; ring
  rw [hmK]
  have e1 : c * p * ((m : ℝ) * K) / (2 * ε) = c * (p * K) * m / (2 * ε) := by ring
  rw [e1]
  have e2 : C * ((n + 1) * Real.log 2 - stateEntropy ρ₀) / p =
      (C / (p * K) * ((n + 1) * Real.log 2 - stateEntropy ρ₀)) * K := by
    field_simp
  rw [e2]
  have := mul_le_mul_of_nonneg_right h hKpos.le
  linarith

end Protocol

end DephasingStorageGeneral
