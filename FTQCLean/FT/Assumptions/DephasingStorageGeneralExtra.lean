/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageGeneral
import FTQCLean.FT.Assumptions.PinskerLogDepth
import FTQCLean.FT.Assumptions.DephasingStorageAchievability
import FTQCLean.FT.Assumptions.DephasingStorageCliffordExtra
import QICLean.Entropy.Relative.RelativeEntropyDataProcessing
import QICLean.Entropy.Relative.RelativeEntropyUnitaryInvariance
import QICLean.Analysis.FunctionalCalculus.CfcKronecker

/-!
# General quantum Pinsker, Pauli–Helstrom geometry, entropy floor, and subgroup decomposition

This module extends `FTQCLean.FT.Assumptions.DephasingStorageGeneral` with the remaining
analytic theorems of `docs/new-results/bgh-log-general.tex` (and general quantum Pinsker's
inequality, completing the open item noted in `FTQCLean.FT.Assumptions.PinskerLogDepth`):

* **General quantum Pinsker** (`quantumPinsker`): `2 * traceDistance ρ σ ^ 2 ≤ D(ρ ‖ σ)` for
  every pair of quantum states `ρ, σ` on a finite index type with `ker σ ⊆ ker ρ`, proved via
  the projector-controlled unitary `U = 1 ⊗ P + X ⊗ (1 - P)`, unitary invariance and
  partial-trace data processing of `quantumRelativeEntropy`, and classical binary Pinsker.
* **Lemma `lem:func`(v)–(vi)**: concavity (`helstrom_concave_sum`, `pauliSum_concave_sum`) and
  Lipschitz continuity (`abs_helstrom_sub_le`, `abs_pauliSum_sub_le`) of `Λ_V` and `Λ_Σ`.
* **Lemma `lem:func`(vii)**: exact single-qubit Bloch formula for `Λ_P` and the separable-state
  floors `pauliSum_ge_of_separable` (`Λ_Σ ≥ (3 - √6) / 2`) and `max_helstrom_ge_of_separable`
  (`max_P Λ_P ≥ (1 - √(2 / 3)) / 2`).
* **Proposition `prop:floor`** (`entropy_floor`): unconditional entropy floor
  `S(Φ σ) - S(σ) ≥ (4 / 9) * p * ((3 - √6) / 2 - λ₀) ^ 2` for `Λ_Σ(σ) ≤ λ₀ < (3 - √6) / 2`.
* **Lemma `lem:dec` & Corollary `cor:exact`**: subgroup decomposition of the dephasing layer `Φ`,
  exact values `μ_G = 2 μ_{|F|}` (pair subgroup) and `μ_G = (2 p)^{|S|}` (coordinate subgroup),
  `helstrom_dephN_sub_ge_of_subgroup`, `pauliSum_dephN_sub_ge_of_subgroup`, and
  `helstrom_dephN_sub_ge_of_exact_logical`.
* **Lemma `lem:func`(viii)** (`helstrom_frameState_eq_lam`): exact equality `Λ_V(ρ) = lam t P`
  on orthonormal stabilizer frame states.
* **Corollary `cor:theta`** (`storage_time_theta_upper`): conditional upper bound
  `T ≤ A n / (p log (n / ε)) + K` for arbitrary `T` from `WindowedTradeoff`.
-/

open Matrix Finset Real
open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace DephasingStorageGeneral

open DephasingStorage EntropyFresh

/-! ### Variational properties of `traceDistance` and Lemma `lem:func`(v)–(vi) -/

section TraceDistanceProps

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For equal-trace Hermitian matrices `ρ, σ`, the Jordan positive-part support projector `P`
attains `traceDistance ρ σ = Re tr (P (ρ - σ))`. -/
theorem re_trace_posPartSupportProj_mul_sub {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (ht : ρ.trace = σ.trace) :
    ((hρ.sub hσ).posPartSupportProj * (ρ - σ)).trace.re = traceDistance ρ σ := by
  have hY := hρ.sub hσ
  rw [hY.posPartSupportProj_mul_self]
  exact (re_trace_posPart_eq_traceDistance hρ hσ ht).1

/-- **Triangle inequality** for `traceDistance` on equal-trace Hermitian matrices. -/
theorem traceDistance_triangle {ρ τ σ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (hτ : τ.IsHermitian) (hσ : σ.IsHermitian)
    (ht₁ : ρ.trace = τ.trace) (ht₂ : τ.trace = σ.trace) :
    traceDistance ρ σ ≤ traceDistance ρ τ + traceDistance τ σ := by
  set P := (hρ.sub hσ).posPartSupportProj
  have hP0 : 0 ≤ P := nonneg_iff_posSemidef.mpr (hρ.sub hσ).posPartSupportProj_posSemidef
  have hP1 : P ≤ 1 := (hρ.sub hσ).posPartSupportProj_le_one
  have h1 := re_trace_mul_sub_le_traceDistance hρ hτ ht₁ hP0 hP1
  have h2 := re_trace_mul_sub_le_traceDistance hτ hσ ht₂ hP0 hP1
  have hEq : traceDistance ρ σ = (P * ρ).trace.re - (P * σ).trace.re := by
    rw [← re_trace_posPartSupportProj_mul_sub hρ hσ (ht₁.trans ht₂), Matrix.mul_sub,
      trace_sub, Complex.sub_re]
  linarith

/-- **Joint convexity** of `traceDistance` over finite nonnegative weighted sums of equal-trace
Hermitian pairs. -/
theorem traceDistance_convex_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ρ σ : ι → Matrix m m ℂ)
    (hρ : ∀ i ∈ s, (ρ i).IsHermitian) (hσ : ∀ i ∈ s, (σ i).IsHermitian)
    (ht : ∀ i ∈ s, (ρ i).trace = (σ i).trace) :
    traceDistance (∑ i ∈ s, (w i : ℂ) • ρ i) (∑ i ∈ s, (w i : ℂ) • σ i) ≤
      ∑ i ∈ s, w i * traceDistance (ρ i) (σ i) := by
  have hρS : (∑ i ∈ s, (w i : ℂ) • ρ i).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hρ i hi).eq]
  have hσS : (∑ i ∈ s, (w i : ℂ) • σ i).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hσ i hi).eq]
  have htS : (∑ i ∈ s, (w i : ℂ) • ρ i).trace =
      (∑ i ∈ s, (w i : ℂ) • σ i).trace := by
    simp only [trace_sum, trace_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [ht i hi]
  set P := (hρS.sub hσS).posPartSupportProj
  have hP0 : 0 ≤ P := nonneg_iff_posSemidef.mpr (hρS.sub hσS).posPartSupportProj_posSemidef
  have hP1 : P ≤ 1 := (hρS.sub hσS).posPartSupportProj_le_one
  rw [← re_trace_posPartSupportProj_mul_sub hρS hσS htS]
  change (P * (∑ i ∈ s, (w i : ℂ) • ρ i - ∑ i ∈ s, (w i : ℂ) • σ i)).trace.re ≤ _
  rw [← Finset.sum_sub_distrib, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← smul_sub, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_sub, trace_sub, Complex.sub_re]
  exact mul_le_mul_of_nonneg_left
    (re_trace_mul_sub_le_traceDistance (hρ i hi) (hσ i hi) (ht i hi) hP0 hP1) (hw i hi)

/-- **Unitary invariance** of `traceDistance` for equal-trace Hermitian matrices. -/
theorem traceDistance_conj_unitary {U : Matrix m m ℂ} (hU : Uᴴ * U = 1)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (ht : ρ.trace = σ.trace) :
    traceDistance (U * ρ * Uᴴ) (U * σ * Uᴴ) = traceDistance ρ σ := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hle : ∀ {A B W : Matrix m m ℂ}, Wᴴ * W = 1 → A.IsHermitian → B.IsHermitian →
      A.trace = B.trace → traceDistance (W * A * Wᴴ) (W * B * Wᴴ) ≤ traceDistance A B := by
    intro A B W hW hA hB htr
    have hWA : (W * A * Wᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose W hA
    have hWB : (W * B * Wᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose W hB
    have hWtr : (W * A * Wᴴ).trace = (W * B * Wᴴ).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul,
        trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul, htr]
    set P := (hWA.sub hWB).posPartSupportProj
    have hP0 : P.PosSemidef := (hWA.sub hWB).posPartSupportProj_posSemidef
    have hP1 : (1 - P).PosSemidef := Matrix.le_iff.mp (hWA.sub hWB).posPartSupportProj_le_one
    set Q := Wᴴ * P * W
    have hQ0 : 0 ≤ Q := nonneg_iff_posSemidef.mpr (hP0.conjTranspose_mul_mul_same W)
    have hQ1 : Q ≤ 1 := by
      rw [Matrix.le_iff]
      have : 1 - Q = Wᴴ * (1 - P) * W := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hW]
      rw [this]
      exact hP1.conjTranspose_mul_mul_same W
    rw [← re_trace_posPartSupportProj_mul_sub hWA hWB hWtr, Matrix.mul_sub, trace_sub,
      Complex.sub_re]
    have hc : ∀ X : Matrix m m ℂ, (P * (W * X * Wᴴ)).trace = (Q * X).trace := fun X => by
      rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [hc A, hc B]
    exact re_trace_mul_sub_le_traceDistance hA hB htr hQ0 hQ1
  refine le_antisymm (hle hU hρ hσ ht) ?_
  have h1 := hle (W := Uᴴ) (by simpa [conjTranspose_conjTranspose] using hU')
    (isHermitian_mul_mul_conjTranspose U hρ) (isHermitian_mul_mul_conjTranspose U hσ) (by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
        trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, ht])
  have hback : ∀ X : Matrix m m ℂ, Uᴴ * (U * X * Uᴴ) * (Uᴴ)ᴴ = X := fun X => by
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.mul_assoc, hU, Matrix.mul_one]
  rwa [hback ρ, hback σ] at h1

end TraceDistanceProps

section FuncV_VI

variable {β : Type} [Fintype β] [DecidableEq β]

/-- **Lemma `lem:func`(v)**: concavity of `Λ_V` over finite convex mixtures
(`docs/new-results/bgh-log-general.tex`). -/
theorem helstrom_concave_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    (ρ : ι → Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (hρ : ∀ i ∈ s, (ρ i).IsHermitian) :
    ∑ i ∈ s, w i * helstrom V (ρ i) ≤ helstrom V (∑ i ∈ s, (w i : ℂ) • ρ i) := by
  have hconj : onRef V * (∑ i ∈ s, (w i : ℂ) • ρ i) * (onRef V)ᴴ =
      ∑ i ∈ s, (w i : ℂ) • (onRef V * ρ i * (onRef V)ᴴ) := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hconv := traceDistance_convex_sum s w hw ρ (fun i => onRef V * ρ i * (onRef V)ᴴ)
    hρ (fun i hi => isHermitian_mul_mul_conjTranspose _ (hρ i hi))
    (fun i _ => (trace_onRef_conj hV (ρ i)).symm)
  unfold helstrom
  rw [hconj]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  have hdiv : ∑ i ∈ s, w i * (traceDistance (ρ i) (onRef V * ρ i * (onRef V)ᴴ) / 2) =
      (∑ i ∈ s, w i * traceDistance (ρ i) (onRef V * ρ i * (onRef V)ᴴ)) / 2 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiv]
  linarith

/-- Binary concavity of `Λ_V` (Lemma `lem:func`(v)). -/
theorem helstrom_concave {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {ρ τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hρ : ρ.IsHermitian) (hτ : τ.IsHermitian) :
    t * helstrom V ρ + (1 - t) * helstrom V τ ≤
      helstrom V ((t : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • τ) := by
  let w : Fin 2 → ℝ := fun i => if i = 0 then t else 1 - t
  let f : Fin 2 → Matrix (Fin 2 × β) (Fin 2 × β) ℂ := fun i => if i = 0 then ρ else τ
  have h := helstrom_concave_sum (Finset.univ : Finset (Fin 2)) w
    (fun i _ => by fin_cases i <;> simp [w] <;> linarith)
    (by rw [Fin.sum_univ_two]; simp [w]) hV f
    (fun i _ => by fin_cases i <;> simpa [f])
  have h1 : ∑ i : Fin 2, w i * helstrom V (f i) =
      t * helstrom V ρ + (1 - t) * helstrom V τ := by
    rw [Fin.sum_univ_two]; simp [w, f]
  have h2 : ∑ i : Fin 2, (w i : ℂ) • f i = (t : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • τ := by
    rw [Fin.sum_univ_two]; simp [w, f]
  rwa [h1, h2] at h

/-- **Lemma `lem:func`(v)**: concavity of `Λ_Σ` over finite convex mixtures. -/
theorem pauliSum_concave_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (ρ : ι → Matrix (Fin 2 × β) (Fin 2 × β) ℂ) (hρ : ∀ i ∈ s, (ρ i).IsHermitian) :
    ∑ i ∈ s, w i * pauliSum (ρ i) ≤ pauliSum (∑ i ∈ s, (w i : ℂ) • ρ i) := by
  have hX := helstrom_concave_sum s w hw hw1 FinTwo.pauliX_conjTranspose_mul_self ρ hρ
  have hY := helstrom_concave_sum s w hw hw1 FinTwo.pauliY_conjTranspose_mul_self ρ hρ
  have hZ := helstrom_concave_sum s w hw hw1 FinTwo.pauliZ_conjTranspose_mul_self ρ hρ
  unfold pauliSum
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

/-- Binary concavity of `Λ_Σ` (Lemma `lem:func`(v)). -/
theorem pauliSum_concave {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {ρ τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hρ : ρ.IsHermitian) (hτ : τ.IsHermitian) :
    t * pauliSum ρ + (1 - t) * pauliSum τ ≤
      pauliSum ((t : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • τ) := by
  have hX := helstrom_concave FinTwo.pauliX_conjTranspose_mul_self ht0 ht1 hρ hτ
  have hY := helstrom_concave FinTwo.pauliY_conjTranspose_mul_self ht0 ht1 hρ hτ
  have hZ := helstrom_concave FinTwo.pauliZ_conjTranspose_mul_self ht0 ht1 hρ hτ
  unfold pauliSum
  linarith

/-- **Lemma `lem:func`(vi)**: `|Λ_V(ρ) - Λ_V(τ)| ≤ δ(ρ, τ) = ½ ‖ρ - τ‖₁`
(`docs/new-results/bgh-log-general.tex`). -/
theorem abs_helstrom_sub_le {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {ρ τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hρ : ρ.IsHermitian) (hτ : τ.IsHermitian)
    (ht : ρ.trace = τ.trace) :
    |helstrom V ρ - helstrom V τ| ≤ traceDistance ρ τ := by
  set W := onRef (β := β) V
  have hW : Wᴴ * W = 1 := onRef_conjTranspose_mul hV
  have htr : ∀ X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ, (W * X * Wᴴ).trace = X.trace :=
    trace_onRef_conj hV
  have hdir : ∀ {A B : Matrix (Fin 2 × β) (Fin 2 × β) ℂ},
      A.IsHermitian → B.IsHermitian → A.trace = B.trace →
      traceDistance A (W * A * Wᴴ) ≤
        traceDistance B (W * B * Wᴴ) + 2 * traceDistance A B := by
    intro A B hA hB hab
    have h1 := traceDistance_triangle hA hB (isHermitian_mul_mul_conjTranspose W hA)
      hab (by rw [htr, hab])
    have h2 := traceDistance_triangle hB (isHermitian_mul_mul_conjTranspose W hB)
      (isHermitian_mul_mul_conjTranspose W hA) (htr B).symm (by rw [htr, htr, hab])
    have h3 : traceDistance (W * B * Wᴴ) (W * A * Wᴴ) = traceDistance A B := by
      rw [traceDistance_conj_unitary hW hB hA hab.symm, traceDistance_comm]
    linarith
  have h1 := hdir hρ hτ ht
  have h2 := hdir hτ hρ ht.symm
  rw [traceDistance_comm τ ρ] at h2
  unfold helstrom
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma `lem:func`(vi)**: `|Λ_Σ(ρ) - Λ_Σ(τ)| ≤ 3 δ(ρ, τ) = (3 / 2) ‖ρ - τ‖₁`
(`docs/new-results/bgh-log-general.tex`). -/
theorem abs_pauliSum_sub_le {ρ τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ}
    (hρ : ρ.IsHermitian) (hτ : τ.IsHermitian) (ht : ρ.trace = τ.trace) :
    |pauliSum ρ - pauliSum τ| ≤ 3 * traceDistance ρ τ := by
  have hX := abs_helstrom_sub_le FinTwo.pauliX_conjTranspose_mul_self hρ hτ ht
  have hY := abs_helstrom_sub_le FinTwo.pauliY_conjTranspose_mul_self hρ hτ ht
  have hZ := abs_helstrom_sub_le FinTwo.pauliZ_conjTranspose_mul_self hρ hτ ht
  unfold pauliSum
  rw [abs_le] at hX hY hZ ⊢
  constructor <;> linarith

end FuncV_VI

/-! ### General quantum Pinsker's inequality -/

section QuantumPinsker

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The single-qubit projector `|0⟩⟨0|`. -/
private def ket0Bra0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)

private lemma log_embedZero {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    CFC.log (ket0Bra0 ⊗ₖ A) = ket0Bra0 ⊗ₖ CFC.log A := by
  set UA : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ) with hUA
  set ev : m → ℝ := hA.eigenvalues
  set U : Matrix (Fin 2 × m) (Fin 2 × m) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ UA
  have hUmem : U ∈ unitary (Matrix (Fin 2 × m) (Fin 2 × m) ℂ) :=
    Matrix.kronecker_mem_unitary (one_mem _) hA.eigenvectorUnitary.property
  let Uu : unitary (Matrix (Fin 2 × m) (Fin 2 × m) ℂ) := ⟨U, hUmem⟩
  have hUstar : star U = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ star UA := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← Matrix.star_eq_conjTranspose]
  set g : Fin 2 × m → ℝ := fun p => if p.1 = 0 then ev p.2 else 0
  set D : Matrix (Fin 2 × m) (Fin 2 × m) ℂ := Matrix.diagonal fun p => (g p : ℂ)
  have hDherm : D.IsHermitian := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [D, conjTranspose_apply]
    · simp [D, conjTranspose_apply, hpq, Ne.symm hpq]
  have hD_eq : ket0Bra0 ⊗ₖ Matrix.diagonal (fun k => (ev k : ℂ)) = D := by
    ext ⟨i, x⟩ ⟨j, y⟩
    by_cases hix : (i, x) = (j, y)
    · rcases Prod.mk.inj hix with ⟨rfl, rfl⟩
      fin_cases i <;> simp [ket0Bra0, D, g, kroneckerMap_apply]
    · simp only [D, Matrix.diagonal_apply_ne _ hix, kroneckerMap_apply, ket0Bra0,
        Matrix.single_apply, Matrix.diagonal_apply]
      by_cases hi : i = 0 ∧ j = 0
      · rcases hi with ⟨rfl, rfl⟩
        have hxy : x ≠ y := fun h => hix (by rw [h])
        simp [hxy]
      · rw [ite_eq_right (fun h => hi ⟨h.1.symm, h.2.symm⟩), zero_mul]
  have hconj : ket0Bra0 ⊗ₖ A = U * D * star U := by
    rw [← hD_eq, hUstar, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    congr 1
    exact hA.spectral_form
  have hlogD : CFC.log D = ket0Bra0 ⊗ₖ Matrix.diagonal (fun k => (Real.log (ev k) : ℂ)) := by
    rw [CFC.log, Matrix.cfc_diagonal g Real.log ((Set.finite_range g).continuousOn Real.log)]
    ext ⟨i, x⟩ ⟨j, y⟩
    by_cases hix : (i, x) = (j, y)
    · rcases Prod.mk.inj hix with ⟨rfl, rfl⟩
      fin_cases i <;> simp [ket0Bra0, g, kroneckerMap_apply]
    · simp only [Matrix.diagonal_apply_ne _ hix, kroneckerMap_apply, ket0Bra0,
        Matrix.single_apply, Matrix.diagonal_apply]
      by_cases hi : i = 0 ∧ j = 0
      · rcases hi with ⟨rfl, rfl⟩
        have hxy : x ≠ y := fun h => hix (by rw [h])
        simp [hxy]
      · rw [ite_eq_right (fun h => hi ⟨h.1.symm, h.2.symm⟩), zero_mul]
  have hlogA : CFC.log A = UA * Matrix.diagonal (fun k => (Real.log (ev k) : ℂ)) * star UA := by
    rw [CFC.log, hA.cfc_eq, hA.cfc_form]
  rw [hconj, CFC.log, Matrix.cfc_conj_unitary hDherm Real.log Uu]
  change U * CFC.log D * star U = _
  rw [hlogD, hUstar, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    hlogA]

/-- `D(|0⟩⟨0| ⊗ ρ ‖ |0⟩⟨0| ⊗ σ) = D(ρ ‖ σ)` for all Hermitian `ρ, σ` (no `PosDef` needed). -/
theorem quantumRelativeEntropy_single_zero_kronecker {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    quantumRelativeEntropy (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ ρ)
      (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ σ) =
      quantumRelativeEntropy ρ σ := by
  change quantumRelativeEntropy (ket0Bra0 ⊗ₖ ρ) (ket0Bra0 ⊗ₖ σ) = _
  have hsub : ket0Bra0 ⊗ₖ CFC.log ρ - ket0Bra0 ⊗ₖ CFC.log σ =
      ket0Bra0 ⊗ₖ (CFC.log ρ - CFC.log σ) := by
    ext ⟨i, x⟩ ⟨j, y⟩; simp [kroneckerMap_apply, mul_sub]
  rw [quantumRelativeEntropy, quantumRelativeEntropy, log_embedZero hρ, log_embedZero hσ,
    hsub, ← mul_kronecker_mul]
  have h00 : ket0Bra0 * ket0Bra0 = ket0Bra0 := by simp [ket0Bra0, single_mul_single_same]
  have htr : ket0Bra0.trace = 1 := by simp [ket0Bra0, trace_single_eq_same]
  rw [h00, trace_kronecker, htr, one_mul]

/-- The Hermitian unitary `U = 1 ⊗ P + X ⊗ (1 - P)` implementing `{P, 1 - P}` on an ancilla. -/
private noncomputable def projMeasUnitary (P : Matrix m m ℂ) :
    Matrix (Fin 2 × m) (Fin 2 × m) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P + FinTwo.pauliX ⊗ₖ (1 - P)

omit [Fintype m] in
private lemma projMeasUnitary_herm {P : Matrix m m ℂ} (hPh : P.IsHermitian) :
    (projMeasUnitary P)ᴴ = projMeasUnitary P := by
  unfold projMeasUnitary
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_sub, conjTranspose_one, hPh.eq, pX_herm.eq]

private lemma projMeasUnitary_mul_self {P : Matrix m m ℂ} (hPP : P * P = P) :
    projMeasUnitary P * projMeasUnitary P = 1 := by
  unfold projMeasUnitary
  have h10 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have h01 : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have h11 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.mul_sub, Matrix.mul_one, h01, sub_zero]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    hPP, h10, h01, h11, FinTwo.pauliX_mul_self, Matrix.one_mul, kronecker_zero, kronecker_zero,
    add_zero, zero_add, ← kronecker_add, add_sub_cancel, one_kronecker_one]

private lemma partialTraceRight_projMeasUnitary_conj {P : Matrix m m ℂ}
    (hPh : P.IsHermitian) (hPP : P * P = P) (X : Matrix m m ℂ) :
    partialTraceRight
      (projMeasUnitary P * (ket0Bra0 ⊗ₖ X) * (projMeasUnitary P)ᴴ) =
      Matrix.diagonal ![(P * X).trace, ((1 - P) * X).trace] := by
  rw [projMeasUnitary_herm hPh]
  unfold projMeasUnitary
  have h10 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have h01 : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have h11 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.mul_sub, Matrix.mul_one, h01, sub_zero]
  have hX0 : FinTwo.pauliX * ket0Bra0 = Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) := by
    rw [FinTwo.pauliX_eq, ket0Bra0]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.single_apply]
  have h0X : ket0Bra0 * FinTwo.pauliX = Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
    rw [FinTwo.pauliX_eq, ket0Bra0]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.single_apply]
  have hX0X : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) * FinTwo.pauliX =
      Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
    rw [FinTwo.pauliX_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.single_apply]
  have hexp :
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P + FinTwo.pauliX ⊗ₖ (1 - P)) *
        (ket0Bra0 ⊗ₖ X) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P + FinTwo.pauliX ⊗ₖ (1 - P)) =
      ket0Bra0 ⊗ₖ (P * X * P) +
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) ⊗ₖ (P * X * (1 - P)) +
      Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ ((1 - P) * X * P) +
      Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) ⊗ₖ ((1 - P) * X * (1 - P)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, hX0, h0X, hX0X]
    abel
  rw [hexp]
  have hpt : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix m m ℂ),
      partialTraceRight (A ⊗ₖ B) = B.trace • A := fun A B => by
    ext i j
    simp [partialTraceRight_apply, kroneckerMap_apply, Matrix.trace, Finset.mul_sum, mul_comm]
  simp only [partialTraceRight_add, hpt]
  have ht00 : (P * X * P).trace = (P * X).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hPP]
  have ht01 : (P * X * (1 - P)).trace = 0 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, h01, Matrix.zero_mul, trace_zero]
  have ht10 : ((1 - P) * X * P).trace = 0 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, h10, Matrix.zero_mul, trace_zero]
  have ht11 : ((1 - P) * X * (1 - P)).trace = ((1 - P) * X).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, h11]
  rw [ht00, ht01, ht10, ht11, zero_smul, zero_smul, add_zero, add_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ket0Bra0]

private lemma quantumRelativeEntropy_diagonal_fin_two (p q : Fin 2 → ℝ) :
    quantumRelativeEntropy (Matrix.diagonal fun k => (p k : ℂ))
      (Matrix.diagonal fun k => (q k : ℂ)) =
      ∑ k : Fin 2, (p k * Real.log (p k) - p k * Real.log (q k)) := by
  rw [quantumRelativeEntropy, CFC.log, CFC.log,
    cfc_diagonal p Real.log ((Set.finite_range p).continuousOn _),
    cfc_diagonal q Real.log ((Set.finite_range q).continuousOn _),
    diagonal_sub, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

omit [DecidableEq m] in
private lemma proj_trace_real_of_posSemidef {P X : Matrix m m ℂ}
    (hPh : P.IsHermitian) (hPP : P * P = P) (hX : X.PosSemidef) :
    (((P * X).trace.re : ℝ) : ℂ) = (P * X).trace ∧ 0 ≤ (P * X).trace.re := by
  have hPX : (P * X * P).PosSemidef := by
    simpa [hPh.eq] using hX.mul_mul_conjTranspose_same P
  have htr : (P * X).trace = (P * X * P).trace := by
    rw [trace_mul_comm (P * X) P, ← Matrix.mul_assoc, hPP]
  have hnn := Complex.nonneg_iff.mp hPX.trace_nonneg
  rw [htr]
  exact ⟨Complex.ext rfl (by simp [hnn.2]), hnn.1⟩

omit [DecidableEq m] in
private lemma proj_trace_zero_of_ker_subset {P ρ σ : Matrix m m ℂ}
    (hPh : P.IsHermitian) (hPP : P * P = P) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) (hb : (P * σ).trace.re = 0) :
    (P * ρ).trace.re = 0 := by
  classical
  have hPσ : (P * σ * P).PosSemidef := by
    simpa [hPh.eq] using hσ.mul_mul_conjTranspose_same P
  have htr0 : (P * σ * P).trace = 0 := by
    have h1 := proj_trace_real_of_posSemidef hPh hPP hσ
    rw [trace_mul_comm (P * σ) P, ← Matrix.mul_assoc, hPP, ← h1.1, hb, Complex.ofReal_zero]
  have hPσ0 : P * σ * P = 0 := hPσ.trace_eq_zero_iff.mp htr0
  have hσPv : ∀ v : m → ℂ, σ *ᵥ (P *ᵥ v) = 0 := fun v => by
    rw [← hσ.dotProduct_mulVec_zero_iff]
    have hdot : star (P *ᵥ v) ⬝ᵥ (σ *ᵥ (P *ᵥ v)) =
        star v ⬝ᵥ ((P * σ * P) *ᵥ v) := by
      rw [Matrix.star_mulVec, hPh.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hdot, hPσ0, Matrix.zero_mulVec, dotProduct_zero]
  have hPρ0 : P * ρ * P = 0 := by
    ext i j
    have hv := hsupp (P *ᵥ Pi.single j 1) (hσPv (Pi.single j 1))
    have hcol : (P * ρ * P) *ᵥ Pi.single j 1 = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    simpa [Matrix.mulVec_single] using congrFun hcol i
  have hPPρ : P * ρ = P * (P * ρ) := by rw [← Matrix.mul_assoc, hPP]
  rw [hPPρ, trace_mul_comm P (P * ρ), hPρ0, trace_zero, Complex.zero_re]

/-- **General quantum Pinsker's inequality**: for every pair of quantum states `ρ, σ` on a
finite index type `m` with `ker σ ⊆ ker ρ`,
`2 * traceDistance ρ σ ^ 2 ≤ quantumRelativeEntropy ρ σ`
(equivalently `½ ‖ρ - σ‖₁² ≤ D(ρ ‖ σ)`). -/
theorem quantumPinsker {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    2 * traceDistance ρ σ ^ 2 ≤ quantumRelativeEntropy ρ σ := by
  have hne : Nonempty m := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Matrix.trace, Finset.univ_eq_empty] at hρ1
  set P := (hρ.isHermitian.sub hσ.isHermitian).posPartSupportProj
  have hPh : P.IsHermitian :=
    (hρ.isHermitian.sub hσ.isHermitian).posPartSupportProj_posSemidef.isHermitian
  have hPP : P * P = P :=
    (hρ.isHermitian.sub hσ.isHermitian).posPartSupportProj_mul_posPartSupportProj
  have h1Ph : (1 - P).IsHermitian := (isHermitian_one).sub hPh
  have h01 : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have h1PP : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.mul_sub, Matrix.mul_one, h01, sub_zero]
  set a := (P * ρ).trace.re
  set b := (P * σ).trace.re
  have ha_real := proj_trace_real_of_posSemidef hPh hPP hρ
  have hb_real := proj_trace_real_of_posSemidef hPh hPP hσ
  have ha'_real := proj_trace_real_of_posSemidef h1Ph h1PP hρ
  have hb'_real := proj_trace_real_of_posSemidef h1Ph h1PP hσ
  have ha' : ((1 - P) * ρ).trace.re = 1 - a := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hρ1, Complex.sub_re, Complex.one_re]
  have hb' : ((1 - P) * σ).trace.re = 1 - b := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hσ1, Complex.sub_re, Complex.one_re]
  have htd : traceDistance ρ σ = a - b := by
    rw [← re_trace_posPartSupportProj_mul_sub hρ.isHermitian hσ.isHermitian
      (hρ1.trans hσ1.symm), Matrix.mul_sub, trace_sub, Complex.sub_re]
  -- Handle boundary cases `b = 0` and `b = 1` via `ker σ ⊆ ker ρ`.
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := proj_trace_zero_of_ker_subset hPh hPP hσ hsupp hb0
    rw [htd, ha0, hb0, sub_self]; norm_num
    exact quantumRelativeEntropy_nonneg_general hρ hρ1 hσ hσ1 hsupp
  · by_cases hb1 : b = 1
    · have hb'0 : ((1 - P) * σ).trace.re = 0 := by linarith [hb']
      have ha'0 : ((1 - P) * ρ).trace.re = 0 :=
        proj_trace_zero_of_ker_subset h1Ph h1PP hσ hsupp hb'0
      have ha1 : a = 1 := by linarith [ha']
      rw [htd, ha1, hb1, sub_self]; norm_num
      exact quantumRelativeEntropy_nonneg_general hρ hρ1 hσ hσ1 hsupp
    · have hb_pos : 0 < b := lt_of_le_of_ne hb_real.2 (Ne.symm hb0)
      have hb'_pos : 0 < 1 - b := by
        have hle : 0 ≤ 1 - b := by linarith [hb'_real.2, hb']
        exact lt_of_le_of_ne hle (by intro h; exact hb1 (by linarith))
      -- Classical binary Pinsker on `Fin 2`.
      set pv : Fin 2 → ℝ := ![a, 1 - a]
      set qv : Fin 2 → ℝ := ![b, 1 - b]
      have hpv0 : ∀ k, 0 ≤ pv k := fun k => by
        fin_cases k
        · exact ha_real.2
        · simp [pv]; linarith [ha'_real.2, ha']
      have hqv0 : ∀ k, 0 < qv k := fun k => by
        fin_cases k
        · exact hb_pos
        · exact hb'_pos
      have hpv1 : ∑ k, pv k = 1 := by rw [Fin.sum_univ_two]; simp [pv]
      have hqv1 : ∑ k, qv k = 1 := by rw [Fin.sum_univ_two]; simp [qv]
      have hcl := PinskerLogDepth.sq_sum_abs_sub_le hpv0 hqv0 hpv1 hqv1
      have hsum_abs : (∑ k, |pv k - qv k|) = 2 * |a - b| := by
        rw [Fin.sum_univ_two]
        simp only [pv, qv, Matrix.cons_val_zero, Matrix.cons_val_one]
        have : (1 - a) - (1 - b) = -(a - b) := by ring
        rw [this, abs_neg]; ring
      have hkl_eq :
          ∑ k : Fin 2, pv k * Real.log (pv k / qv k) =
            ∑ k : Fin 2, (pv k * Real.log (pv k) - pv k * Real.log (qv k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rcases (hpv0 k).eq_or_lt with hk0 | hkpos
        · rw [← hk0]; simp
        · rw [Real.log_div hkpos.ne' (hqv0 k).ne', mul_sub]
      -- Data processing: `D(diag pv ‖ diag qv) ≤ D(ρ ‖ σ)` via `U = projMeasUnitary P`.
      have hE0_psd : ket0Bra0.PosSemidef := by
        have : ket0Bra0 = vecMulVec ![1, 0] (star ![1, 0]) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ket0Bra0, vecMulVec]
        rw [this]; exact posSemidef_vecMulVec_self_star _
      set Umat := projMeasUnitary P
      have hUmem : Umat ∈ unitary (Matrix (Fin 2 × m) (Fin 2 × m) ℂ) := by
        rw [Unitary.mem_iff]
        have hs : star Umat = Umat := projMeasUnitary_herm hPh
        rw [hs, projMeasUnitary_mul_self hPP]; exact ⟨rfl, rfl⟩
      let U : unitary (Matrix (Fin 2 × m) (Fin 2 × m) ℂ) := ⟨Umat, hUmem⟩
      set ρ' := Umat * (ket0Bra0 ⊗ₖ ρ) * Umatᴴ
      set σ' := Umat * (ket0Bra0 ⊗ₖ σ) * Umatᴴ
      have hρ'_psd : ρ'.PosSemidef := (hE0_psd.kronecker hρ).mul_mul_conjTranspose_same Umat
      have hσ'_psd : σ'.PosSemidef := (hE0_psd.kronecker hσ).mul_mul_conjTranspose_same Umat
      have hsupp' : ∀ v : Fin 2 × m → ℂ, σ' *ᵥ v = 0 → ρ' *ᵥ v = 0 := by
        intro v hv
        let w : Fin 2 × m → ℂ := Umatᴴ *ᵥ v
        have hE0σw : (ket0Bra0 ⊗ₖ σ) *ᵥ w = 0 := by
          have h1 : Umat *ᵥ ((ket0Bra0 ⊗ₖ σ) *ᵥ w) = 0 := by
            rw [Matrix.mulVec_mulVec]
            change (Umat * (ket0Bra0 ⊗ₖ σ)) *ᵥ (Umatᴴ *ᵥ v) = 0
            rw [Matrix.mulVec_mulVec]
            exact hv
          have h2 := congrArg (Umat.mulVec) h1
          rw [Matrix.mulVec_mulVec, projMeasUnitary_mul_self hPP, Matrix.one_mulVec,
            Matrix.mulVec_zero] at h2
          exact h2
        have hk_mul : ∀ (A : Matrix m m ℂ) (u : Fin 2 × m → ℂ) (i : Fin 2) (y : m),
            ((ket0Bra0 ⊗ₖ A) *ᵥ u) (i, y) = if i = 0 then (A *ᵥ fun x => u (0, x)) y else 0 := by
          intro A u i y
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
            ket0Bra0, Matrix.single_apply, Fin.sum_univ_two]
          fin_cases i <;> simp
        have hσw0 : σ *ᵥ (fun x => w (0, x)) = 0 := by
          ext y
          have h0 := congrFun hE0σw (0, y)
          rwa [hk_mul σ w 0 y, ite_eq_left rfl] at h0
        have hρw0 : ρ *ᵥ (fun x => w (0, x)) = 0 := hsupp _ hσw0
        have hE0ρw : (ket0Bra0 ⊗ₖ ρ) *ᵥ w = 0 := by
          ext ⟨i, y⟩
          rw [hk_mul ρ w i y]
          split_ifs
          · exact congrFun hρw0 y
          · rfl
        have h3 := congrArg (Umat.mulVec) hE0ρw
        rw [Matrix.mulVec_zero] at h3
        change (Umat * (ket0Bra0 ⊗ₖ ρ) * Umatᴴ) *ᵥ v = 0
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact h3
      have hdp := Matrix.quantumRelativeEntropy_partialTraceRight_le_general_support
        hρ'_psd hσ'_psd hsupp'
      have hdiag_eq : ∀ (X : Matrix m m ℂ) (f : Fin 2 → ℝ),
          (P * X).trace = (f 0 : ℂ) → ((1 - P) * X).trace = (f 1 : ℂ) →
          Matrix.diagonal ![(P * X).trace, ((1 - P) * X).trace] =
            Matrix.diagonal fun k => (f k : ℂ) := by
        intro X f h0 h1
        congr 1; funext k; fin_cases k
        · exact h0
        · exact h1
      have hptρ : ρ'.partialTraceRight = Matrix.diagonal fun k => (pv k : ℂ) := by
        change partialTraceRight (projMeasUnitary P * (ket0Bra0 ⊗ₖ ρ) * (projMeasUnitary P)ᴴ) = _
        rw [partialTraceRight_projMeasUnitary_conj hPh hPP ρ]
        exact hdiag_eq ρ pv ha_real.1.symm (by
          change ((1 - P) * ρ).trace = ((1 - a : ℝ) : ℂ); rw [← ha', ha'_real.1])
      have hptσ : σ'.partialTraceRight = Matrix.diagonal fun k => (qv k : ℂ) := by
        change partialTraceRight (projMeasUnitary P * (ket0Bra0 ⊗ₖ σ) * (projMeasUnitary P)ᴴ) = _
        rw [partialTraceRight_projMeasUnitary_conj hPh hPP σ]
        exact hdiag_eq σ qv hb_real.1.symm (by
          change ((1 - P) * σ).trace = ((1 - b : ℝ) : ℂ); rw [← hb', hb'_real.1])
      have hunit : quantumRelativeEntropy ρ' σ' = quantumRelativeEntropy ρ σ := by
        have h1 := quantumRelativeEntropy_conj_unitary (hE0_psd.kronecker hρ).isHermitian
          (hE0_psd.kronecker hσ).isHermitian U
        have h2 := quantumRelativeEntropy_single_zero_kronecker hρ.isHermitian hσ.isHermitian
        exact h1.trans h2
      rw [hptρ, hptσ, hunit, quantumRelativeEntropy_diagonal_fin_two] at hdp
      rw [hsum_abs, hkl_eq] at hcl
      rw [htd]
      have hsq : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs _
      nlinarith

end QuantumPinsker

/-! ### Single-qubit Bloch formula and separable-state floor (Lemma `lem:func`(vii)) -/

section SeparableFloor

variable {β : Type} [Fintype β] [DecidableEq β]

/-- If a `2 × 2` Hermitian matrix `D` satisfies `D * D = c² • 1` with `0 ≤ c`, then
`CFC.abs D = c • 1`. -/
private lemma cfc_abs_eq_smul_one_of_sq {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : D.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) (hsq : D * D = ((c ^ 2 : ℝ) : ℂ) • 1) :
    CFC.abs D = (c : ℂ) • 1 := by
  change CFC.sqrt (Dᴴ * D) = (c : ℂ) • 1
  rw [hD.eq, hsq]
  have h1 : ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
    (Matrix.PosSemidef.one).smul (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)
  have h2 : ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = ((c ^ 2 : ℝ) : ℂ) • 1 := by
    rw [smul_mul_smul_comm, Matrix.one_mul, sq, Complex.ofReal_mul]
  rw [← h2]
  exact CFC.sqrt_mul_self _ h1.nonneg

/-- Exact Bloch-vector formula for `traceDistance α (P α Pᴴ)` on a single qubit (`P ∈ {X, Y, Z}`):
`δ(α, X α X) = √(r_y² + r_z²)`, `δ(α, Y α Y) = √(r_x² + r_z²)`,
`δ(α, Z α Z) = √(r_x² + r_y²)`. -/
theorem traceDistance_qubit_pauli {α : Matrix (Fin 2) (Fin 2) ℂ}
    (hα : α.IsHermitian) (hα1 : α.trace = 1) :
    let rx := (FinTwo.pauliX * α).trace.re
    let ry := (FinTwo.pauliY * α).trace.re
    let rz := (FinTwo.pauliZ * α).trace.re
    traceDistance α (FinTwo.pauliX * α * FinTwo.pauliXᴴ) = Real.sqrt (ry ^ 2 + rz ^ 2) ∧
    traceDistance α (FinTwo.pauliY * α * FinTwo.pauliYᴴ) = Real.sqrt (rx ^ 2 + rz ^ 2) ∧
    traceDistance α (FinTwo.pauliZ * α * FinTwo.pauliZᴴ) = Real.sqrt (rx ^ 2 + ry ^ 2) := by
  intro rx ry rz
  set a0 := (α 0 0).re
  set a1 := (α 1 1).re
  set b := (α 0 1).re
  set c := (α 0 1).im
  have h00_im : (α 0 0).im = 0 := by
    have := congrFun (congrFun hα.eq 0) 0
    simpa [conjTranspose_apply, Complex.conj_eq_iff_im] using this
  have h11_im : (α 1 1).im = 0 := by
    have := congrFun (congrFun hα.eq 1) 1
    simpa [conjTranspose_apply, Complex.conj_eq_iff_im] using this
  have h10 : α 1 0 = star (α 0 1) := by
    have := congrFun (congrFun hα.eq 1) 0
    simpa [conjTranspose_apply] using this.symm
  have hα_eq : α = !![(a0 : ℂ), (b : ℂ) + (c : ℂ) * Complex.I;
      (b : ℂ) - (c : ℂ) * Complex.I, (a1 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [a0, a1, b, c, h00_im, h11_im, h10]
  have htr_re : a0 + a1 = 1 := by
    have := congrArg Complex.re hα1
    simpa [a0, a1, Matrix.trace, Fin.sum_univ_two] using this
  have ha1 : a1 = 1 - a0 := by linarith
  have hrx : rx = 2 * b := by
    change (FinTwo.pauliX * α).trace.re = _
    rw [FinTwo.pauliX_eq, hα_eq]
    simp [Matrix.trace, Fin.sum_univ_two]; ring
  have hry : ry = -2 * c := by
    change (FinTwo.pauliY * α).trace.re = _
    rw [FinTwo.pauliY_eq, hα_eq]
    simp [Matrix.trace, Fin.sum_univ_two]; ring
  have hrz : rz = 2 * a0 - 1 := by
    change (FinTwo.pauliZ * α).trace.re = _
    rw [FinTwo.pauliZ_eq, hα_eq]
    simp [Matrix.trace, Fin.sum_univ_two]; linarith
  have hX_sq : (α - FinTwo.pauliX * α * FinTwo.pauliXᴴ) * (α - FinTwo.pauliX * α * FinTwo.pauliXᴴ) =
      (((Real.sqrt (ry ^ 2 + rz ^ 2)) ^ 2 : ℝ) : ℂ) • 1 := by
    rw [Real.sq_sqrt (by positivity), pX_herm.eq, FinTwo.pauliX_eq, hα_eq, hry, hrz, ha1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_pow, -Complex.ofReal_add] <;>
      ring
  have hY_sq : (α - FinTwo.pauliY * α * FinTwo.pauliYᴴ) * (α - FinTwo.pauliY * α * FinTwo.pauliYᴴ) =
      (((Real.sqrt (rx ^ 2 + rz ^ 2)) ^ 2 : ℝ) : ℂ) • 1 := by
    rw [Real.sq_sqrt (by positivity), pY_herm.eq, FinTwo.pauliY_eq, hα_eq, hrx, hrz, ha1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_pow, -Complex.ofReal_add] <;>
      ring
  have hZ_sq : (α - FinTwo.pauliZ * α * FinTwo.pauliZᴴ) * (α - FinTwo.pauliZ * α * FinTwo.pauliZᴴ) =
      (((Real.sqrt (rx ^ 2 + ry ^ 2)) ^ 2 : ℝ) : ℂ) • 1 := by
    rw [Real.sq_sqrt (by positivity), pZ_herm.eq, FinTwo.pauliZ_eq, hα_eq, hrx, hry, ha1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_pow, -Complex.ofReal_add] <;>
      ring
  refine ⟨?_, ?_, ?_⟩
  · unfold traceDistance
    rw [cfc_abs_eq_smul_one_of_sq (hα.sub (isHermitian_mul_mul_conjTranspose FinTwo.pauliX hα))
      (Real.sqrt_nonneg _) hX_sq, trace_smul, trace_one, Fintype.card_fin]
    simp
  · unfold traceDistance
    rw [cfc_abs_eq_smul_one_of_sq (hα.sub (isHermitian_mul_mul_conjTranspose FinTwo.pauliY hα))
      (Real.sqrt_nonneg _) hY_sq, trace_smul, trace_one, Fintype.card_fin]
    simp
  · unfold traceDistance
    rw [cfc_abs_eq_smul_one_of_sq (hα.sub (isHermitian_mul_mul_conjTranspose FinTwo.pauliZ hα))
      (Real.sqrt_nonneg _) hZ_sq, trace_smul, trace_one, Fintype.card_fin]
    simp

/-- Bloch sphere bound `r_x² + r_y² + r_z² ≤ 1` for every `2 × 2` density matrix `α`. -/
theorem bloch_norm_sq_le_one {α : Matrix (Fin 2) (Fin 2) ℂ}
    (hα : α.PosSemidef) (hα1 : α.trace = 1) :
    (FinTwo.pauliX * α).trace.re ^ 2 + (FinTwo.pauliY * α).trace.re ^ 2 + (FinTwo.pauliZ
      * α).trace.re ^ 2 ≤ 1 := by
  set a0 := (α 0 0).re
  set a1 := (α 1 1).re
  set b := (α 0 1).re
  set c := (α 0 1).im
  have h00_im : (α 0 0).im = 0 := by
    have := congrFun (congrFun hα.isHermitian.eq 0) 0
    simpa [conjTranspose_apply, Complex.conj_eq_iff_im] using this
  have h11_im : (α 1 1).im = 0 := by
    have := congrFun (congrFun hα.isHermitian.eq 1) 1
    simpa [conjTranspose_apply, Complex.conj_eq_iff_im] using this
  have h10 : α 1 0 = star (α 0 1) := by
    have := congrFun (congrFun hα.isHermitian.eq 1) 0
    simpa [conjTranspose_apply] using this.symm
  have hα_eq : α = !![(a0 : ℂ), (b : ℂ) + (c : ℂ) * Complex.I;
      (b : ℂ) - (c : ℂ) * Complex.I, (a1 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [a0, a1, b, c, h00_im, h11_im, h10]
  have htr_re : a0 + a1 = 1 := by
    have := congrArg Complex.re hα1
    simpa [a0, a1, Matrix.trace, Fin.sum_univ_two] using this
  have ha0 : 0 ≤ a0 := by
    have h := hα.dotProduct_mulVec_nonneg ![1, 0]
    have hre := (Complex.nonneg_iff.mp h).1
    simpa [a0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hre
  have hd0 : 0 ≤ a1 := by
    have h := hα.dotProduct_mulVec_nonneg ![0, 1]
    have hre := (Complex.nonneg_iff.mp h).1
    simpa [a1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hre
  have hdet : b ^ 2 + c ^ 2 ≤ a0 * a1 := by
    rcases ha0.eq_or_lt with h0 | hpos
    · have h00z : α 0 0 = 0 := Complex.ext h0.symm h00_im
      have hv : star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ (α *ᵥ ![1, 0]) = 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00z]
      have hker := hα.dotProduct_mulVec_zero_iff.mp hv
      have h10z : α 1 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hker 1
      have h01z : α 0 1 = 0 := by
        rw [h10] at h10z; exact star_eq_zero.mp h10z
      simp [b, c, h01z, ← h0]
    · have hv := hα.dotProduct_mulVec_nonneg ![-((b : ℂ) + (c : ℂ) * Complex.I), (a0 : ℂ)]
      have hre := (Complex.nonneg_iff.mp hv).1
      rw [hα_eq] at hre
      have hcalc : (star ![-((b : ℂ) + (c : ℂ) * Complex.I), (a0 : ℂ)] ⬝ᵥ
          (!![(a0 : ℂ), (b : ℂ) + (c : ℂ) * Complex.I;
              (b : ℂ) - (c : ℂ) * Complex.I, (a1 : ℂ)] *ᵥ
            ![-((b : ℂ) + (c : ℂ) * Complex.I), (a0 : ℂ)])).re =
          a0 * (a0 * a1 - (b ^ 2 + c ^ 2)) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hcalc] at hre
      nlinarith
  have hrx : (FinTwo.pauliX * α).trace.re = 2 * b := by
    rw [FinTwo.pauliX_eq, hα_eq]; simp [Matrix.trace, Fin.sum_univ_two]; ring
  have hry : (FinTwo.pauliY * α).trace.re = -2 * c := by
    rw [FinTwo.pauliY_eq, hα_eq]; simp [Matrix.trace, Fin.sum_univ_two]; ring
  have hrz : (FinTwo.pauliZ * α).trace.re = 2 * a0 - 1 := by
    rw [FinTwo.pauliZ_eq, hα_eq]; simp [Matrix.trace, Fin.sum_univ_two]; linarith
  rw [hrx, hry, hrz]
  nlinarith

/-- Tensoring on the right with a state `σ` preserves trace distance:
`traceDistance (α₁ ⊗ₖ σ) (α₂ ⊗ₖ σ) = traceDistance α₁ α₂`. -/
theorem traceDistance_kron_right_eq {α₁ α₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : α₁.IsHermitian) (h₂ : α₂.IsHermitian) (ht : α₁.trace = α₂.trace)
    {σ : Matrix β β ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    traceDistance (α₁ ⊗ₖ σ) (α₂ ⊗ₖ σ) = traceDistance α₁ α₂ := by
  have hge : traceDistance α₁ α₂ ≤ traceDistance (α₁ ⊗ₖ σ) (α₂ ⊗ₖ σ) := by
    have hpt : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        partialTraceRight (A ⊗ₖ σ) = A := fun A => by
      ext i j
      simp [partialTraceRight_apply, kroneckerMap_apply, ← Finset.mul_sum,
        show ∑ k : β, σ k k = 1 from hσ1]
    have h1h : (α₁ ⊗ₖ σ).IsHermitian := by
      unfold Matrix.IsHermitian; rw [conjTranspose_kronecker, h₁.eq, hσ.isHermitian.eq]
    have h2h : (α₂ ⊗ₖ σ).IsHermitian := by
      unfold Matrix.IsHermitian; rw [conjTranspose_kronecker, h₂.eq, hσ.isHermitian.eq]
    have h := traceDistance_partialTraceRight_le (ρ := α₁ ⊗ₖ σ) (σ := α₂ ⊗ₖ σ)
      h1h h2h (by rw [trace_kronecker, trace_kronecker, ht])
    rwa [hpt α₁, hpt α₂] at h
  have hle : traceDistance (α₁ ⊗ₖ σ) (α₂ ⊗ₖ σ) ≤ traceDistance α₁ α₂ := by
    -- Realize `X ↦ X ⊗ₖ σ` as a Kraus CPTP map using `σ`'s spectral decomposition.
    set U : Matrix β β ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix β β ℂ)
    set ev : β → ℝ := hσ.isHermitian.eigenvalues
    have hev0 : ∀ k, 0 ≤ ev k := hσ.eigenvalues_nonneg
    let K : β → Matrix (Fin 2 × β) (Fin 2) ℂ := fun k =>
      Matrix.of fun ⟨i, x⟩ j => if i = j then (Real.sqrt (ev k) : ℂ) * U x k else 0
    have hK_map : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        ∑ k : β, K k * X * (K k)ᴴ = X ⊗ₖ σ := by
      intro X
      have hspec : σ = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
        simpa [U, ev, Function.comp_def, Matrix.star_eq_conjTranspose] using
          hσ.isHermitian.spectral_theorem
      ext ⟨i, x⟩ ⟨j, y⟩
      rw [hspec]
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, K,
        Matrix.of_apply, apply_ite (starRingEnd ℂ), map_zero, map_mul, Complex.conj_ofReal,
        mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.diagonal_apply, Complex.star_def]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : (Real.sqrt (ev k) : ℂ) * (Real.sqrt (ev k) : ℂ) = (ev k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev0 k)]
      calc (Real.sqrt (ev k) : ℂ) * U x k * X i j *
            ((Real.sqrt (ev k) : ℂ) * (starRingEnd ℂ) (U y k))
          = X i j * (U x k * ((Real.sqrt (ev k) : ℂ) * (Real.sqrt (ev k) : ℂ)) *
              (starRingEnd ℂ) (U y k)) := by ring
        _ = X i j * (U x k * (ev k : ℂ) * (starRingEnd ℂ) (U y k)) := by rw [hsq]
    have hK_tp : ∑ k : β, (K k)ᴴ * K k = 1 := by
      have hU : Uᴴ * U = 1 := by
        have := hσ.isHermitian.eigenvectorUnitary.property
        rw [Matrix.mem_unitaryGroup_iff'] at this
        simpa [U, Matrix.star_eq_conjTranspose] using this
      have htr_ev : ∑ k : β, (ev k : ℂ) = 1 := by
        have h := hσ.isHermitian.trace_eq_sum_eigenvalues
        rw [hσ1] at h; exact h.symm
      ext i j
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, K, Matrix.of_apply,
        Fintype.sum_prod_type, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        have hsum_a : ∀ k : β,
            ∑ a : Fin 2, ∑ x : β,
              star (if a = i then (Real.sqrt (ev k) : ℂ) * U x k else 0) *
                (if a = i then (Real.sqrt (ev k) : ℂ) * U x k else 0) =
            ∑ x : β, ((Real.sqrt (ev k) : ℂ) * (starRingEnd ℂ) (U x k)) *
              ((Real.sqrt (ev k) : ℂ) * U x k) := fun k => by
          rw [Fin.sum_univ_two]
          fin_cases i <;> simp [mul_comm]
        rw [ite_eq_left rfl]
        refine (Finset.sum_congr rfl fun k _ => hsum_a k).trans ?_
        have hcol : ∀ k : β, ∑ x : β, (starRingEnd ℂ) (U x k) * U x k = 1 := fun k => by
          have := congrFun (congrFun hU k) k
          simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
        have hterm : ∀ k : β,
            ∑ x : β, ((Real.sqrt (ev k) : ℂ) * (starRingEnd ℂ) (U x k)) *
              ((Real.sqrt (ev k) : ℂ) * U x k) = (ev k : ℂ) := fun k => by
          have hsq : (Real.sqrt (ev k) : ℂ) * (Real.sqrt (ev k) : ℂ) = (ev k : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev0 k)]
          calc ∑ x : β, ((Real.sqrt (ev k) : ℂ) * (starRingEnd ℂ) (U x k)) *
                  ((Real.sqrt (ev k) : ℂ) * U x k)
              = (ev k : ℂ) * ∑ x : β, (starRingEnd ℂ) (U x k) * U x k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by
                  calc ((Real.sqrt (ev k) : ℂ) * (starRingEnd ℂ) (U x k)) *
                        ((Real.sqrt (ev k) : ℂ) * U x k)
                      = ((Real.sqrt (ev k) : ℂ) * (Real.sqrt (ev k) : ℂ)) *
                          ((starRingEnd ℂ) (U x k) * U x k) := by ring
                    _ = (ev k : ℂ) * ((starRingEnd ℂ) (U x k) * U x k) := by rw [hsq]
            _ = (ev k : ℂ) := by rw [hcol k, mul_one]
        exact (Finset.sum_congr rfl fun k _ => hterm k).trans htr_ev
      · rw [ite_eq_right hij]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun x _ => ?_
        by_cases ha : a = i
        · have hne : a ≠ j := fun h => hij (ha.symm.trans h)
          rw [ite_eq_left ha, ite_eq_right hne, mul_zero]
        · rw [ite_eq_right ha, star_zero, zero_mul]
    let S : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
      { toFun := fun X => X ⊗ₖ σ
        map_add' := fun X Y => add_kronecker X Y σ
        map_smul' := fun c X => smul_kronecker c X σ }
    have hS : IsKrausCPTP S := by
      let eβ := Fintype.equivFin β
      refine ⟨Fintype.card β, fun k => K (eβ.symm k), fun X => ?_, ?_⟩
      · change X ⊗ₖ σ = ∑ k : Fin (Fintype.card β), K (eβ.symm k) * X * (K (eβ.symm k))ᴴ
        rw [Equiv.sum_comp eβ.symm (fun k => K k * X * (K k)ᴴ)]
        exact (hK_map X).symm
      · rw [Equiv.sum_comp eβ.symm (fun k => (K k)ᴴ * K k)]
        exact hK_tp
    exact traceDistance_le_of_isKrausCPTP hS h₁ h₂ ht
  exact le_antisymm hle hge

/-- **Lemma `lem:func`(vii)** on product states:
`Λ_Σ(α ⊗ σ) ≥ (3 - √6) / 2` and `max_P Λ_P(α ⊗ σ) ≥ (1 - √(2 / 3)) / 2`. -/
theorem pauliSum_product_ge {α : Matrix (Fin 2) (Fin 2) ℂ}
    (hα : α.PosSemidef) (hα1 : α.trace = 1)
    {σ : Matrix β β ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    (3 - Real.sqrt 6) / 2 ≤ pauliSum (α ⊗ₖ σ) ∧
    (1 - Real.sqrt (2 / 3)) / 2 ≤
      max (helstrom FinTwo.pauliX (α ⊗ₖ σ))
        (max (helstrom FinTwo.pauliY (α ⊗ₖ σ)) (helstrom FinTwo.pauliZ (α ⊗ₖ σ))) := by
  have htr : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 →
      onRef (β := β) V * (α ⊗ₖ σ) * (onRef V)ᴴ =
        (V * α * Vᴴ) ⊗ₖ σ := fun V _ => by
    rw [onRef, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have htd : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 →
      traceDistance (α ⊗ₖ σ) (onRef V * (α ⊗ₖ σ) * (onRef V)ᴴ) =
        traceDistance α (V * α * Vᴴ) := fun V hV => by
    rw [htr V hV]
    exact traceDistance_kron_right_eq hα.isHermitian
      (isHermitian_mul_mul_conjTranspose V hα.isHermitian)
      (by rw [trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]) hσ hσ1
  obtain ⟨hX, hY, hZ⟩ := traceDistance_qubit_pauli hα.isHermitian hα1
  have hbloch := bloch_norm_sq_le_one hα hα1
  set rx := (FinTwo.pauliX * α).trace.re
  set ry := (FinTwo.pauliY * α).trace.re
  set rz := (FinTwo.pauliZ * α).trace.re
  set a := Real.sqrt (ry ^ 2 + rz ^ 2)
  set b := Real.sqrt (rx ^ 2 + rz ^ 2)
  set c := Real.sqrt (rx ^ 2 + ry ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hsq_sum : a ^ 2 + b ^ 2 + c ^ 2 ≤ 2 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    linarith
  have hcs : (a + b + c) ^ 2 ≤ 6 := by
    have : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    linarith
  have hsum_le : a + b + c ≤ Real.sqrt 6 := by
    have h1 : (a + b + c) ^ 2 ≤ (Real.sqrt 6) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; exact hcs
    nlinarith [Real.sqrt_nonneg 6, sq_nonneg (a + b + c - Real.sqrt 6)]
  have hmin_le : min a (min b c) ≤ Real.sqrt (2 / 3) := by
    have h3 : 3 * min a (min b c) ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
      have m1 : min a (min b c) ≤ a := min_le_left _ _
      have m2 : min a (min b c) ≤ b := (min_le_right _ _).trans (min_le_left _ _)
      have m3 : min a (min b c) ≤ c := (min_le_right _ _).trans (min_le_right _ _)
      have m0 : 0 ≤ min a (min b c) := le_min ha0 (le_min hb0 hc0)
      nlinarith
    have hsq : min a (min b c) ^ 2 ≤ (Real.sqrt (2 / 3)) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; linarith
    have m0 : 0 ≤ min a (min b c) := le_min ha0 (le_min hb0 hc0)
    nlinarith [Real.sqrt_nonneg (2 / 3), sq_nonneg (min a (min b c) - Real.sqrt (2 / 3))]
  constructor
  · unfold pauliSum helstrom
    rw [htd FinTwo.pauliX FinTwo.pauliX_conjTranspose_mul_self,
      htd FinTwo.pauliY FinTwo.pauliY_conjTranspose_mul_self,
      htd FinTwo.pauliZ FinTwo.pauliZ_conjTranspose_mul_self, hX, hY, hZ]
    linarith
  · unfold helstrom
    rw [htd FinTwo.pauliX FinTwo.pauliX_conjTranspose_mul_self,
      htd FinTwo.pauliY FinTwo.pauliY_conjTranspose_mul_self,
      htd FinTwo.pauliZ FinTwo.pauliZ_conjTranspose_mul_self, hX, hY, hZ]
    rcases le_total a (min b c) with h1 | h1
    · rw [min_eq_left h1] at hmin_le
      exact le_trans (by linarith) (le_max_left _ _)
    · rw [min_eq_right h1] at hmin_le
      rcases le_total b c with h2 | h2
      · rw [min_eq_left h2] at hmin_le
        exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
      · rw [min_eq_right h2] at hmin_le
        exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))

/-- **Lemma `lem:func`(vii)** (`docs/new-results/bgh-log-general.tex`): for every separable state
`ρ = ∑ i, w i • (α i ⊗ σ i)` across `R : C`, `Λ_Σ(ρ) ≥ (3 - √6) / 2`. -/
theorem pauliSum_ge_of_separable {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (α : ι → Matrix (Fin 2) (Fin 2) ℂ) (σ : ι → Matrix β β ℂ)
    (hα : ∀ i ∈ s, (α i).PosSemidef) (hα1 : ∀ i ∈ s, (α i).trace = 1)
    (hσ : ∀ i ∈ s, (σ i).PosSemidef) (hσ1 : ∀ i ∈ s, (σ i).trace = 1) :
    (3 - Real.sqrt 6) / 2 ≤ pauliSum (∑ i ∈ s, (w i : ℂ) • (α i ⊗ₖ σ i)) := by
  have hconc := pauliSum_concave_sum s w hw hw1 (fun i => α i ⊗ₖ σ i)
    (fun i hi => by
      unfold Matrix.IsHermitian
      rw [conjTranspose_kronecker, (hα i hi).isHermitian.eq, (hσ i hi).isHermitian.eq])
  have hsum : (3 - Real.sqrt 6) / 2 ≤ ∑ i ∈ s, w i * pauliSum (α i ⊗ₖ σ i) := by
    calc (3 - Real.sqrt 6) / 2
        = (∑ i ∈ s, w i) * ((3 - Real.sqrt 6) / 2) := by rw [hw1, one_mul]
      _ = ∑ i ∈ s, w i * ((3 - Real.sqrt 6) / 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ s, w i * pauliSum (α i ⊗ₖ σ i) :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left
              (pauliSum_product_ge (hα i hi) (hα1 i hi) (hσ i hi) (hσ1 i hi)).1 (hw i hi)
  exact hsum.trans hconc

/-- **Lemma `lem:func`(vii)**: for every separable state `ρ` across `R : C`,
`max_P Λ_P(ρ) ≥ (1 - √(2 / 3)) / 2`. -/
theorem max_helstrom_ge_of_separable {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (α : ι → Matrix (Fin 2) (Fin 2) ℂ) (σ : ι → Matrix β β ℂ)
    (hα : ∀ i ∈ s, (α i).PosSemidef) (hα1 : ∀ i ∈ s, (α i).trace = 1)
    (hσ : ∀ i ∈ s, (σ i).PosSemidef) (hσ1 : ∀ i ∈ s, (σ i).trace = 1) :
    (1 - Real.sqrt (2 / 3)) / 2 ≤
      max (helstrom FinTwo.pauliX (∑ i ∈ s, (w i : ℂ) • (α i ⊗ₖ σ i)))
        (max (helstrom FinTwo.pauliY (∑ i ∈ s, (w i : ℂ) • (α i ⊗ₖ σ i)))
          (helstrom FinTwo.pauliZ (∑ i ∈ s, (w i : ℂ) • (α i ⊗ₖ σ i)))) := by
  have hsum := pauliSum_ge_of_separable s w hw hw1 α σ hα hα1 hσ hσ1
  have hsqrt : Real.sqrt 6 = 3 * Real.sqrt (2 / 3) := by
    have h6 : (6 : ℝ) = 3 ^ 2 * (2 / 3) := by norm_num
    rw [h6, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  unfold pauliSum at hsum
  set mX := helstrom FinTwo.pauliX (∑ i ∈ s, (w i : ℂ) • (α i ⊗ₖ σ i))
  set mY := helstrom FinTwo.pauliY (∑ i ∈ s, (w i : ℂ) • (α i ⊗ₖ σ i))
  set mZ := helstrom FinTwo.pauliZ (∑ i ∈ s, (w i : ℂ) • (α i ⊗ₖ σ i))
  have hmX : mX ≤ max mX (max mY mZ) := le_max_left _ _
  have hmY : mY ≤ max mX (max mY mZ) := (le_max_left _ _).trans (le_max_right _ _)
  have hmZ : mZ ≤ max mX (max mY mZ) := (le_max_right _ _).trans (le_max_right _ _)
  linarith

end SeparableFloor

/-! ### Proposition `prop:floor` (Unconditional entropy floor) -/

section EntropyFloor

/-- Complete dephasing `idTensorMap (dephN 0 n) σ` is block-diagonal in `Fin (2 ^ n)`, hence a
separable classical–quantum state across `R : C`, so `Λ_Σ(E σ) ≥ (3 - √6) / 2`. -/
theorem pauliSum_dephN_zero_ge {n : ℕ}
    {σ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ}
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    (3 - Real.sqrt 6) / 2 ≤ pauliSum (idTensorMap (dephN 0 n) σ) := by
  -- Extract the `2 × 2` diagonal blocks `B x i j = σ (i, x) (j, x)`.
  let B : Fin (2 ^ n) → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    Matrix.of fun i j => σ (i, x) (j, x)
  have hB_psd : ∀ x, (B x).PosSemidef := fun x => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      have := congrFun (congrFun hσ.isHermitian.eq (i, x)) (j, x)
      simpa [B, conjTranspose_apply] using this
    · let w : Fin 2 × Fin (2 ^ n) → ℂ := fun ⟨i, y⟩ => if y = x then v i else 0
      have hw := hσ.dotProduct_mulVec_nonneg w
      have heq : star w ⬝ᵥ (σ *ᵥ w) = star v ⬝ᵥ ((B x) *ᵥ v) := by
        simp [w, B, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, apply_ite (starRingEnd ℂ),
          Finset.sum_ite_eq']
      rwa [heq] at hw
  let w : Fin (2 ^ n) → ℝ := fun x => (B x).trace.re
  have hw0 : ∀ x, 0 ≤ w x := fun x => (Complex.nonneg_iff.mp (hB_psd x).trace_nonneg).1
  have hw_real : ∀ x, ((w x : ℝ) : ℂ) = (B x).trace := fun x =>
    Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (hB_psd x).trace_nonneg).2])
  have hw1 : ∑ x : Fin (2 ^ n), w x = 1 := by
    have htr : ∑ x : Fin (2 ^ n), (B x).trace = 1 := by
      rw [← hσ1]
      simp [B, Matrix.trace, Fintype.sum_prod_type, Finset.sum_add_distrib]
    have hre := congrArg Complex.re htr
    simpa [w] using hre
  let α : Fin (2 ^ n) → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    if w x = 0 then Matrix.single 0 0 1 else ((w x)⁻¹ : ℂ) • B x
  let E : Fin (2 ^ n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun x =>
    Matrix.single x x 1
  have hE_psd : ∀ x, (E x).PosSemidef := fun x => by
    have : E x = vecMulVec (Pi.single x 1) (star (Pi.single x (1 : ℂ))) := by
      ext a b
      by_cases ha : a = x <;> by_cases hb : b = x
      · subst ha; subst hb; simp [E, vecMulVec, Pi.single_apply]
      · subst ha; simp [E, vecMulVec, Pi.single_apply, hb, Ne.symm hb]
      · subst hb; simp [E, vecMulVec, Pi.single_apply, ha, Ne.symm ha]
      · simp [E, vecMulVec, Pi.single_apply, ha, Ne.symm ha]
    rw [this]; exact posSemidef_vecMulVec_self_star _
  have hE1 : ∀ x, (E x).trace = 1 := fun x => by simp [E]
  have hα_psd : ∀ x, (α x).PosSemidef := fun x => by
    unfold α; split_ifs with hx
    · have : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) =
          vecMulVec ![1, 0] (star ![1, 0]) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec]
      rw [this]; exact posSemidef_vecMulVec_self_star _
    · have hpos : 0 < w x := lt_of_le_of_ne (hw0 x) (Ne.symm hx)
      have hnn : (0 : ℂ) ≤ ((w x)⁻¹ : ℂ) := by
        rw [← Complex.ofReal_inv]; exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hpos.le, rfl⟩
      exact (hB_psd x).smul hnn
  have hα1 : ∀ x, (α x).trace = 1 := fun x => by
    unfold α; split_ifs with hx
    · simp
    · rw [trace_smul, smul_eq_mul, ← hw_real x, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hx, Complex.ofReal_one]
  have hdecomp : idTensorMap (dephN 0 n) σ =
      ∑ x : Fin (2 ^ n), (w x : ℂ) • (α x ⊗ₖ E x) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [idTensorMap_apply, dephN, schur_apply, wt_zero, bipartiteBlock_apply,
      Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, E, Matrix.single_apply,
      smul_eq_mul, mul_ite, mul_zero, mul_one]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, one_mul, and_self, Finset.sum_ite_eq', Finset.mem_univ]
      unfold α
      by_cases hwx : w x = 0
      · simp only [hwx, ↓reduceIte, Complex.ofReal_zero, zero_mul]
        have htr0 : (B x).trace = 0 := by rw [← hw_real x, hwx, Complex.ofReal_zero]
        have hB0 : B x = 0 := (hB_psd x).trace_eq_zero_iff.mp htr0
        exact congrFun (congrFun hB0 i) j
      · simp only [hwx, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, B, Matrix.of_apply]
        have hwxC : (w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwx
        field_simp [hwxC]
    · simp only [hxy, ↓reduceIte, zero_mul]
      refine (Finset.sum_eq_zero fun z _ => ?_).symm
      by_cases hzx : z = x
      · subst hzx; simp [hxy]
      · simp [hzx]
  rw [hdecomp]
  exact pauliSum_ge_of_separable Finset.univ w (fun x _ => hw0 x) hw1 α E
    (fun x _ => hα_psd x) (fun x _ => hα1 x) (fun x _ => hE_psd x) (fun x _ => hE1 x)

/-- Kernel inclusion `ker (E σ) ⊆ ker σ` for complete computational-basis dephasing `E`. -/
theorem ker_idTensorMap_dephN_zero_subset {n : ℕ}
    {σ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ} (hσ : σ.PosSemidef) :
    ∀ v : Fin 2 × Fin (2 ^ n) → ℂ,
      idTensorMap (dephN 0 n) σ *ᵥ v = 0 → σ *ᵥ v = 0 := by
  intro v hv
  -- Decompose `v = ∑ x, v_x` by the second coordinate `x : Fin (2 ^ n)`.
  let vx : Fin (2 ^ n) → Fin 2 × Fin (2 ^ n) → ℂ :=
    fun x ⟨i, y⟩ => if y = x then v (i, x) else 0
  have hv_sum : v = ∑ x : Fin (2 ^ n), vx x := by
    ext ⟨i, y⟩
    simp [vx, Finset.sum_apply]
  have hσ_vx : ∀ x : Fin (2 ^ n), σ *ᵥ vx x = 0 := fun x => by
    rw [← hσ.dotProduct_mulVec_zero_iff]
    have h1 : star (vx x) ⬝ᵥ (σ *ᵥ vx x) =
        star (vx x) ⬝ᵥ (idTensorMap (dephN 0 n) σ *ᵥ vx x) := by
      simp [vx, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, idTensorMap_apply, dephN,
        schur_apply, wt_zero, bipartiteBlock_apply, apply_ite (starRingEnd ℂ), Finset.sum_ite_eq']
    have h2 : idTensorMap (dephN 0 n) σ *ᵥ vx x = 0 := by
      ext ⟨i, y⟩
      by_cases hyx : y = x
      · subst hyx
        have h0 := congrFun hv (i, y)
        simpa [vx, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, idTensorMap_apply, dephN,
          schur_apply, wt_zero, bipartiteBlock_apply] using h0
      · simp [vx, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, idTensorMap_apply, dephN,
          schur_apply, wt_zero, bipartiteBlock_apply, hyx]
    rw [h1, h2, dotProduct_zero]
  rw [hv_sum, Matrix.mulVec_sum]
  exact Finset.sum_eq_zero fun x _ => hσ_vx x

/-- For complete computational-basis dephasing `E = idTensorMap (dephN 0 n)`,
`D(σ ‖ E σ) = S(E σ) - S(σ)`. -/
theorem quantumRelativeEntropy_dephN_zero_eq {n : ℕ}
    {σ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ} (hσ : σ.PosSemidef) :
    quantumRelativeEntropy σ (idTensorMap (dephN 0 n) σ) =
      stateEntropy (idTensorMap (dephN 0 n) σ) - stateEntropy σ := by
  set Eσ := idTensorMap (dephN 0 n) σ
  have hE_cptp : IsKrausCPTP (dephN 0 n) := isKrausCPTP_dephN (by norm_num) (by norm_num) n
  have hEσ_psd : Eσ.PosSemidef :=
    (idTensorMapLM_isKrausCPTP (δ := Fin 2) hE_cptp).map_posSemidef hσ
  -- `Eσ` commutes with every coordinate projector `P_x = 1 ⊗ E_{xx}`, so `CFC.log Eσ` does too,
  -- hence `CFC.log Eσ` is block-diagonal in `x : Fin (2 ^ n)`.
  have hlog_diag : ∀ (i j : Fin 2) (x y : Fin (2 ^ n)), x ≠ y →
      CFC.log Eσ (i, x) (j, y) = 0 := by
    intro i j x y hxy
    let P : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Matrix.single x x 1
    have hcomm : Commute Eσ P := by
      unfold Commute SemiconjBy
      ext ⟨a, u⟩ ⟨b, v⟩
      by_cases hux : u = x <;> by_cases hvx : v = x
      · subst hux; subst hvx
        simp [P, Eσ, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
          Matrix.one_apply, Matrix.single_apply, idTensorMap_apply, dephN, schur_apply, wt_zero]
      · subst hux
        simp [P, Eσ, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
          Matrix.one_apply, Matrix.single_apply, idTensorMap_apply, dephN, schur_apply, wt_zero,
          Ne.symm hvx]
      · subst hvx
        simp [P, Eσ, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
          Matrix.one_apply, Matrix.single_apply, idTensorMap_apply, dephN, schur_apply, wt_zero,
          hux, Ne.symm hux]
      · simp [P, Eσ, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
          dephN, Ne.symm hux, Ne.symm hvx]
    have hcomm_star : Commute (star Eσ) P := by
      rwa [show star Eσ = Eσ from hEσ_psd.isHermitian.eq]
    have hcomm_log : Commute (CFC.log Eσ) P := Commute.cfc hcomm hcomm_star Real.log
    have hentry := congrFun (congrFun hcomm_log (i, x)) (j, y)
    simpa [P, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Matrix.single_apply, hxy] using hentry.symm
  have htr_eq : (σ * CFC.log Eσ).trace = (Eσ * CFC.log Eσ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy
      simp [Eσ, idTensorMap_apply, dephN, schur_apply, wt_zero, bipartiteBlock_apply]
    · rw [hlog_diag j i y x (Ne.symm hxy), mul_zero, mul_zero]
  rw [quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log hσ.isHermitian,
    htr_eq, stateEntropy_eq hσ.isHermitian, stateEntropy_eq hEσ_psd.isHermitian]
  have hEent := vonNeumannEntropy_eq_neg_trace_mul_log hEσ_psd.isHermitian
  linarith

/-- **Proposition `prop:floor` (Unconditional entropy floor)**
(`docs/new-results/bgh-log-general.tex`): let `λ_sep = (3 - √6) / 2` and `0 ≤ λ₀ < λ_sep`.
Every state `σ` of `R ⊗ C` with `Λ_Σ(σ) ≤ λ₀` satisfies
`S(Φ σ) - S(σ) ≥ (4 / 9) * p * (λ_sep - λ₀) ^ 2` for `0 ≤ p ≤ 1 / 2`. -/
theorem entropy_floor {n : ℕ} {p lam0 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hlam : lam0 < (3 - Real.sqrt 6) / 2)
    {σ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ}
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) (hσ_lam : pauliSum σ ≤ lam0) :
    (4 / 9 : ℝ) * p * ((3 - Real.sqrt 6) / 2 - lam0) ^ 2 ≤
      stateEntropy (idTensorMap (dephN (1 - 2 * p) n) σ) - stateEntropy σ := by
  set Eσ := idTensorMap (dephN 0 n) σ
  have hE_cptp : IsKrausCPTP (dephN 0 n) := isKrausCPTP_dephN (by norm_num) (by norm_num) n
  have hEσ_psd : Eσ.PosSemidef := (idTensorMapLM_isKrausCPTP (δ := Fin 2) hE_cptp).map_posSemidef hσ
  have hEσ1 : Eσ.trace = 1 := by
    change (idTensorMapLM (dephN 0 n) σ).trace = 1
    rw [(idTensorMapLM_isKrausCPTP (δ := Fin 2) hE_cptp).trace_map, hσ1]
  -- Step 1: `S(Φ σ) - S(σ) ≥ 2 p (S(E σ) - S(σ))`.
  have hdeph := DephasingStorage.entropy_dephN_ge (c := 1 - 2 * p) (by linarith) (by linarith)
    n (Fin 2) σ hσ hσ1
  have hent1 : 2 * p * (stateEntropy Eσ - stateEntropy σ) ≤
      stateEntropy (idTensorMap (dephN (1 - 2 * p) n) σ) - stateEntropy σ := by linarith
  -- Step 2: `S(E σ) - S(σ) = D(σ ‖ E σ) ≥ 2 δ(σ, E σ)²`.
  have hpinsk := quantumPinsker hσ hσ1 hEσ_psd hEσ1 (ker_idTensorMap_dephN_zero_subset hσ)
  rw [quantumRelativeEntropy_dephN_zero_eq hσ] at hpinsk
  -- Step 3: `λ_sep - λ₀ ≤ Λ_Σ(E σ) - Λ_Σ(σ) ≤ 3 δ(σ, E σ)`.
  have hsep := pauliSum_dephN_zero_ge hσ hσ1
  have hlip := abs_pauliSum_sub_le hσ.isHermitian hEσ_psd.isHermitian (hσ1.trans hEσ1.symm)
  have hgap : (3 - Real.sqrt 6) / 2 - lam0 ≤ 3 * traceDistance σ Eσ := by
    rw [abs_le] at hlip
    linarith
  have hgap0 : 0 ≤ (3 - Real.sqrt 6) / 2 - lam0 := by linarith
  have hsq : ((3 - Real.sqrt 6) / 2 - lam0) ^ 2 ≤ 9 * traceDistance σ Eσ ^ 2 := by
    nlinarith [traceDistance_nonneg σ Eσ]
  have hent2 : (4 / 9 : ℝ) * p * ((3 - Real.sqrt 6) / 2 - lam0) ^ 2 ≤
      2 * p * (stateEntropy Eσ - stateEntropy σ) := by
    nlinarith
  exact hent2.trans hent1

end EntropyFloor

/-! ### Subgroup decomposition (Lemma `lem:dec`) & exact logical patterns (Corollary `cor:exact`) -/

section SubgroupDecomp

/-- Every additive subgroup of the finite space `Fin n → ZMod 2` is a `Fintype`. -/
private noncomputable instance subgroupFintype {n : ℕ}
    (G : AddSubgroup (Fin n → ZMod 2)) : Fintype G :=
  Fintype.ofFinite G

/-- The `n`-qubit Pauli `Z` operator `Z_F` indexed by a binary vector `F : Fin n → ZMod 2`,
acting as diagonal `(-1)^(F · x)` on `bitsEquiv n x`. -/
noncomputable def zOp {n : ℕ} (F : Fin n → ZMod 2) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun u =>
    (∏ i : Fin n, if F i = 0 ∨ (bitsEquiv n).symm u i = 0 then (1 : ℂ) else -1)

lemma zOp_herm {n : ℕ} (F : Fin n → ZMod 2) : (zOp F)ᴴ = zOp F := by
  unfold zOp
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext u
  rw [Pi.star_apply, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma zOp_mul {n : ℕ} (F G : Fin n → ZMod 2) : zOp F * zOp G = zOp (F + G) := by
  unfold zOp
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext u
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hbit : ∀ (a b : ZMod 2) (c : Fin 2),
      (if a = 0 ∨ c = 0 then (1 : ℂ) else -1) * (if b = 0 ∨ c = 0 then (1 : ℂ) else -1) =
        if a + b = 0 ∨ c = 0 then (1 : ℂ) else -1 := by
    have hZ : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    intro a b c
    rcases hZ a with rfl | rfl <;> rcases hZ b with rfl | rfl <;> fin_cases c <;> simp [h11]
  exact hbit (F i) (G i) ((bitsEquiv n).symm u i)

lemma zOp_zero {n : ℕ} : zOp (0 : Fin n → ZMod 2) = 1 := by
  unfold zOp
  ext u v
  by_cases huv : u = v <;> simp [Matrix.one_apply, huv]

lemma zOp_mul_self {n : ℕ} (F : Fin n → ZMod 2) : zOp F * zOp F = 1 := by
  rw [zOp_mul, DephasingStorageClifford.zmod2_add_self, zOp_zero]

lemma zOp_unitary {n : ℕ} (F : Fin n → ZMod 2) : (zOp F)ᴴ * zOp F = 1 := by
  rw [zOp_herm, zOp_mul_self]

/-- **Pauli-`Z` expansion of `dephN`**:
`dephN (1 - 2 p) n X = ∑ F, piBern p n F • (Z_F X Z_Fᴴ)`. -/
theorem dephN_eq_sum_zOp {n : ℕ} (p : ℝ) (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    dephN (1 - 2 * p) n X =
      ∑ F : Fin n → ZMod 2,
        (DephasingStorageClifford.piBern p n F : ℂ) • (zOp F * X * (zOp F)ᴴ) := by
  ext u v
  obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective u
  obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective v
  simp only [dephN, schur_apply, wt_bitsEquiv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ F : Fin n → ZMod 2,
      (zOp F * X * (zOp F)ᴴ) (bitsEquiv n x) (bitsEquiv n y) =
        (∏ i, if F i = 0 ∨ x i = 0 then (1 : ℂ) else -1) *
          (X (bitsEquiv n x) (bitsEquiv n y) *
            ∏ i, if F i = 0 ∨ y i = 0 then (1 : ℂ) else -1) := fun F => by
    rw [zOp_herm, zOp, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [Equiv.symm_apply_apply, mul_assoc]
  simp_rw [hterm]
  have hfactor :
      (∑ F : Fin n → ZMod 2,
        (DephasingStorageClifford.piBern p n F : ℂ) *
          ((∏ i, if F i = 0 ∨ x i = 0 then (1 : ℂ) else -1) *
            (X (bitsEquiv n x) (bitsEquiv n y) *
              ∏ i, if F i = 0 ∨ y i = 0 then (1 : ℂ) else -1))) =
      (∑ F : Fin n → ZMod 2,
        ∏ i : Fin n,
          ((if F i = 0 then (1 - p : ℂ) else (p : ℂ)) *
            ((if F i = 0 ∨ x i = 0 then (1 : ℂ) else -1) *
              (if F i = 0 ∨ y i = 0 then (1 : ℂ) else -1)))) *
        X (bitsEquiv n x) (bitsEquiv n y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ => ?_
    have hpiC : (DephasingStorageClifford.piBern p n F : ℂ) =
        ∏ i : Fin n, if F i = 0 then (1 - p : ℂ) else (p : ℂ) := by
      unfold DephasingStorageClifford.piBern
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
    rw [hpiC, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [hfactor]
  congr 1
  rw [← Fintype.prod_sum
    (fun (i : Fin n) (a : ZMod 2) =>
      (if a = 0 then (1 - p : ℂ) else (p : ℂ)) *
        ((if a = 0 ∨ x i = 0 then (1 : ℂ) else -1) *
          (if a = 0 ∨ y i = 0 then (1 : ℂ) else -1)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  have hbit : ∀ a b : Fin 2, coef (1 - 2 * p) a b =
      (if (0 : ZMod 2) = 0 then (1 - p : ℂ) else (p : ℂ)) *
        ((if (0 : ZMod 2) = 0 ∨ a = 0 then (1 : ℂ) else -1) *
          (if (0 : ZMod 2) = 0 ∨ b = 0 then (1 : ℂ) else -1)) +
      (if (1 : ZMod 2) = 0 then (1 - p : ℂ) else (p : ℂ)) *
        ((if (1 : ZMod 2) = 0 ∨ a = 0 then (1 : ℂ) else -1) *
          (if (1 : ZMod 2) = 0 ∨ b = 0 then (1 : ℂ) else -1)) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [coef] <;> ring
  exact hbit (x i) (y i)

/-- The subgroup pinching channel `E_G(X) = |G|⁻¹ ∑_{g ∈ G} Z_g X Z_gᴴ`. -/
noncomputable def pinchSubgroup {n : ℕ} (G : AddSubgroup (Fin n → ZMod 2)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ where
  toFun X := ((Fintype.card G : ℝ)⁻¹ : ℂ) • ∑ g : G, zOp g.val * X * (zOp g.val)ᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

theorem isKrausCPTP_pinchSubgroup {n : ℕ} (G : AddSubgroup (Fin n → ZMod 2)) :
    IsKrausCPTP (pinchSubgroup G) := by
  let eG := Fintype.equivFin G
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨⟨0, G.zero_mem⟩⟩
  have hsq : ((Real.sqrt ((Fintype.card G : ℝ)⁻¹) : ℝ) : ℂ) *
      ((Real.sqrt ((Fintype.card G : ℝ)⁻¹) : ℝ) : ℂ) = ((Fintype.card G : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
  refine ⟨Fintype.card G, fun k =>
      ((Real.sqrt ((Fintype.card G : ℝ)⁻¹) : ℝ) : ℂ) • zOp (eG.symm k).val, fun X => ?_, ?_⟩
  · simp only [pinchSubgroup, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mul, Matrix.mul_smul,
      conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_smul]
    simp_rw [hsq, ← Finset.smul_sum]
    congr 1
    exact (eG.symm.sum_comp (fun g : G => zOp g.val * X * (zOp g.val)ᴴ)).symm
  · simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, zOp_unitary]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hmul : (Fintype.card G : ℂ) * ((Fintype.card G : ℝ)⁻¹ : ℂ) = 1 := by
      rw [Complex.ofReal_natCast]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne')
    rw [hmul, one_smul]

/-- Subgroup weight `μ_G(p) = ∑_F min_{g ∈ G} w_{F + g}` (note: summing over all `F ∈ F₂^n`
and taking the minimum over the coset `F + G` equals `∑_{c ∈ F₂^n / G} |G| min_{H ∈ c} w_H`). -/
noncomputable def muSubgroup {n : ℕ} (G : AddSubgroup (Fin n → ZMod 2)) (p : ℝ) : ℝ :=
  ∑ F : Fin n → ZMod 2,
    (Finset.univ : Finset G).inf' ⟨⟨0, G.zero_mem⟩, Finset.mem_univ _⟩
      (fun g => DephasingStorageClifford.piBern p n (F + g.val))

lemma muSubgroup_bounds {n : ℕ} (G : AddSubgroup (Fin n → ZMod 2))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ muSubgroup G p ∧ muSubgroup G p ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun F _ =>
      Finset.le_inf' _ _ fun g _ => DephasingStorageClifford.piBern_nonneg hp0 hp1 n _
  · calc muSubgroup G p
        ≤ ∑ F : Fin n → ZMod 2, DephasingStorageClifford.piBern p n F := by
          refine Finset.sum_le_sum fun F _ => ?_
          have h := Finset.inf'_le (f := fun g : G =>
              DephasingStorageClifford.piBern p n (F + g.val))
            (Finset.mem_univ ⟨0, G.zero_mem⟩)
          simpa using h
      _ = 1 := DephasingStorageClifford.sum_piBern p n

/-- **Lemma `lem:dec`** (`docs/new-results/bgh-log-general.tex`): for every subgroup `G ≤ F₂^n`,
there exist Kraus CPTP maps `Ψ₁, Ψ₂` on `C` such that
`dephN (1 - 2 p) n = μ_G • (Ψ₁ ∘ E_G) + (1 - μ_G) • Ψ₂`. -/
theorem dephN_subgroup_decomp {n : ℕ} (G : AddSubgroup (Fin n → ZMod 2))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (Ψ₁ Ψ₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      IsKrausCPTP Ψ₁ ∧ IsKrausCPTP Ψ₂ ∧
      ∀ X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        dephN (1 - 2 * p) n X =
          (muSubgroup G p : ℂ) • Ψ₁ (pinchSubgroup G X) +
            ((1 - muSubgroup G p : ℝ) : ℂ) • Ψ₂ X := by
  set μ := muSubgroup G p
  have hμ := muSubgroup_bounds G hp0 hp1
  let mF : (Fin n → ZMod 2) → ℝ := fun F =>
    (Finset.univ : Finset G).inf' ⟨⟨0, G.zero_mem⟩, Finset.mem_univ _⟩
      (fun g => DephasingStorageClifford.piBern p n (F + g.val))
  have hmF_nonneg : ∀ F, 0 ≤ mF F := fun F =>
    Finset.le_inf' _ _ fun g _ => DephasingStorageClifford.piBern_nonneg hp0 hp1 n _
  have hmF_le : ∀ F, mF F ≤ DephasingStorageClifford.piBern p n F := fun F => by
    have h := Finset.inf'_le (f := fun g : G =>
        DephasingStorageClifford.piBern p n (F + g.val))
      (Finset.mem_univ ⟨0, G.zero_mem⟩)
    simpa using h
  have hmF_inv : ∀ F (g : G), mF (F + g.val) = mF F := fun F g => by
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun h _ => ?_
      have hmem : h.val - g.val ∈ G := G.sub_mem h.property g.property
      have h1 := Finset.inf'_le (f := fun k : G =>
          DephasingStorageClifford.piBern p n (F + g.val + k.val))
        (Finset.mem_univ ⟨h.val - g.val, hmem⟩)
      have hadd : F + g.val + (h.val - g.val) = F + h.val := by abel
      rwa [hadd] at h1
    · refine Finset.le_inf' _ _ fun h _ => ?_
      have hmem : g.val + h.val ∈ G := G.add_mem g.property h.property
      have h1 := Finset.inf'_le (f := fun k : G =>
          DephasingStorageClifford.piBern p n (F + k.val))
        (Finset.mem_univ ⟨g.val + h.val, hmem⟩)
      have hadd : F + (g.val + h.val) = F + g.val + h.val := by abel
      rwa [hadd] at h1
  -- Helper: any nonnegative Pauli-`Z` mixture with weights summing to `1` is Kraus CPTP.
  have mkPauliZCPTP : ∀ (q : (Fin n → ZMod 2) → ℝ), (∀ F, 0 ≤ q F) → (∑ F, q F = 1) →
      ∃ Ψ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        IsKrausCPTP Ψ ∧ ∀ X, Ψ X = ∑ F, (q F : ℂ) • (zOp F * X * (zOp F)ᴴ) := by
    intro q hq0 hq1
    let Ψ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
      { toFun := fun X => ∑ F, (q F : ℂ) • (zOp F * X * (zOp F)ᴴ)
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
        map_smul' := fun c X => by
          simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun F _ => smul_comm _ _ _ }
    let eF := Fintype.equivFin (Fin n → ZMod 2)
    refine ⟨Ψ, ⟨Fintype.card (Fin n → ZMod 2),
      fun k => ((Real.sqrt (q (eF.symm k)) : ℝ) : ℂ) • zOp (eF.symm k), fun X => ?_, ?_⟩,
      fun _ => rfl⟩
    · simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mul, Matrix.mul_smul,
        conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_smul]
      have hsq : ∀ F, ((Real.sqrt (q F) : ℝ) : ℂ) * ((Real.sqrt (q F) : ℝ) : ℂ) = (q F : ℂ) :=
        fun F => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq0 F)]
      simp_rw [hsq]
      exact (eF.symm.sum_comp (fun F => (q F : ℂ) • (zOp F * X * (zOp F)ᴴ))).symm
    · simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, zOp_unitary]
      have hsq : ∀ F, ((Real.sqrt (q F) : ℝ) : ℂ) * ((Real.sqrt (q F) : ℝ) : ℂ) = (q F : ℂ) :=
        fun F => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq0 F)]
      simp_rw [hsq, ← Finset.sum_smul]
      have hsumC : ∑ k : Fin (Fintype.card (Fin n → ZMod 2)), (q (eF.symm k) : ℂ) = 1 := by
        rw [eF.symm.sum_comp (fun F => (q F : ℂ)), ← Complex.ofReal_sum, hq1, Complex.ofReal_one]
      rw [hsumC, one_smul]
  -- Define normalized weights `q₁` (for `Ψ₁`) and `q₂` (for `Ψ₂`).
  let q₁ : (Fin n → ZMod 2) → ℝ := fun F =>
    if μ = 0 then (if F = 0 then 1 else 0) else mF F / μ
  let q₂ : (Fin n → ZMod 2) → ℝ := fun F =>
    if 1 - μ = 0 then (if F = 0 then 1 else 0)
    else (DephasingStorageClifford.piBern p n F - mF F) / (1 - μ)
  have hq₁0 : ∀ F, 0 ≤ q₁ F := fun F => by
    unfold q₁; split_ifs
    · norm_num
    · norm_num
    · exact div_nonneg (hmF_nonneg F) hμ.1
  have hq₁1 : ∑ F, q₁ F = 1 := by
    unfold q₁; split_ifs with h
    · simp
    · rw [← Finset.sum_div]; exact div_self h
  have hq₂0 : ∀ F, 0 ≤ q₂ F := fun F => by
    unfold q₂; split_ifs
    · norm_num
    · norm_num
    · exact div_nonneg (sub_nonneg.mpr (hmF_le F)) (by linarith [hμ.2])
  have hq₂1 : ∑ F, q₂ F = 1 := by
    unfold q₂; split_ifs with h
    · simp
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, DephasingStorageClifford.sum_piBern]
      exact div_self h
  obtain ⟨Ψ₁, hΨ₁, hΨ₁_eq⟩ := mkPauliZCPTP q₁ hq₁0 hq₁1
  obtain ⟨Ψ₂, hΨ₂, hΨ₂_eq⟩ := mkPauliZCPTP q₂ hq₂0 hq₂1
  refine ⟨Ψ₁, Ψ₂, hΨ₁, hΨ₂, fun X => ?_⟩
  rw [dephN_eq_sum_zOp, hΨ₁_eq, hΨ₂_eq]
  -- Key identity: `∑ F, mF F • (Z_F (E_G X) Z_Fᴴ) = ∑ F, mF F • (Z_F X Z_Fᴴ)` since `mF` is
  -- `G`-invariant!
  have hpinch_id :
      ∑ F : Fin n → ZMod 2, (mF F : ℂ) • (zOp F * pinchSubgroup G X * (zOp F)ᴴ) =
        ∑ F : Fin n → ZMod 2, (mF F : ℂ) • (zOp F * X * (zOp F)ᴴ) := by
    have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨⟨0, G.zero_mem⟩⟩
    simp only [pinchSubgroup, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    have hpull : ∀ F : Fin n → ZMod 2, ∀ g : G,
        (mF F : ℂ) • (((Fintype.card G : ℝ)⁻¹ : ℂ) •
          (zOp F * (zOp g.val * X * (zOp g.val)ᴴ) * (zOp F)ᴴ)) =
        ((Fintype.card G : ℝ)⁻¹ : ℂ) • ((mF (F + g.val) : ℂ) •
          (zOp (F + g.val) * X * (zOp (F + g.val))ᴴ)) := fun F g => by
      rw [hmF_inv F g, smul_comm]
      congr 2
      have hcomm : zOp g.val * zOp F = zOp (F + g.val) := by
        rw [zOp_mul, add_comm]
      rw [zOp_herm, zOp_herm, zOp_herm, Matrix.mul_assoc, Matrix.mul_assoc, hcomm,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, zOp_mul]
    simp_rw [hpull]
    rw [Finset.sum_comm]
    have hshift : ∀ g : G,
        ∑ F : Fin n → ZMod 2,
          ((Fintype.card G : ℝ)⁻¹ : ℂ) • ((mF (F + g.val) : ℂ) •
            (zOp (F + g.val) * X * (zOp (F + g.val))ᴴ)) =
        ((Fintype.card G : ℝ)⁻¹ : ℂ) • ∑ F : Fin n → ZMod 2,
          (mF F : ℂ) • (zOp F * X * (zOp F)ᴴ) := fun g => by
      let term : (Fin n → ZMod 2) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
        fun F => (mF F : ℂ) • (zOp F * X * (zOp F)ᴴ)
      rw [← Finset.smul_sum]
      exact congrArg (((Fintype.card G : ℝ)⁻¹ : ℂ) • ·)
        (Equiv.sum_comp (Equiv.addRight g.val) term)
    simp_rw [hshift, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hmul : (Fintype.card G : ℂ) * ((Fintype.card G : ℝ)⁻¹ : ℂ) = 1 := by
      rw [Complex.ofReal_natCast]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne')
    rw [hmul, one_smul]
  have hsum_mF : ∑ x : Fin n → ZMod 2, mF x = μ := rfl
  have hterm1 : (μ : ℂ) • ∑ F, (q₁ F : ℂ) • (zOp F * pinchSubgroup G X * (zOp F)ᴴ) =
      ∑ F, (mF F : ℂ) • (zOp F * X * (zOp F)ᴴ) := by
    by_cases hμ0 : μ = 0
    · have hm0 : ∀ F, mF F = 0 := fun F =>
        le_antisymm (by
          have hle := Finset.single_le_sum (fun x _ => hmF_nonneg x) (Finset.mem_univ F)
          rw [hsum_mF, hμ0] at hle
          exact hle) (hmF_nonneg F)
      rw [hμ0, Complex.ofReal_zero, zero_smul]
      exact (Finset.sum_eq_zero fun F _ => by rw [hm0 F, Complex.ofReal_zero, zero_smul]).symm
    · rw [Finset.smul_sum, ← hpinch_id]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [smul_smul]
      congr 1
      unfold q₁
      rw [ite_eq_right hμ0, Complex.ofReal_div]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hμ0)
  have hterm2 : ((1 - μ : ℝ) : ℂ) • ∑ F, (q₂ F : ℂ) • (zOp F * X * (zOp F)ᴴ) =
      ∑ F, ((DephasingStorageClifford.piBern p n F - mF F : ℝ) : ℂ) •
        (zOp F * X * (zOp F)ᴴ) := by
    by_cases hμ1 : 1 - μ = 0
    · have hrem0 : ∀ F, DephasingStorageClifford.piBern p n F - mF F = 0 := fun F => by
        have hsum0 : ∑ x, (DephasingStorageClifford.piBern p n x - mF x) = 0 := by
          rw [Finset.sum_sub_distrib, DephasingStorageClifford.sum_piBern, hsum_mF]
          exact hμ1
        exact le_antisymm (by
          have hle := Finset.single_le_sum (fun x _ => sub_nonneg.mpr (hmF_le x))
            (Finset.mem_univ F)
          rwa [hsum0] at hle) (sub_nonneg.mpr (hmF_le F))
      rw [hμ1, Complex.ofReal_zero, zero_smul]
      exact (Finset.sum_eq_zero fun F _ => by rw [hrem0 F, Complex.ofReal_zero, zero_smul]).symm
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [smul_smul]
      congr 1
      unfold q₂
      rw [ite_eq_right hμ1, Complex.ofReal_div]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hμ1)
  rw [hterm1, hterm2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [← add_smul]
  congr 1
  push_cast; ring

/-- **Lemma `lem:dec` applied to `Λ_V`**: for every subgroup `G ≤ F₂^n` and unitary `V` on `R`,
`μ_G (Λ_V(E_G σ) - Λ_V(σ)) ≤ Λ_V(Φ σ) - Λ_V(σ)`. -/
theorem helstrom_dephN_sub_ge_of_subgroup {n : ℕ} (G : AddSubgroup (Fin n → ZMod 2))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ} (hσ : σ.PosSemidef) :
    muSubgroup G p * (helstrom V (idTensorMap (pinchSubgroup G) σ) - helstrom V σ) ≤
      helstrom V (idTensorMap (dephN (1 - 2 * p) n) σ) - helstrom V σ := by
  obtain ⟨Ψ₁, Ψ₂, hΨ₁, hΨ₂, hdec⟩ := dephN_subgroup_decomp G hp0 hp1
  have hμ := muSubgroup_bounds G hp0 hp1
  have hmap : idTensorMap (dephN (1 - 2 * p) n) σ =
      (muSubgroup G p : ℂ) • idTensorMap Ψ₁ (idTensorMap (pinchSubgroup G) σ) +
      ((1 - muSubgroup G p : ℝ) : ℂ) • idTensorMap Ψ₂ σ := by
    have hblk : ∀ i j, bipartiteBlock (idTensorMap (pinchSubgroup G) σ) i j =
        pinchSubgroup G (bipartiteBlock σ i j) := fun i j => by
      ext x y; simp [bipartiteBlock_apply, idTensorMap_apply]
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [idTensorMap_apply, hblk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hb := congrFun (congrFun (hdec (bipartiteBlock σ i j)) x) y
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hb
  have hE_psd : (idTensorMap (pinchSubgroup G) σ).PosSemidef :=
    (idTensorMapLM_isKrausCPTP (δ := Fin 2) (isKrausCPTP_pinchSubgroup G)).map_posSemidef hσ
  have h1_psd : (idTensorMap Ψ₁ (idTensorMap (pinchSubgroup G) σ)).PosSemidef :=
    (idTensorMapLM_isKrausCPTP (δ := Fin 2) hΨ₁).map_posSemidef hE_psd
  have h2_psd : (idTensorMap Ψ₂ σ).PosSemidef :=
    (idTensorMapLM_isKrausCPTP (δ := Fin 2) hΨ₂).map_posSemidef hσ
  have hconc := helstrom_concave hV hμ.1 hμ.2 h1_psd.isHermitian h2_psd.isHermitian
  have hm1 := helstrom_le_idTensorMap hΨ₁ hV hE_psd.isHermitian
  have hm2 := helstrom_le_idTensorMap hΨ₂ hV hσ.isHermitian
  rw [hmap]
  nlinarith

/-- **Lemma `lem:dec` applied to `Λ_Σ`**: for every subgroup `G ≤ F₂^n`,
`μ_G (Λ_Σ(E_G σ) - Λ_Σ(σ)) ≤ Λ_Σ(Φ σ) - Λ_Σ(σ)`. -/
theorem pauliSum_dephN_sub_ge_of_subgroup {n : ℕ} (G : AddSubgroup (Fin n → ZMod 2))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {σ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ} (hσ : σ.PosSemidef) :
    muSubgroup G p * (pauliSum (idTensorMap (pinchSubgroup G) σ) - pauliSum σ) ≤
      pauliSum (idTensorMap (dephN (1 - 2 * p) n) σ) - pauliSum σ := by
  have hX := helstrom_dephN_sub_ge_of_subgroup G hp0 hp1 FinTwo.pauliX_conjTranspose_mul_self hσ
  have hY := helstrom_dephN_sub_ge_of_subgroup G hp0 hp1 FinTwo.pauliY_conjTranspose_mul_self hσ
  have hZ := helstrom_dephN_sub_ge_of_subgroup G hp0 hp1 FinTwo.pauliZ_conjTranspose_mul_self hσ
  unfold pauliSum
  linarith

/-- The two-element subgroup `{0, F}` of `Fin n → ZMod 2`. -/
def pairSubgroup {n : ℕ} (F : Fin n → ZMod 2) : AddSubgroup (Fin n → ZMod 2) where
  carrier := {g | g = 0 ∨ g = F}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · rw [ha, hb]; exact Or.inl (add_zero 0)
    · rw [ha, hb]; exact Or.inr (zero_add F)
    · rw [ha, hb]; exact Or.inr (add_zero F)
    · rw [ha, hb]; exact Or.inl (DephasingStorageClifford.zmod2_add_self F)
  neg_mem' := by
    rintro a (ha | ha)
    · rw [ha]; exact Or.inl neg_zero
    · rw [ha]
      exact Or.inr (neg_eq_of_add_eq_zero_right (DephasingStorageClifford.zmod2_add_self F))

/-- Hamming weight of `F : Fin n → ZMod 2`. -/
def hammingWeight {n : ℕ} (F : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n => F i ≠ 0).card

/-- **Lemma `lem:dec` (pair subgroup)**: for `G = {0, F}`,
`μ_G(p) = 2 * DephasingStorageClifford.mu p (hammingWeight F)`. -/
theorem muSubgroup_pair {n : ℕ} (F : Fin n → ZMod 2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    muSubgroup (pairSubgroup F) p = 2 * DephasingStorageClifford.mu p (hammingWeight F) := by
  set S := Finset.univ.filter fun i : Fin n => F i ≠ 0
  have hinf : ∀ H : Fin n → ZMod 2,
      (Finset.univ : Finset (pairSubgroup F)).inf'
        ⟨⟨0, (pairSubgroup F).zero_mem⟩, Finset.mem_univ _⟩
        (fun g => DephasingStorageClifford.piBern p n (H + g.val)) =
      min (DephasingStorageClifford.piBern p n H)
        (DephasingStorageClifford.piBern p n (H + F)) := fun H => by
    apply le_antisymm
    · refine le_min ?_ ?_
      · simpa using Finset.inf'_le
          (f := fun g : pairSubgroup F => DephasingStorageClifford.piBern p n (H + g.val))
          (Finset.mem_univ ⟨0, Or.inl rfl⟩)
      · exact Finset.inf'_le
          (f := fun g : pairSubgroup F => DephasingStorageClifford.piBern p n (H + g.val))
          (Finset.mem_univ ⟨F, Or.inr rfl⟩)
    · refine Finset.le_inf' _ _ fun g _ => ?_
      rcases g.property with h0 | hF
      · simp [h0]
      · simp [hF]
  unfold muSubgroup
  simp_rw [hinf]
  -- Split `Fin n` into `S = supp F` and `Sᶜ`; on `Sᶜ`, `H` and `H + F` agree identically.
  let eS : Fin S.card ≃ {i : Fin n // i ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eR : Fin (Finset.univ \ S).card ≃ {i : Fin n // i ∈ Finset.univ \ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (Finset.univ \ S))).symm
  let eC : (Fin S.card ⊕ Fin (Finset.univ \ S).card) ≃ Fin n :=
    { toFun := Sum.elim (fun k => (eS k).val) (fun k => (eR k).val)
      invFun := fun i =>
        if hi : i ∈ S then Sum.inl (eS.symm ⟨i, hi⟩)
        else Sum.inr (eR.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      left_inv := fun z => by
        rcases z with k | k
        · have h := (eS k).property; simp [h]
        · have h := (Finset.mem_sdiff.mp (eR k).property).2; simp [h]
      right_inv := fun i => by
        by_cases hi : i ∈ S <;> simp [hi] }
  let eBits :
      ((Fin S.card → ZMod 2) × (Fin (Finset.univ \ S).card → ZMod 2)) ≃ (Fin n → ZMod 2) :=
    { toFun := fun ⟨a, b⟩ i =>
        if hi : i ∈ S then a (eS.symm ⟨i, hi⟩)
        else b (eR.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      invFun := fun H => (fun k => H (eS k).val, fun k => H (eR k).val)
      left_inv := fun ⟨a, b⟩ => by
        ext k
        · have h := (eS k).property; simp [h]
        · have h := (Finset.mem_sdiff.mp (eR k).property).2; simp [h]
      right_inv := fun H => by
        funext i; by_cases hi : i ∈ S <;> simp [hi] }
  have hpi : ∀ a b,
      DephasingStorageClifford.piBern p n (eBits (a, b)) =
        DephasingStorageClifford.piBern p S.card a *
          DephasingStorageClifford.piBern p (Finset.univ \ S).card b := fun a b => by
    unfold DephasingStorageClifford.piBern
    rw [← Fintype.prod_equiv eC (fun z => if eBits (a, b) (eC z) = 0 then 1 - p else p)
      (fun i => if eBits (a, b) i = 0 then 1 - p else p) (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      have h := (eS k).property; simp [eC, eBits, h]
    · refine Finset.prod_congr rfl fun k _ => ?_
      have h := (Finset.mem_sdiff.mp (eR k).property).2; simp [eC, eBits, h]
  have hadd : ∀ a b, eBits (a, b) + F = eBits (a + fun _ => 1, b) := fun a b => by
    funext i
    by_cases hi : i ∈ S
    · have hFi : F i = 1 := by
        have hne := (Finset.mem_filter.mp hi).2
        generalize hv : F i = v at hne ⊢
        fin_cases v
        · exact absurd rfl hne
        · rfl
      simp [eBits, hi, hFi]
    · have hFi : F i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [eBits, hi, hFi]
  rw [← Fintype.sum_equiv eBits _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hterm : ∀ a b,
      min (DephasingStorageClifford.piBern p n (eBits (a, b)))
        (DephasingStorageClifford.piBern p n (eBits (a, b) + F)) =
      min (DephasingStorageClifford.piBern p S.card a)
        (DephasingStorageClifford.piBern p S.card (a + fun _ => 1)) *
        DephasingStorageClifford.piBern p (Finset.univ \ S).card b := fun a b => by
    rw [hadd, hpi, hpi]
    exact (min_mul_of_nonneg _ _ (DephasingStorageClifford.piBern_nonneg hp0 hp1 _ b)).symm
  simp_rw [hterm, ← Finset.mul_sum, DephasingStorageClifford.sum_piBern, mul_one]
  unfold DephasingStorageClifford.mu DephasingStorageClifford.lam hammingWeight
  ring

/-- The coordinate subgroup `F₂^S = {g | ∀ i ∉ S, g i = 0}` for `S : Finset (Fin n)`. -/
def coordSubgroup {n : ℕ} (S : Finset (Fin n)) : AddSubgroup (Fin n → ZMod 2) where
  carrier := {g | ∀ i, i ∉ S → g i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  neg_mem' := fun ha i hi => by simp [ha i hi]

/-- **Lemma `lem:dec` (coordinate subgroup)**: for `G = F₂^S` and `0 ≤ p ≤ 1 / 2`,
`μ_G(p) = (2 * p) ^ S.card`. -/
theorem muSubgroup_coord {n : ℕ} (S : Finset (Fin n)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    muSubgroup (coordSubgroup S) p = (2 * p) ^ S.card := by
  have h1p : p ≤ 1 - p := by linarith
  have hsplit : ∀ f : Fin n → ℝ,
      ∏ i : Fin n, f i = (∏ i ∈ S, f i) * ∏ i ∈ Finset.univ \ S, f i := fun f => by
    rw [← Finset.prod_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hinf : ∀ H : Fin n → ZMod 2,
      (Finset.univ : Finset (coordSubgroup S)).inf'
        ⟨⟨0, (coordSubgroup S).zero_mem⟩, Finset.mem_univ _⟩
        (fun g => DephasingStorageClifford.piBern p n (H + g.val)) =
      p ^ S.card * ∏ i ∈ Finset.univ \ S, if H i = 0 then 1 - p else p := fun H => by
    -- The minimizer on the coset `H + F₂^S` sets every coordinate in `S` to `1`.
    let g0 : Fin n → ZMod 2 := fun i => if i ∈ S then H i + 1 else 0
    have hg0 : g0 ∈ coordSubgroup S := fun i hi => by simp [g0, hi]
    apply le_antisymm
    · refine (Finset.inf'_le (f := fun g : coordSubgroup S =>
          DephasingStorageClifford.piBern p n (H + g.val))
        (Finset.mem_univ ⟨g0, hg0⟩)).trans (le_of_eq ?_)
      unfold DephasingStorageClifford.piBern
      rw [hsplit]
      congr 1
      · calc ∏ i ∈ S, (if (H + g0) i = 0 then 1 - p else p)
            = ∏ _i ∈ S, p := by
              refine Finset.prod_congr rfl fun i hi => ?_
              have hval : (H + g0) i = 1 := by
                simp only [Pi.add_apply, g0, hi, ↓reduceIte]
                have h2 : H i + H i = 0 := by
                  generalize H i = v; fin_cases v <;> decide
                rw [← add_assoc, h2, zero_add]
              simp [hval]
          _ = p ^ S.card := by simp
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp [g0, hni]
    · refine Finset.le_inf' _ _ fun g _ => ?_
      unfold DephasingStorageClifford.piBern
      rw [hsplit]
      have hS : p ^ S.card ≤ ∏ i ∈ S, if (H + g.val) i = 0 then 1 - p else p := by
        calc p ^ S.card = ∏ _i ∈ S, p := by simp
          _ ≤ ∏ i ∈ S, if (H + g.val) i = 0 then 1 - p else p :=
              Finset.prod_le_prod₀ (fun _ _ => hp0) (fun i _ => by split_ifs <;> linarith)
      have hR : ∏ i ∈ Finset.univ \ S, (if (H + g.val) i = 0 then 1 - p else p) =
          ∏ i ∈ Finset.univ \ S, (if H i = 0 then 1 - p else p) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp [g.property i hni]
      rw [hR]
      exact mul_le_mul_of_nonneg_right hS
        (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith)
  unfold muSubgroup
  simp_rw [hinf, ← Finset.mul_sum]
  -- Sum `∏_{i ∉ S} (if H i = 0 then 1 - p else p)` over all `H`: each coordinate in `S` gives `2`
  -- and each coordinate outside `S` gives `(1 - p) + p = 1`, total `2 ^ S.card`.
  have hsum : ∑ H : Fin n → ZMod 2,
      (∏ i ∈ Finset.univ \ S, if H i = 0 then 1 - p else p) = (2 : ℝ) ^ S.card := by
    have hrew : ∀ H : Fin n → ZMod 2,
        (∏ i ∈ Finset.univ \ S, if H i = 0 then 1 - p else p) =
        ∏ i : Fin n, if i ∈ S then (1 : ℝ) else (if H i = 0 then 1 - p else p) := fun H => by
      rw [hsplit]
      have h1 : ∏ i ∈ S, (if i ∈ S then (1 : ℝ) else (if H i = 0 then 1 - p else p)) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [hi]
      have h2 : ∏ i ∈ Finset.univ \ S,
          (if i ∈ S then (1 : ℝ) else (if H i = 0 then 1 - p else p)) =
          ∏ i ∈ Finset.univ \ S, if H i = 0 then 1 - p else p :=
        Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
      rw [h1, one_mul, h2]
    simp_rw [hrew]
    rw [← Fintype.prod_sum
      (fun (i : Fin n) (x : ZMod 2) => if i ∈ S then (1 : ℝ) else (if x = 0 then 1 - p else p))]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have hcoord : ∀ i : Fin n,
        (∑ x : ZMod 2, if i ∈ S then (1 : ℝ) else (if x = 0 then 1 - p else p)) =
        if i ∈ S then 2 else 1 := fun i => by
      rw [huniv, Finset.sum_pair (by decide)]
      by_cases hi : i ∈ S
      · simp [hi]; norm_num
      · simp [hi]
    simp_rw [hcoord, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hf : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
    rw [hf]
  rw [hsum, mul_pow, mul_comm]

/-- **Corollary `cor:exact` (Exact logical patterns)** (`docs/new-results/bgh-log-general.tex`):
if `V` is a unitary involution on `R` and `Z_F` acts on `σ` as `V` on `R`
(`(1 ⊗ Z_F) σ (1 ⊗ Z_F)ᴴ = (V ⊗ 1) σ (V ⊗ 1)ᴴ`), then
`μ_{|F|}(p) (1 - 2 Λ_V(σ)) ≤ Λ_V(Φ σ) - Λ_V(σ)`. -/
theorem helstrom_dephN_sub_ge_of_exact_logical {n : ℕ} (F : Fin n → ZMod 2)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1) (hVV : V * V = 1)
    {σ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ} (hσ : σ.PosSemidef)
    (hact : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F) * σ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F)ᴴ = onRef V * σ * (onRef V)ᴴ) :
    DephasingStorageClifford.mu p (hammingWeight F) * (1 - 2 * helstrom V σ) ≤
      helstrom V (idTensorMap (dephN (1 - 2 * p) n) σ) - helstrom V σ := by
  by_cases hF0 : F = 0
  · subst hF0
    have hact1 : σ = onRef V * σ * (onRef V)ᴴ := by
      simpa [zOp_zero, one_kronecker_one] using hact
    have hlam : helstrom V σ = 1 / 2 := by
      unfold helstrom traceDistance
      rw [← hact1, sub_self, CFC.abs_zero, trace_zero, Complex.zero_re]; ring
    have hmono := helstrom_le_idTensorMap (isKrausCPTP_dephN (c := 1 - 2 * p) (by linarith)
      (by linarith) n) hV hσ.isHermitian
    rw [hlam] at hmono ⊢
    linarith
  · have hdec := helstrom_dephN_sub_ge_of_subgroup (pairSubgroup F) hp0 hp1 hV hσ
    rw [muSubgroup_pair F hp0 hp1] at hdec
    have hcard : Fintype.card (pairSubgroup F) = 2 := by
      let e : Fin 2 ≃ pairSubgroup F :=
        { toFun := fun k => if k = 0 then ⟨0, Or.inl rfl⟩ else ⟨F, Or.inr rfl⟩
          invFun := fun g => if g.val = 0 then 0 else 1
          left_inv := fun k => by fin_cases k <;> simp [hF0]
          right_inv := fun g => by
            rcases g.property with h | h <;> ext <;> simp [h, hF0] }
      rw [← Fintype.card_congr e, Fintype.card_fin]
    have hpinch : idTensorMap (pinchSubgroup (pairSubgroup F)) σ =
        ((1 / 2 : ℝ) : ℂ) • σ + ((1 / 2 : ℝ) : ℂ) • (onRef V * σ * (onRef V)ᴴ) := by
      have hsumG : ∀ f : pairSubgroup F → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
          ∑ g : pairSubgroup F, f g = f ⟨0, Or.inl rfl⟩ + f ⟨F, Or.inr rfl⟩ := by
        intro f
        let e : Fin 2 ≃ pairSubgroup F :=
          { toFun := fun k => if k = 0 then ⟨0, Or.inl rfl⟩ else ⟨F, Or.inr rfl⟩
            invFun := fun g => if g.val = 0 then 0 else 1
            left_inv := fun k => by fin_cases k <;> simp [hF0]
            right_inv := fun g => by
              rcases g.property with h | h <;> ext <;> simp [h, hF0] }
        rw [← Fintype.sum_equiv e (fun k => f (e k)) f (fun _ => rfl), Fin.sum_univ_two]
        simp [e]
      have hconjF : ∀ i j : Fin 2,
          zOp F * bipartiteBlock σ i j * (zOp F)ᴴ =
            bipartiteBlock (onRef V * σ * (onRef V)ᴴ) i j := fun i j => by
        rw [← hact, conjTranspose_kronecker, conjTranspose_one, zOp_herm]
        set d : Fin (2 ^ n) → ℂ := fun u =>
          ∏ k : Fin n, if F k = 0 ∨ (bitsEquiv n).symm u k = 0 then (1 : ℂ) else -1
        have hkron : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp F =
            Matrix.diagonal fun p : Fin 2 × Fin (2 ^ n) => d p.2 := by
          ext ⟨a, x⟩ ⟨b, y⟩
          by_cases h : (a, x) = (b, y)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            simp [zOp, d, kroneckerMap_apply]
          · simp only [Matrix.diagonal_apply_ne _ h, kroneckerMap_apply, Matrix.one_apply, zOp,
              Matrix.diagonal_apply]
            by_cases hab : a = b
            · subst hab
              have hxy : x ≠ y := fun he => h (by rw [he])
              simp [hxy]
            · simp [hab]
        rw [hkron]
        ext x y
        change (Matrix.diagonal d * bipartiteBlock σ i j * Matrix.diagonal d) x y =
          ((Matrix.diagonal fun p : Fin 2 × Fin (2 ^ n) => d p.2) * σ *
            (Matrix.diagonal fun p : Fin 2 × Fin (2 ^ n) => d p.2)) (i, x) (j, y)
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
        rfl
      ext ⟨i, x⟩ ⟨j, y⟩
      simp only [idTensorMap_apply, pinchSubgroup, LinearMap.coe_mk, AddHom.coe_mk, hcard, hsumG,
        zOp_zero, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hconjF, Matrix.smul_apply,
        Matrix.add_apply, bipartiteBlock_apply, smul_eq_mul]
      push_cast; ring
    have hmix : helstrom V (idTensorMap (pinchSubgroup (pairSubgroup F)) σ) = 1 / 2 := by
      rw [hpinch]
      have hm := helstrom_mix_logical hVV σ (a := 1 / 2) (le_refl _)
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h12] at hm
      linarith
    rw [hmix] at hdec
    linarith

end SubgroupDecomp

/-! ### Lemma `lem:func`(viii): Frame-state equality `Λ_V(ρ) = lam t P` -/

section FrameState

variable {β : Type} [Fintype β] [DecidableEq β]

/-- **Lemma `lem:func`(viii)** (`docs/new-results/bgh-log-general.tex`): on a frame state
`ρ = ∑ s, P s • |ψ_s⟩⟨ψ_s|` over an orthonormal family `{ψ_s}_{s ∈ V}` indexed by a finite
2-torsion group `V` (`s + s = 0`) where `V_op ⊗ 1` maps `ψ_s` to `c s • ψ_{s + t}` (`|c s| = 1`),
`helstrom V_op ρ = DephasingStorageClifford.lam t P`. -/
theorem helstrom_frameState_eq_lam {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h2 : ∀ x : G, x + x = 0) (t : G)
    (V_op : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : G → (Fin 2 × β → ℂ))
    (horth : ∀ s₁ s₂ : G, star (ψ s₁) ⬝ᵥ ψ s₂ = if s₁ = s₂ then 1 else 0)
    (c : G → ℂ) (hc : ∀ s, star (c s) * c s = 1)
    (hact : ∀ s : G, onRef V_op *ᵥ ψ s = c s • ψ (s + t))
    (P : G → ℝ) (hP1 : ∑ s, P s = 1) :
    helstrom V_op (∑ s : G, (P s : ℂ) • vecMulVec (ψ s) (star (ψ s))) =
      DephasingStorageClifford.lam t P := by
  set ρ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
    ∑ s : G, (P s : ℂ) • vecMulVec (ψ s) (star (ψ s))
  set W := onRef (β := β) V_op
  have hW_vec : ∀ s : G,
      W * vecMulVec (ψ s) (star (ψ s)) * Wᴴ = vecMulVec (ψ (s + t)) (star (ψ (s + t))) := by
    intro s
    have h1 : W * vecMulVec (ψ s) (star (ψ s)) * Wᴴ =
        vecMulVec (W *ᵥ ψ s) (star (W *ᵥ ψ s)) := by
      ext i j
      simp only [vecMulVec, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        conjTranspose_apply, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h1, hact s]
    ext i j
    simp only [vecMulVec, Matrix.of_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      Complex.star_def, map_mul]
    have hcs : (starRingEnd ℂ) (c s) * c s = 1 := hc s
    calc (c s * ψ (s + t) i) * ((starRingEnd ℂ) (c s) * (starRingEnd ℂ) (ψ (s + t) j))
        = ((starRingEnd ℂ) (c s) * c s) * (ψ (s + t) i * (starRingEnd ℂ) (ψ (s + t) j)) := by ring
      _ = ψ (s + t) i * (starRingEnd ℂ) (ψ (s + t) j) := by rw [hcs, one_mul]
  have hconj : W * ρ * Wᴴ =
      ∑ s : G, (P (s + t) : ℂ) • vecMulVec (ψ s) (star (ψ s)) := by
    simp only [ρ, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hW_vec]
    rw [← Fintype.sum_equiv (Equiv.addRight t)
      (fun s => (P (s + t) : ℂ) • vecMulVec (ψ s) (star (ψ s)))
      (fun s => (P s : ℂ) • vecMulVec (ψ (s + t)) (star (ψ (s + t))))]
    intro s
    simp [add_assoc, h2 t]
  set D : Matrix (Fin 2 × β) (Fin 2 × β) ℂ := ρ - W * ρ * Wᴴ
  have hD_eq : D = ∑ s : G, ((P s - P (s + t) : ℝ) : ℂ) • vecMulVec (ψ s) (star (ψ s)) := by
    simp only [D, ρ, hconj, ← Finset.sum_sub_distrib, ← sub_smul, Complex.ofReal_sub]
  -- Define the explicit positive matrix `A = ∑ s, |P s - P (s + t)| • |ψ_s⟩⟨ψ_s|`; it is PSD
  -- and satisfies `A * A = Dᴴ * D`, so `CFC.abs D = A`!
  set A : Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
    ∑ s : G, ((|P s - P (s + t)| : ℝ) : ℂ) • vecMulVec (ψ s) (star (ψ s))
  have hA_psd : A.PosSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix (Fin 2 × β) (Fin 2 × β) ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun s _ => ?_
    exact (posSemidef_vecMulVec_self_star (ψ s)).smul
      (Complex.nonneg_iff.mpr ⟨abs_nonneg _, rfl⟩)
  have hproj_mul : ∀ s₁ s₂ : G,
      vecMulVec (ψ s₁) (star (ψ s₁)) * vecMulVec (ψ s₂) (star (ψ s₂)) =
        if s₁ = s₂ then vecMulVec (ψ s₁) (star (ψ s₁)) else 0 := fun s₁ s₂ => by
    ext i j
    rw [Matrix.mul_apply]
    have hdot : ∑ k, vecMulVec (ψ s₁) (star (ψ s₁)) i k * vecMulVec (ψ s₂) (star (ψ s₂)) k j =
        (star (ψ s₁) ⬝ᵥ ψ s₂) * (ψ s₁ i * star (ψ s₂ j)) := by
      simp only [vecMulVec, Matrix.of_apply, dotProduct, Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdot, horth s₁ s₂]
    by_cases h : s₁ = s₂
    · subst h; simp [vecMulVec]
    · simp [h]
  have hD_herm : D.IsHermitian := by
    rw [hD_eq]; unfold Matrix.IsHermitian; rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (posSemidef_vecMulVec_self_star (ψ s)).isHermitian.eq]
  have hAA_eq_DD : A * A = Dᴴ * D := by
    rw [hD_herm.eq, hD_eq]
    have hsq_sum : ∀ (f : G → ℝ),
        (∑ s : G, (f s : ℂ) • vecMulVec (ψ s) (star (ψ s))) *
          (∑ s : G, (f s : ℂ) • vecMulVec (ψ s) (star (ψ s))) =
        ∑ s : G, (((f s) ^ 2 : ℝ) : ℂ) • vecMulVec (ψ s) (star (ψ s)) := fun f => by
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        hproj_mul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [smul_smul, ← Complex.ofReal_mul, ← sq]
    rw [show A = ∑ s : G, ((|P s - P (s + t)| : ℝ) : ℂ) • vecMulVec (ψ s) (star (ψ s)) from rfl,
      hsq_sum (fun s => |P s - P (s + t)|), hsq_sum (fun s => P s - P (s + t))]
    refine Finset.sum_congr rfl fun s _ => by rw [sq_abs]
  have habs_eq : CFC.abs D = A := by
    change CFC.sqrt (Dᴴ * D) = A
    rw [← hAA_eq_DD]
    exact CFC.sqrt_mul_self A hA_psd.nonneg
  have htrA : A.trace.re = ∑ s : G, |P s - P (s + t)| := by
    simp only [A, trace_sum, trace_smul, smul_eq_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have htr1 : (vecMulVec (ψ s) (star (ψ s))).trace = 1 := by
      rw [trace_vecMulVec, dotProduct_comm, horth s s]; simp
    rw [htr1, mul_one, Complex.ofReal_re]
  unfold helstrom traceDistance
  change 1 / 2 - (CFC.abs D).trace.re / 2 / 2 = _
  rw [habs_eq, htrA]
  have htv := DephasingStorageClifford.tv_eq_one_sub_two_lam (t := t) hP1
  unfold DephasingStorageClifford.tv at htv
  linarith

end FrameState

/-! ### Corollary `cor:theta`: Conditional `Θ(n / (p log(n / ε)))` storage bound -/

section ConditionalTheta

/-- **Corollary `cor:theta`** (`docs/new-results/bgh-log-general.tex`): assuming
`WindowedTradeoff n p c C lam0 K`, for EVERY `T : ℕ` (not necessarily divisible by `K`) and
`n, ε` with `n / ε ≥ N₀`, every protocol storing with error `ε` (`0 < 2 ε ≤ lam0`) satisfies
`T ≤ A * n / (p * Real.log (n / ε)) + K`. -/
theorem storage_time_theta_upper {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ (A N₀ : ℝ), 0 < A ∧ 2 ≤ N₀ ∧
      ∀ {n K T : ℕ} {p lam0 ε : ℝ},
        0 < p → p ≤ 1 / 2 → 0 < K → 0 < ε → 2 * ε ≤ lam0 →
        1 ≤ n → N₀ ≤ (n : ℝ) / ε →
        WindowedTradeoff n p c C lam0 K →
        ∀ {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}, (∀ t, (U t)ᴴ * U t = 1) →
        ∀ {ρ₀ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ},
          ρ₀.PosSemidef → ρ₀.trace = 1 →
        ∀ {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ},
          IsKrausCPTP Dec →
        1 - ε ≤ bellFidelity (idTensorMap Dec (storageState (fun _ => 1 - 2 * p) U ρ₀ T)) →
        (T : ℝ) ≤ A * (n : ℝ) / (p * Real.log ((n : ℝ) / ε)) + (K : ℝ) := by
  -- Pick `N₀ ≥ max (exp 2) (8 / c)^4` so that `(c / 2) * (x / log x) ≥ √x` for all `x ≥ N₀`.
  -- Since `log x ≤ 4 x^(1/4)` for all `x > 0` (`log y ≤ y` applied to `y = x^(1/4)`),
  -- `(c / 2) * x / log x ≥ (c / 8) * x^(3/4) ≥ x^(1/2)` whenever `x ≥ (8 / c)^4`.
  let N₀ : ℝ := max (Real.exp 2) ((8 / c) ^ 4)
  let A : ℝ := max 1 (8 * C * Real.log 2)
  refine ⟨A, N₀, by positivity, ?_, ?_⟩
  · have h2 : (2 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ); linarith
    exact h2.trans (le_max_left _ _)
  · intro n K T p lam0 ε hp0 hp1 hK hε hlam hn hN₀ hQC U hU ρ₀ hρ₀ hρ₀1 Dec hDec hF
    set m := T / K
    have hT_le : (T : ℝ) ≤ ((m * K : ℕ) : ℝ) + (K : ℝ) := by
      have : T < K * (m + 1) := Nat.lt_mul_div_succ T hK
      have : T ≤ m * K + K := by nlinarith
      exact_mod_cast this
    have hlog_pos : 0 < Real.log ((n : ℝ) / ε) := by
      have hge : Real.exp 2 ≤ (n : ℝ) / ε := (le_max_left _ _).trans hN₀
      have : 2 ≤ Real.log ((n : ℝ) / ε) := by
        calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log ((n : ℝ) / ε) := Real.log_le_log (Real.exp_pos 2) hge
      linarith
    by_cases hm0 : m = 0
    · have h0 : ((m * K : ℕ) : ℝ) = 0 := by simp [hm0]
      have hpos : 0 ≤ A * (n : ℝ) / (p * Real.log ((n : ℝ) / ε)) := by positivity
      linarith
    · have hm : 0 < m := Nat.pos_of_ne_zero hm0
      -- Absorb the remaining `r = T - m * K` steps into a valid CPTP decoder `Dec'`.
      let rem := T - m * K
      have hT_eq : m * K + rem = T := Nat.add_sub_of_le (Nat.div_mul_le_self T K)
      -- Build the CPTP map `remMap` implementing steps `m * K, ..., T - 1`.
      have hrem_cptp : ∀ r : ℕ,
          ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
            IsKrausCPTP R ∧ storageState (fun _ => 1 - 2 * p) U ρ₀ (m * K + r) =
              idTensorMap R (storageState (fun _ => 1 - 2 * p) U ρ₀ (m * K)) := by
        intro r
        induction r with
        | zero => exact ⟨LinearMap.id, isKrausCPTP_id, by simp [idTensorMap_id]⟩
        | succ r ih =>
          obtain ⟨R, hR, hReq⟩ := ih
          let Sstep : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ]
              Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
            dephN (1 - 2 * p) n ∘ₗ singleKrausMap (U (m * K + r))
          have hSstep : IsKrausCPTP Sstep :=
            isKrausCPTP_comp (singleKrausMap_isKrausCPTP _ (hU _))
              (isKrausCPTP_dephN (by linarith) (by linarith) n)
          refine ⟨Sstep ∘ₗ R, isKrausCPTP_comp hR hSstep, ?_⟩
          rw [show m * K + (r + 1) = (m * K + r) + 1 by omega]
          change idTensorMap (dephN (1 - 2 * p) n)
            (idTensorMap (singleKrausMap (U (m * K + r)))
              (storageState (fun _ => 1 - 2 * p) U ρ₀ (m * K + r))) = _
          rw [hReq, ← idTensorMap_comp, ← idTensorMap_comp]
      obtain ⟨R, hR, hReq⟩ := hrem_cptp rem
      let Dec' := Dec ∘ₗ R
      have hDec' : IsKrausCPTP Dec' := isKrausCPTP_comp hR hDec
      have hF' : 1 - ε ≤
          bellFidelity (idTensorMap Dec' (storageState (fun _ => 1 - 2 * p) U ρ₀ (m * K))) := by
        rw [← hT_eq] at hF
        rw [hReq, ← idTensorMap_comp] at hF
        exact hF
      have hmain := storage_time_of_tradeoff hp0 hp1 hc hC hK hm hQC hU hρ₀ hρ₀1 hDec' hε hlam hF'
      -- Bound `(n + 1) log 2 - S(ρ₀) ≤ 2 n log 2` (since `n ≥ 1` and `S(ρ₀) ≥ 0`).
      have hS0 : 0 ≤ stateEntropy ρ₀ := stateEntropy_nonneg hρ₀ hρ₀1
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hnum : ((n : ℝ) + 1) * Real.log 2 - stateEntropy ρ₀ ≤ 2 * (n : ℝ) * Real.log 2 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hmain' : ((m * K : ℕ) : ℝ) * Real.log (c * p * ((m * K : ℕ) : ℝ) / (2 * ε)) ≤
          2 * C * (n : ℝ) * Real.log 2 / p := by
        have h1 : C * (((n : ℝ) + 1) * Real.log 2 - stateEntropy ρ₀) / p ≤
            C * (2 * (n : ℝ) * Real.log 2) / p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hC) hp0.le
        have h2 : C * (2 * (n : ℝ) * Real.log 2) / p = 2 * C * (n : ℝ) * Real.log 2 / p := by ring
        linarith
      -- Case split on whether `m * K ≤ n / (p * log (n / ε))` or `>`.
      set T' : ℝ := ((m * K : ℕ) : ℝ)
      set x : ℝ := (n : ℝ) / ε
      by_cases hbig : T' ≤ (n : ℝ) / (p * Real.log x)
      · have hA1 : 1 ≤ A := le_max_left _ _
        have hpos : 0 ≤ (n : ℝ) / (p * Real.log x) := by positivity
        have h1 : (n : ℝ) / (p * Real.log x) ≤ A * (n : ℝ) / (p * Real.log x) := by
          rw [mul_div_assoc]; exact le_mul_of_one_le_left hpos hA1
        linarith
      · push Not at hbig
        have hx_pos : 0 < x := by positivity
        have hN₀_le : (8 / c) ^ 4 ≤ x := (le_max_right _ _).trans hN₀
        -- Show `(c / 2) * x / log x ≥ √x`, hence `log (c p T' / (2 ε)) ≥ (1 / 2) log x`.
        have hlogx_le : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
          have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
            le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)) (by linarith)
          rw [Real.log_rpow hx_pos] at h1
          linarith
        have hx14 : 8 / c ≤ x ^ (1 / 4 : ℝ) := by
          have h1 : ((8 / c) ^ 4) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hN₀_le (by norm_num)
          have h2 : ((8 / c) ^ 4) ^ (1 / 4 : ℝ) = 8 / c := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          rwa [h2] at h1
        have hsqrt_le : Real.sqrt x ≤ (c / 2) * x / Real.log x := by
          rw [le_div_iff₀ hlog_pos, Real.sqrt_eq_rpow]
          have hpow : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
            norm_num
          have h1 : x ^ (1 / 2 : ℝ) * Real.log x ≤ x ^ (1 / 2 : ℝ) * (4 * x ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogx_le (Real.rpow_nonneg hx_pos.le _)
          have h2 : x ^ (1 / 2 : ℝ) * (4 * x ^ (1 / 4 : ℝ)) ≤ (c / 2) * x := by
            have h0 : 0 ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by positivity
            have hc8 : 4 ≤ (c / 2) * x ^ (1 / 4 : ℝ) := by
              have := mul_le_mul_of_nonneg_left hx14 (by positivity : (0 : ℝ) ≤ c / 2)
              have hmul : (c / 2) * (8 / c) = 4 := by field_simp [hc.ne']; ring
              linarith
            calc x ^ (1 / 2 : ℝ) * (4 * x ^ (1 / 4 : ℝ))
                = 4 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
              _ ≤ ((c / 2) * x ^ (1 / 4 : ℝ)) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hc8 h0
              _ = (c / 2) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
              _ = (c / 2) * x := by rw [hpow]
          exact h1.trans h2
        have harg : Real.sqrt x ≤ c * p * T' / (2 * ε) := by
          have h1 : (c / 2) * x / Real.log x < c * p * T' / (2 * ε) := by
            have h2 : (n : ℝ) / Real.log x < p * T' := by
              rw [div_lt_iff₀ hlog_pos]
              rw [div_lt_iff₀ (mul_pos hp0 hlog_pos)] at hbig
              linarith
            have h3 : (c / (2 * ε)) * ((n : ℝ) / Real.log x) < (c / (2 * ε)) * (p * T') :=
              mul_lt_mul_of_pos_left h2 (by positivity)
            calc (c / 2) * x / Real.log x
                = (c / (2 * ε)) * ((n : ℝ) / Real.log x) := by simp only [x]; ring
              _ < (c / (2 * ε)) * (p * T') := h3
              _ = c * p * T' / (2 * ε) := by ring
          exact hsqrt_le.trans h1.le
        have hlog_arg : Real.log x / 2 ≤ Real.log (c * p * T' / (2 * ε)) := by
          calc Real.log x / 2 = Real.log (Real.sqrt x) := (Real.log_sqrt hx_pos.le).symm
            _ ≤ Real.log (c * p * T' / (2 * ε)) := Real.log_le_log (Real.sqrt_pos.mpr hx_pos) harg
        have hT'0 : 0 ≤ T' := by positivity
        have hT'log : T' * (Real.log x / 2) ≤ 2 * C * (n : ℝ) * Real.log 2 / p :=
          (mul_le_mul_of_nonneg_left hlog_arg hT'0).trans hmain'
        have hT'_le : T' ≤ (4 * C * Real.log 2) * (n : ℝ) / (p * Real.log x) := by
          rw [le_div_iff₀ (mul_pos hp0 hlog_pos)]
          have hmul := mul_le_mul_of_nonneg_right hT'log hp0.le
          rw [div_mul_cancel₀ _ hp0.ne'] at hmul
          linarith
        have hA_ge : 4 * C * Real.log 2 ≤ A := by
          have : 8 * C * Real.log 2 ≤ A := le_max_right _ _
          have : 0 ≤ C * Real.log 2 := mul_nonneg hC hlog2
          linarith
        have hbound : T' ≤ A * (n : ℝ) / (p * Real.log x) := by
          refine hT'_le.trans (div_le_div_of_nonneg_right ?_ (mul_pos hp0 hlog_pos).le)
          exact mul_le_mul_of_nonneg_right hA_ge (by positivity)
        linarith

end ConditionalTheta

end DephasingStorageGeneral
