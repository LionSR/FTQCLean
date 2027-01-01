/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.GateRobustness.ControlledExact

/-!
# Multi-controlled unitaries, Toffoli / `CCZ`, and unbounded Harrow–Nielsen separation

This file extends `FTQCLean.Quantum.GateRobustness.ControlledExact` from qubit-controlled unitaries
(`ℂ² ⊗ ℂ^B`) to **arbitrary multi-controlled unitaries**
`multiCGate a₀ V = (1 - |a₀⟩⟨a₀|) ⊗ I_B + |a₀⟩⟨a₀| ⊗ V` on `ℂ^A ⊗ ℂ^B` for every finite control
space `A` (`|A| ≥ 2`) and every finite nonempty target space `B`, including the three-qubit
Toffoli (`CCX`) and `CCZ` gates (`ℂ⁴ ⊗ ℂ²`) and the `k`-controlled NOT gate `C^k-X`
(`ℂ^{2^k} ⊗ ℂ²`):

1. **Exact state robustness of general unbalanced two-branch pure bipartite states**
   (`HarrowNielsen.stateRob_pure_two_branch_general`):
   for orthonormal `u₀, u₁ : X → ℂ`, unit `v₀, v₁ : Y → ℂ`, and `c₀, c₁ ≥ 0` with
   `c₀² + c₁² = 1`, `R(|c₀ u₀⊗v₀ + c₁ u₁⊗v₁⟩⟨…|) = 2 c₀ c₁ √(1 - |⟨v₀, v₁⟩|²)`.

2. **Exact Choi-state robustness of every multi-controlled unitary**
   (`HarrowNielsen.stateRob_choiState_multiCGate`):
   `R(ρ(multiCGate a₀ V)) = (2 √(|A| - 1) / |A|) · √(1 - (‖tr V‖ / |B|)²)`.

3. **Exact operational robustness of every multi-controlled unitary**
   (`HarrowNielsen.multiCGate_opRob_eq`):
   `R_g(multiCGate a₀ V) = R_s(multiCGate a₀ V) = √(1 - (numRangeDistZero V)²)`.
   In particular, `R_g = R_s` holds for every multi-controlled unitary in every dimension, and is
   independent of the control dimension `|A| ≥ 2`.

4. **Universal strict separation for `|A| ≥ 3`, Toffoli / `CCZ`, and unbounded exponential ratio**
   (`HarrowNielsen.multiCGate_strict_sep_of_three_le`, `HarrowNielsen.toffoli_strict_sep`,
   `HarrowNielsen.ccz_strict_sep`, `HarrowNielsen.multiCNOT_exponential_sep`,
   `HarrowNielsen.exists_unitary_stateRob_lt_and_opRob_eq_one`):
   * For every `|A| ≥ 3` and every non-scalar `V ∈ U(B)` (even for a qubit target `|B| = 2` and
     even when `tr V = 0`), both Harrow–Nielsen inequalities (73)–(74) are strict:
     `R(ρ(multiCGate a₀ V)) < R_g(multiCGate a₀ V) = R_s(multiCGate a₀ V)`.
   * Already on **three qubits** (`ℂ⁴ ⊗ ℂ²`), both **Toffoli (`CCX`)** and **`CCZ`** satisfy
     `R(ρ(CCX)) = R(ρ(CCZ)) = √3 / 2 < 1 = R_g = R_s`.
   * For the `k`-controlled NOT gate `C^k-X` (`k ≥ 2`, `|A| = 2^k`, `|B| = 2`),
     `R(ρ(C^k-X)) = 2 √(2^k - 1) / 2^k` decays exponentially to `0` while
     `R_g(C^k-X) = R_s(C^k-X) = 1`, proving that for every `ε > 0` there is a unitary gate `U`
     on `ℂ^m ⊗ ℂ²` with `R(ρ(U)) < ε` and `R_g(U) = R_s(U) = 1` (hence the ratio
     `R_g(U) / R(ρ(U))` is unbounded).
-/

open Matrix Finset VidalTarrach
open GateRobustness (IsDensity)
open scoped Kronecker ComplexOrder

namespace HarrowNielsen

/-! ### Exact state robustness of unbalanced two-branch pure bipartite states -/

section UnbalancedTwoBranch

/-- Exact state robustness given unnormalized orthogonal two-branch Schmidt vectors `g, h`
with `⟨h_j, h_k⟩ = δ_{jk} ev_j`, `ev 0 + ev 1 = 1`, `ev 0 ≥ 0`, `ev 1 ≥ 0`. -/
private theorem stateRob_of_two_branch_unnorm {X Y : Type*} [Fintype X] [Fintype Y]
    {g : Fin 2 → X → ℂ} {h : Fin 2 → Y → ℂ} {ev : Fin 2 → ℝ}
    (hev0_nn : 0 ≤ ev 0) (hev1_nn : 0 ≤ ev 1) (hev_sum : ev 0 + ev 1 = 1)
    (hg_orth : ∀ j k : Fin 2, star (g j) ⬝ᵥ g k = if j = k then 1 else 0)
    (hh_gram : ∀ j k : Fin 2, star (h j) ⬝ᵥ h k = if j = k then (ev j : ℂ) else 0) :
    stateRob (pureProj (kronVec (g 0) (h 0) + kronVec (g 1) (h 1))) =
      (Real.sqrt (ev 0) + Real.sqrt (ev 1)) ^ 2 - 1 := by
  let ψ : X × Y → ℂ := kronVec (g 0) (h 0) + kronVec (g 1) (h 1)
  have hzero_of_ev0 : ∀ k : Fin 2, ev k = 0 → h k = 0 := by
    intro k hk0
    ext p
    have hre := congrArg Complex.re (hh_gram k k)
    rw [Matrix.dotProduct_star_self_re] at hre
    simp only [↓reduceIte, hk0, Complex.ofReal_zero, Complex.zero_re] at hre
    have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1
      hre p (Finset.mem_univ p)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hp)
  rcases eq_or_lt_of_le hev0_nn with hev0_zero | hev0_pos
  · have hh0 : h 0 = 0 := hzero_of_ev0 0 hev0_zero.symm
    have hev1_1 : ev 1 = 1 := by linarith
    have hψ1 : ψ = ∑ _k : Fin 1, ((1 : ℝ) : ℂ) • kronVec (g 1) (h 1) := by
      rw [Fin.sum_univ_one]; ext p; simp [ψ, hh0, kronVec]
    change stateRob (pureProj ψ) = _
    rw [hψ1, stateRob_pure_eq (s := fun _ : Fin 1 => (1 : ℝ)) (fun _ => by norm_num) (by simp)
      (e := fun _ => g 1) (fun j k => by fin_cases j; fin_cases k; simpa using hg_orth 1 1)
      (f := fun _ => h 1)
      (fun j k => by fin_cases j; fin_cases k; simpa [hev1_1] using hh_gram 1 1),
      ← hev0_zero, hev1_1]
    norm_num
  · rcases eq_or_lt_of_le hev1_nn with hev1_zero | hev1_pos
    · have hh1 : h 1 = 0 := hzero_of_ev0 1 hev1_zero.symm
      have hev0_1 : ev 0 = 1 := by linarith
      have hψ1 : ψ = ∑ _k : Fin 1, ((1 : ℝ) : ℂ) • kronVec (g 0) (h 0) := by
        rw [Fin.sum_univ_one]; ext p; simp [ψ, hh1, kronVec]
      change stateRob (pureProj ψ) = _
      rw [hψ1, stateRob_pure_eq (s := fun _ : Fin 1 => (1 : ℝ)) (fun _ => by norm_num) (by simp)
        (e := fun _ => g 0) (fun j k => by fin_cases j; fin_cases k; simpa using hg_orth 0 0)
        (f := fun _ => h 0)
        (fun j k => by fin_cases j; fin_cases k; simpa [hev0_1] using hh_gram 0 0),
        ← hev1_zero, hev0_1]
      norm_num
    · let s : Fin 2 → ℝ := fun k => Real.sqrt (ev k)
      let f : Fin 2 → Y → ℂ := fun k => ((Real.sqrt (ev k) : ℝ) : ℂ)⁻¹ • h k
      have hs_nn : ∀ k, 0 ≤ s k := fun k => Real.sqrt_nonneg _
      have hs_sq : ∑ k : Fin 2, s k ^ 2 = 1 := by
        rw [Fin.sum_univ_two]; simp only [s, Real.sq_sqrt hev0_nn, Real.sq_sqrt hev1_nn, hev_sum]
      have hf_orth : ∀ j k : Fin 2, star (f j) ⬝ᵥ f k = if j = k then 1 else 0 := by
        intro j k
        have hst : star (f j) = ((Real.sqrt (ev j) : ℝ) : ℂ)⁻¹ • star (h j) := by ext p; simp [f]
        rw [hst, smul_dotProduct, dotProduct_smul, hh_gram j k]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, smul_eq_mul]
          have hj_pos : 0 < ev j := by fin_cases j <;> assumption
          have hsq : ((Real.sqrt (ev j) : ℝ) : ℂ) * ((Real.sqrt (ev j) : ℝ) : ℂ) = (ev j : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hj_pos.le]
          have hne : ((Real.sqrt (ev j) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hj_pos).ne'
          rw [← hsq]; field_simp
        · simp [hjk]
      have hψ2 : ψ = ∑ k : Fin 2, (s k : ℂ) • kronVec (g k) (f k) := by
        rw [Fin.sum_univ_two]
        have hterm : ∀ k : Fin 2, (s k : ℂ) • kronVec (g k) (f k) = kronVec (g k) (h k) := by
          intro k
          have hk_pos : 0 < ev k := by fin_cases k <;> assumption
          have hne : ((Real.sqrt (ev k) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hk_pos).ne'
          ext ⟨x, y⟩
          simp only [s, f, kronVec, Pi.smul_apply, smul_eq_mul]
          field_simp
        rw [hterm 0, hterm 1]
      change stateRob (pureProj ψ) = _
      rw [hψ2, stateRob_pure_eq hs_nn hs_sq hg_orth hf_orth, Fin.sum_univ_two]

/-- Exact state robustness of a general (possibly unbalanced) two-branch pure bipartite state
`ψ = c₀ (u₀ ⊗ v₀) + c₁ (u₁ ⊗ v₁)` with `u₀, u₁` orthonormal, `v₀, v₁` unit, `c₀, c₁ ≥ 0`, and
`c₀² + c₁² = 1`: `R(|ψ⟩⟨ψ|) = 2 c₀ c₁ √(1 - |⟨v₀, v₁⟩|²)`. -/
theorem stateRob_pure_two_branch_general {X Y : Type*} [Fintype X] [Fintype Y]
    {u₀ u₁ : X → ℂ} {v₀ v₁ : Y → ℂ} {c₀ c₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc_sq : c₀ ^ 2 + c₁ ^ 2 = 1)
    (hu00 : star u₀ ⬝ᵥ u₀ = 1) (hu11 : star u₁ ⬝ᵥ u₁ = 1)
    (hu01 : star u₀ ⬝ᵥ u₁ = 0) (hu10 : star u₁ ⬝ᵥ u₀ = 0)
    (hv00 : star v₀ ⬝ᵥ v₀ = 1) (hv11 : star v₁ ⬝ᵥ v₁ = 1) :
    stateRob (pureProj ((c₀ : ℂ) • kronVec u₀ v₀ + (c₁ : ℂ) • kronVec u₁ v₁)) =
      2 * c₀ * c₁ * Real.sqrt (1 - ‖star v₀ ⬝ᵥ v₁‖ ^ 2) := by
  set z : ℂ := star v₀ ⬝ᵥ v₁
  set r : ℝ := ‖z‖
  have hr_nn : 0 ≤ r := norm_nonneg z
  have hω_ex : ∃ ω : ℂ, ‖ω‖ = 1 ∧ star ω * z = (r : ℂ) := by
    by_cases hz : z = 0
    · exact ⟨1, by simp, by simp [r, hz]⟩
    · refine ⟨z / (r : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_nn,
          div_self (norm_ne_zero_iff.2 hz)]
      · rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
          Complex.conj_mul', sq]
        have hr_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
        simp only [r]; field_simp
  obtain ⟨ω, hω_norm, hωz⟩ := hω_ex
  have hω_u : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω_norm, Complex.ofReal_one, one_pow]
  have hω_u' : ω * star ω = 1 := by rw [mul_comm, hω_u]
  let u₁' : X → ℂ := ω • u₁
  let v₁' : Y → ℂ := star ω • v₁
  have hu1'1' : star u₁' ⬝ᵥ u₁' = 1 := by
    have hst : star u₁' = star ω • star u₁ := by ext p; simp [u₁']
    rw [hst, smul_dotProduct, dotProduct_smul, hu11, smul_eq_mul, smul_eq_mul, mul_one, hω_u]
  have hu01' : star u₀ ⬝ᵥ u₁' = 0 := by
    rw [show u₁' = ω • u₁ from rfl, dotProduct_smul, hu01, smul_zero]
  have hu1'0 : star u₁' ⬝ᵥ u₀ = 0 := by
    have hst : star u₁' = star ω • star u₁ := by ext p; simp [u₁']
    rw [hst, smul_dotProduct, hu10, smul_zero]
  have hv1'1' : star v₁' ⬝ᵥ v₁' = 1 := by
    have hst : star v₁' = ω • star v₁ := by ext p; simp [v₁']
    rw [hst, smul_dotProduct, dotProduct_smul, hv11, smul_eq_mul, smul_eq_mul, mul_one, hω_u']
  have hv01' : star v₀ ⬝ᵥ v₁' = (r : ℂ) := by
    rw [show v₁' = star ω • v₁ from rfl, dotProduct_smul, smul_eq_mul]
    exact hωz
  have hv1'0 : star v₁' ⬝ᵥ v₀ = (r : ℂ) := by
    have h := congrArg star hv01'
    have hcomm : star (star v₀ ⬝ᵥ v₁') = star v₁' ⬝ᵥ v₀ := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simpa [hcomm] using h
  have hr_le : r ≤ 1 := by
    have hdiff : star (v₀ - v₁') ⬝ᵥ (v₀ - v₁') = ((2 * (1 - r) : ℝ) : ℂ) := by
      have hst : star (v₀ - v₁') = star v₀ - star v₁' := by ext p; simp
      rw [hst, sub_dotProduct, dotProduct_sub, dotProduct_sub, hv00, hv1'1', hv01', hv1'0]
      push_cast; ring
    have hre := congrArg Complex.re hdiff
    rw [Matrix.dotProduct_star_self_re, Complex.ofReal_re] at hre
    have hnn : 0 ≤ ∑ p : Y, ‖(v₀ - v₁') p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![c₀ ^ 2, c₀ * c₁ * r; c₀ * c₁ * r, c₁ ^ 2]
  have hM_herm : M.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := hM_herm.eigenvectorUnitary
  let ev : Fin 2 → ℝ := hM_herm.eigenvalues
  have hQ_orth : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary)
  have hQ_right : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary)
  have hQ_diag : Qᵀ * M * Q = Matrix.diagonal ev := by
    have hdiag := hM_herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hdiag
    simpa [Q, ev, Matrix.star_eq_conjTranspose] using hdiag
  have hev_sum : ev 0 + ev 1 = 1 := by
    have htr : (Matrix.diagonal ev).trace = M.trace := by
      rw [← hQ_diag, Matrix.trace_mul_cycle, hQ_right, Matrix.one_mul]
    simpa [Matrix.trace_diagonal, Matrix.trace, Matrix.diag, Fin.sum_univ_two, M, hc_sq] using htr
  have hev_prod : ev 0 * ev 1 = c₀ ^ 2 * c₁ ^ 2 * (1 - r ^ 2) := by
    have hdet : (Matrix.diagonal ev).det = M.det := by
      calc (Matrix.diagonal ev).det = (Qᵀ * M * Q).det := by rw [hQ_diag]
        _ = Qᵀ.det * M.det * Q.det := by rw [Matrix.det_mul, Matrix.det_mul]
        _ = (Qᵀ * Q).det * M.det := by rw [Matrix.det_mul]; ring
        _ = M.det := by rw [hQ_orth, Matrix.det_one, one_mul]
    rw [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.det_fin_two] at hdet
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hdet
    linarith
  have hev_prod_nn : 0 ≤ ev 0 * ev 1 := by
    rw [hev_prod]
    have h1mr : 0 ≤ 1 - r ^ 2 := by nlinarith
    positivity
  have hev0_nn : 0 ≤ ev 0 := by nlinarith
  have hev1_nn : 0 ≤ ev 1 := by nlinarith
  let g : Fin 2 → X → ℂ := fun k => (Q 0 k : ℂ) • u₀ + (Q 1 k : ℂ) • u₁'
  let h : Fin 2 → Y → ℂ := fun k => ((Q 0 k * c₀ : ℝ) : ℂ) • v₀ + ((Q 1 k * c₁ : ℝ) : ℂ) • v₁'
  have hg_orth : ∀ j k : Fin 2, star (g j) ⬝ᵥ g k = if j = k then 1 else 0 := by
    intro j k
    have hst : star (g j) = (Q 0 j : ℂ) • star u₀ + (Q 1 j : ℂ) • (star ω • star u₁) := by
      ext p; simp [g, u₁']
    have hgk : g k = (Q 0 k : ℂ) • u₀ + (Q 1 k : ℂ) • (ω • u₁) := rfl
    rw [hst, hgk, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [smul_dotProduct, dotProduct_smul, hu00, hu01, hu10, hu11, smul_eq_mul, mul_zero,
      add_zero, zero_add, mul_one]
    have hjk := congrFun (congrFun hQ_orth j) k
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, Fin.sum_univ_two] at hjk
    have hc : (Q 0 j : ℂ) * (Q 0 k : ℂ) + (Q 1 j : ℂ) * (Q 1 k : ℂ) =
        if j = k then 1 else 0 := by
      have h' := congrArg Complex.ofReal hjk
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero] using h'
    rw [← hc]
    linear_combination (Q 1 j : ℂ) * (Q 1 k : ℂ) * hω_u'
  have hh_gram : ∀ j k : Fin 2, star (h j) ⬝ᵥ h k = if j = k then (ev j : ℂ) else 0 := by
    intro j k
    have hst : star (h j) =
        ((Q 0 j * c₀ : ℝ) : ℂ) • star v₀ + ((Q 1 j * c₁ : ℝ) : ℂ) • (ω • star v₁) := by
      ext p; simp [h, v₁']
    have hhk : h k =
        ((Q 0 k * c₀ : ℝ) : ℂ) • v₀ + ((Q 1 k * c₁ : ℝ) : ℂ) • (star ω • v₁) := rfl
    have hv01_w : star ω * (star v₀ ⬝ᵥ v₁) = (r : ℂ) := hωz
    have hv10_w : ω * (star v₁ ⬝ᵥ v₀) = (r : ℂ) := by
      have hcomm : star (star v₀ ⬝ᵥ v₁) = star v₁ ⬝ᵥ v₀ := by
        simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hstar := congrArg star hv01_w
      rw [star_mul', star_star, hcomm] at hstar
      simpa [mul_comm] using hstar
    rw [hst, hhk, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [smul_dotProduct, dotProduct_smul, hv00, hv11, smul_eq_mul, mul_one]
    have hjk := congrFun (congrFun hQ_diag j) k
    simp only [Matrix.mul_apply, transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two, M,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hjk
    have hreal :
        Q 0 j * c₀ * (Q 0 k * c₀) + Q 0 j * c₀ * (Q 1 k * c₁) * r +
        (Q 1 j * c₁ * (Q 0 k * c₀) * r + Q 1 j * c₁ * (Q 1 k * c₁)) =
        if j = k then ev j else 0 := by linarith
    have hc :
        ((Q 0 j * c₀ : ℝ) : ℂ) * ((Q 0 k * c₀ : ℝ) : ℂ) +
        ((Q 0 j * c₀ : ℝ) : ℂ) * ((Q 1 k * c₁ : ℝ) : ℂ) * (r : ℂ) +
        (((Q 1 j * c₁ : ℝ) : ℂ) * ((Q 0 k * c₀ : ℝ) : ℂ) * (r : ℂ) +
          ((Q 1 j * c₁ : ℝ) : ℂ) * ((Q 1 k * c₁ : ℝ) : ℂ)) =
        if j = k then (ev j : ℂ) else 0 := by
      have h' := congrArg Complex.ofReal hreal
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, apply_ite Complex.ofReal,
        Complex.ofReal_zero] using h'
    rw [← hc]
    linear_combination
      ((Q 0 j * c₀ : ℝ) : ℂ) * ((Q 1 k * c₁ : ℝ) : ℂ) * hv01_w +
      ((Q 1 j * c₁ : ℝ) : ℂ) * ((Q 0 k * c₀ : ℝ) : ℂ) * hv10_w +
      ((Q 1 j * c₁ : ℝ) : ℂ) * ((Q 1 k * c₁ : ℝ) : ℂ) * hω_u'
  let ψ : X × Y → ℂ := (c₀ : ℂ) • kronVec u₀ v₀ + (c₁ : ℂ) • kronVec u₁ v₁
  have hψ_eq : ψ = kronVec (g 0) (h 0) + kronVec (g 1) (h 1) := by
    have h00 : Q 0 0 * Q 0 0 + Q 0 1 * Q 0 1 = 1 := by
      simpa [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two] using
        congrFun (congrFun hQ_right 0) 0
    have h11 : Q 1 0 * Q 1 0 + Q 1 1 * Q 1 1 = 1 := by
      simpa [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two] using
        congrFun (congrFun hQ_right 1) 1
    have h01 : Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1 = 0 := by
      simpa [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two] using
        congrFun (congrFun hQ_right 0) 1
    have h00c : (Q 0 0 : ℂ) * Q 0 0 + (Q 0 1 : ℂ) * Q 0 1 = 1 := by exact_mod_cast h00
    have h11c : (Q 1 0 : ℂ) * Q 1 0 + (Q 1 1 : ℂ) * Q 1 1 = 1 := by exact_mod_cast h11
    have h01c : (Q 0 0 : ℂ) * Q 1 0 + (Q 0 1 : ℂ) * Q 1 1 = 0 := by exact_mod_cast h01
    ext ⟨x, y⟩
    simp only [ψ, Pi.add_apply, Pi.smul_apply, kronVec, g, h, u₁', v₁', smul_eq_mul,
      Complex.ofReal_mul]
    linear_combination
      -(c₀ : ℂ) * u₀ x * v₀ y * h00c - (c₁ : ℂ) * (ω * u₁ x) * (star ω * v₁ y) * h11c -
      ((c₁ : ℂ) * u₀ x * (star ω * v₁ y) + (c₀ : ℂ) * (ω * u₁ x) * v₀ y) * h01c -
      (c₁ : ℂ) * u₁ x * v₁ y * hω_u'
  have hval : (Real.sqrt (ev 0) + Real.sqrt (ev 1)) ^ 2 - 1 =
      2 * c₀ * c₁ * Real.sqrt (1 - r ^ 2) := by
    have h1 : Real.sqrt (ev 0) ^ 2 = ev 0 := Real.sq_sqrt hev0_nn
    have h2 : Real.sqrt (ev 1) ^ 2 = ev 1 := Real.sq_sqrt hev1_nn
    have hprod_sqrt : Real.sqrt (ev 0) * Real.sqrt (ev 1) = c₀ * c₁ * Real.sqrt (1 - r ^ 2) := by
      rw [← Real.sqrt_mul hev0_nn, hev_prod,
        show c₀ ^ 2 * c₁ ^ 2 * (1 - r ^ 2) = (c₀ * c₁) ^ 2 * (1 - r ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hc₀ hc₁)]
    nlinarith [h1, h2, hprod_sqrt, hev_sum]
  change stateRob (pureProj ψ) = 2 * c₀ * c₁ * Real.sqrt (1 - r ^ 2)
  rw [hψ_eq, ← hval]
  exact stateRob_of_two_branch_unnorm hev0_nn hev1_nn hev_sum hg_orth hh_gram

end UnbalancedTwoBranch

/-! ### Multi-controlled unitaries `multiCGate a₀ V` on `ℂ^A ⊗ ℂ^B` -/

section MultiControlled

/-- Multi-controlled unitary `(1 - |a₀⟩⟨a₀|) ⊗ I_B + |a₀⟩⟨a₀| ⊗ V` on `A × B`: applies `V` on
`B` when the control register `A` is in basis state `a₀`, and acts as the identity otherwise. -/
def multiCGate {A B : Type*} [DecidableEq A] [DecidableEq B]
    (a₀ : A) (V : Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  ((1 : Matrix A A ℂ) - Matrix.single a₀ a₀ 1) ⊗ₖ (1 : Matrix B B ℂ) +
    Matrix.single a₀ a₀ 1 ⊗ₖ V

theorem multiCGate_mem_unitary {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (a₀ : A) {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    multiCGate a₀ V ∈ Matrix.unitaryGroup (A × B) ℂ := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  let E : Matrix A A ℂ := Matrix.single a₀ a₀ 1
  have hEh : Eᴴ = E := by
    ext i j
    simp only [E, conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : a₀ = j <;> by_cases h2 : a₀ = i <;> simp [h1, h2]
  have hEE : E * E = E := by
    ext i j
    simp only [E, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a₀]
    · by_cases hi : a₀ = i <;> by_cases hj : a₀ = j <;> simp [hi, hj]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change ((1 - E) ⊗ₖ (1 : Matrix B B ℂ) + E ⊗ₖ V)ᴴ *
      ((1 - E) ⊗ₖ (1 : Matrix B B ℂ) + E ⊗ₖ V) = 1
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hEh, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hVV]
  have h1 : (1 - E) * (1 - E) = 1 - E := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hEE]; abel
  have h2 : (1 - E) * E = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hEE, sub_self]
  have h3 : E * (1 - E) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hEE, sub_self]
  rw [h1, h2, h3, hEE]
  simp only [Matrix.zero_kronecker, add_zero, zero_add, ← Matrix.add_kronecker, sub_add_cancel,
    Matrix.one_kronecker_one]

/-- **Exact Choi-state robustness of every multi-controlled unitary `multiCGate a₀ V`**:
`R(ρ(multiCGate a₀ V)) = (2 √(|A| - 1) / |A|) · √(1 - (‖tr V‖ / |B|)²)`. -/
theorem stateRob_choiState_multiCGate {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty B]
    (hA : 2 ≤ Fintype.card A) (a₀ : A) {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    stateRob (choiState (krausOp (multiCGate a₀ V))) =
      (2 * Real.sqrt ((Fintype.card A : ℝ) - 1) / (Fintype.card A : ℝ)) *
        Real.sqrt (1 - (‖V.trace‖ / (Fintype.card B : ℝ)) ^ 2) := by
  set m : ℝ := (Fintype.card A : ℝ)
  set d : ℝ := (Fintype.card B : ℝ)
  have hm_ge : (2 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hA
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := by linarith
  have hd_pos : 0 < d := Nat.cast_pos.2 Fintype.card_pos
  let u₀ : A × A → ℂ := fun p =>
    if p.1 = p.2 ∧ p.1 ≠ a₀ then ((Real.sqrt (m - 1) : ℝ) : ℂ)⁻¹ else 0
  let u₁ : A × A → ℂ := fun p => if p = (a₀, a₀) then 1 else 0
  let v₀ : B × B → ℂ := ((Real.sqrt d : ℝ) : ℂ)⁻¹ • opVec1 (1 : Matrix B B ℂ)
  let v₁ : B × B → ℂ := ((Real.sqrt d : ℝ) : ℂ)⁻¹ • opVec1 V
  have hsq_m1 : ((Real.sqrt (m - 1) : ℝ) : ℂ) * ((Real.sqrt (m - 1) : ℝ) : ℂ) =
      ((m - 1 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm1_pos.le]
  have hsq_d : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]
  have hu00 : star u₀ ⬝ᵥ u₀ = 1 := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, u₀]
    have hrow : ∀ a : A, ∑ a' : A,
        star (if a = a' ∧ a ≠ a₀ then ((Real.sqrt (m - 1) : ℝ) : ℂ)⁻¹ else 0) *
          (if a = a' ∧ a ≠ a₀ then ((Real.sqrt (m - 1) : ℝ) : ℂ)⁻¹ else 0) =
        if a ≠ a₀ then (((m - 1 : ℝ) : ℂ)⁻¹) else 0 := by
      intro a
      rw [Finset.sum_eq_single a]
      · by_cases ha : a = a₀
        · simp [ha]
        · simp only [ha, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Complex.star_def,
            map_inv₀, Complex.conj_ofReal, ← mul_inv, hsq_m1]
      · intro a' _ ha'; simp [Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hrow]
    have hcnt : ∑ a : A, (if a ≠ a₀ then (((m - 1 : ℝ) : ℂ)⁻¹) else 0) =
        ((Fintype.card A - 1 : ℕ) : ℂ) * (((m - 1 : ℝ) : ℂ)⁻¹) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      congr 1
      have hfilt : (Finset.univ.filter (fun a : A => a ≠ a₀)) = Finset.univ.erase a₀ := by
        ext a; simp [Finset.mem_erase]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ]
    rw [hcnt]
    have hcast : ((Fintype.card A - 1 : ℕ) : ℂ) = ((m - 1 : ℝ) : ℂ) := by
      have h1 : ((Fintype.card A - 1 : ℕ) : ℝ) = m - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card A)]; simp [m]
      exact_mod_cast h1
    rw [hcast, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hm1_pos.ne')]
  have hu11 : star u₁ ⬝ᵥ u₁ = 1 := by
    simp only [dotProduct, Pi.star_apply, u₁]
    rw [Finset.sum_eq_single (a₀, a₀)]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hu01 : star u₀ ⬝ᵥ u₁ = 0 := by
    simp only [dotProduct, Pi.star_apply, u₀, u₁]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p = (a₀, a₀)
    · subst hp; simp
    · simp [hp]
  have hu10 : star u₁ ⬝ᵥ u₀ = 0 := by
    simp only [dotProduct, Pi.star_apply, u₀, u₁]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p = (a₀, a₀)
    · subst hp; simp
    · simp [hp]
  have hv00 : star v₀ ⬝ᵥ v₀ = 1 := by
    have hst : star v₀ = ((Real.sqrt d : ℝ) : ℂ)⁻¹ • star (opVec1 (1 : Matrix B B ℂ)) := by
      ext p; simp [v₀]
    rw [hst, smul_dotProduct, dotProduct_smul, star_opVec1_dot_opVec1, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.trace_one, smul_eq_mul, smul_eq_mul]
    have hne : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hd_pos).ne'
    have hcard : (Fintype.card B : ℂ) = (d : ℂ) := rfl
    rw [hcard, ← hsq_d]; field_simp
  have hv11 : star v₁ ⬝ᵥ v₁ = 1 := by
    have hst : star v₁ = ((Real.sqrt d : ℝ) : ℂ)⁻¹ • star (opVec1 V) := by ext p; simp [v₁]
    have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    rw [hst, smul_dotProduct, dotProduct_smul, star_opVec1_dot_opVec1, hVV, Matrix.trace_one,
      smul_eq_mul, smul_eq_mul]
    have hne : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hd_pos).ne'
    have hcard : (Fintype.card B : ℂ) = (d : ℂ) := rfl
    rw [hcard, ← hsq_d]; field_simp
  have hv01 : star v₀ ⬝ᵥ v₁ = V.trace / (d : ℂ) := by
    have hst : star v₀ = ((Real.sqrt d : ℝ) : ℂ)⁻¹ • star (opVec1 (1 : Matrix B B ℂ)) := by
      ext p; simp [v₀]
    rw [hst, smul_dotProduct, dotProduct_smul, star_opVec1_dot_opVec1, Matrix.conjTranspose_one,
      Matrix.one_mul, smul_eq_mul, smul_eq_mul]
    have hne : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hd_pos).ne'
    rw [← hsq_d]; field_simp
  set c₀ : ℝ := Real.sqrt ((m - 1) / m)
  set c₁ : ℝ := Real.sqrt (1 / m)
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hc₁ : 0 ≤ c₁ := Real.sqrt_nonneg _
  have hc_sq : c₀ ^ 2 + c₁ ^ 2 = 1 := by
    rw [Real.sq_sqrt (div_nonneg hm1_pos.le hm_pos.le),
      Real.sq_sqrt (div_nonneg zero_le_one hm_pos.le)]
    field_simp; ring
  let ψ : (A × A) × (B × B) → ℂ := (c₀ : ℂ) • kronVec u₀ v₀ + (c₁ : ℂ) • kronVec u₁ v₁
  have hchoi : choiState (krausOp (multiCGate a₀ V)) = pureProj ψ := by
    rw [choiState_krausOp]
    have hop : opVec (multiCGate a₀ V) = ((Real.sqrt (m * d) : ℝ) : ℂ) • ψ := by
      have hsq_md : ((Real.sqrt (m * d) : ℝ) : ℂ) =
          ((Real.sqrt m : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul hm_pos.le]
      have hc0_eq : Real.sqrt m * c₀ * (Real.sqrt (m - 1))⁻¹ = 1 := by
        have h1 : Real.sqrt m * c₀ = Real.sqrt (m - 1) := by
          rw [show c₀ = Real.sqrt ((m - 1) / m) from rfl, ← Real.sqrt_mul hm_pos.le,
            mul_div_cancel₀ _ hm_pos.ne']
        rw [h1, mul_inv_cancel₀ (Real.sqrt_pos.2 hm1_pos).ne']
      have hc1_eq : Real.sqrt m * c₁ = 1 := by
        rw [show c₁ = Real.sqrt (1 / m) from rfl, ← Real.sqrt_mul hm_pos.le,
          mul_one_div_cancel hm_pos.ne', Real.sqrt_one]
      have hc0_c : ((Real.sqrt m : ℝ) : ℂ) * (c₀ : ℂ) * ((Real.sqrt (m - 1) : ℝ) : ℂ)⁻¹ = 1 := by
        exact_mod_cast hc0_eq
      have hc1_c : ((Real.sqrt m : ℝ) : ℂ) * (c₁ : ℂ) = 1 := by exact_mod_cast hc1_eq
      have hsd_ne : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hd_pos).ne'
      ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩
      simp only [opVec, multiCGate, ψ, Pi.smul_apply, Pi.add_apply, kronVec, u₀, u₁, v₀, v₁, opVec1,
        Matrix.add_apply, kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.single_apply, smul_eq_mul, hsq_md]
      by_cases h1 : rA = a
      · subst h1
        by_cases ha : rA = a₀
        · subst ha
          simp only [↓reduceIte, and_self, ne_eq, not_true_eq_false, and_false, sub_self,
            zero_mul, zero_add, one_mul, mul_zero]
          calc V b rB = (((Real.sqrt m : ℝ) : ℂ) * (c₁ : ℂ)) *
                (((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ)⁻¹) * V b rB := by
                rw [hc1_c, mul_inv_cancel₀ hsd_ne, one_mul, one_mul]
            _ = _ := by ring
        · simp only [ha, Ne.symm ha, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Prod.mk.injEq,
            sub_zero, one_mul, zero_mul, add_zero, mul_zero]
          calc (if b = rB then (1 : ℂ) else 0)
              = (((Real.sqrt m : ℝ) : ℂ) * (c₀ : ℂ) * ((Real.sqrt (m - 1) : ℝ) : ℂ)⁻¹) *
                  (((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ)⁻¹) *
                  (if b = rB then (1 : ℂ) else 0) := by
                rw [hc0_c, mul_inv_cancel₀ hsd_ne, one_mul, one_mul]
            _ = _ := by ring
      · have hne_pair : (rA, a) ≠ (a₀, a₀) := fun hp => h1 (by
          have h1' := congrArg Prod.fst hp
          have h2' := congrArg Prod.snd hp
          exact h1'.trans h2'.symm)
        have hnot_eq : ¬ (a₀ = a ∧ a₀ = rA) := fun ⟨ha, hr⟩ => h1 (hr.symm.trans ha)
        simp [h1, Ne.symm h1, hne_pair, hnot_eq]
    rw [hop]
    ext p q
    simp only [Matrix.smul_apply, pureProj, vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, Complex.star_def]
    have hsq_md : ((Real.sqrt (m * d) : ℝ) : ℂ) * ((Real.sqrt (m * d) : ℝ) : ℂ) =
        ((Fintype.card A : ℂ) * (Fintype.card B : ℂ)) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hm_pos.le hd_pos.le)]
      simp [m, d]
    have hmd_ne : (Fintype.card A : ℂ) * (Fintype.card B : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have hconj_s : (starRingEnd ℂ) ((Real.sqrt (m * d) : ℝ) : ℂ) =
        ((Real.sqrt (m * d) : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [map_mul, hconj_s]
    generalize ψ p = zp
    generalize (starRingEnd ℂ) (ψ q) = zq
    calc ((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹ *
          (((Real.sqrt (m * d) : ℝ) : ℂ) * zp * (((Real.sqrt (m * d) : ℝ) : ℂ) * zq))
        = (((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹ *
            (((Real.sqrt (m * d) : ℝ) : ℂ) * ((Real.sqrt (m * d) : ℝ) : ℂ))) * (zp * zq) := by
          ring
      _ = zp * zq := by rw [hsq_md, inv_mul_cancel₀ hmd_ne, one_mul]
  rw [hchoi, stateRob_pure_two_branch_general hc₀ hc₁ hc_sq hu00 hu11 hu01 hu10 hv00 hv11, hv01]
  have hnorm_div : ‖V.trace / (d : ℂ)‖ = ‖V.trace‖ / d := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
  have h2cc : 2 * c₀ * c₁ = 2 * Real.sqrt (m - 1) / m := by
    have hmul : c₀ * c₁ = Real.sqrt (m - 1) / m := by
      rw [show c₀ = Real.sqrt ((m - 1) / m) from rfl, show c₁ = Real.sqrt (1 / m) from rfl,
        ← Real.sqrt_mul (div_nonneg hm1_pos.le hm_pos.le),
        show (m - 1) / m * (1 / m) = (m - 1) / m ^ 2 by ring,
        Real.sqrt_div hm1_pos.le, Real.sqrt_sq hm_pos.le]
    rw [mul_assoc, hmul]; ring
  rw [hnorm_div, h2cc]

/-- Every multi-controlled unitary satisfies `R_s(multiCGate a₀ V) ≤ 1` via four-phase
polarization. -/
theorem exists_sepCPTP_multiCGate_one {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (a₀ : A) {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    ∃ F : OpMap A B, IsSepCPTP F ∧ IsSepCP (krausOp (multiCGate a₀ V) + (1 : ℂ) • F) := by
  let E : Matrix A A ℂ := Matrix.single a₀ a₀ 1
  let P : Matrix A A ℂ := (1 : Matrix A A ℂ) - E
  have hEh : Eᴴ = E := by
    ext i j
    simp only [E, conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : a₀ = j <;> by_cases h2 : a₀ = i <;> simp [h1, h2]
  have hPh : Pᴴ = P := by simp [P, hEh]
  have hEE : E * E = E := by
    ext i j
    simp only [E, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a₀]
    · by_cases hi : a₀ = i <;> by_cases hj : a₀ = j <;> simp [hi, hj]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPP : P * P = P := by
    simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hEE]; abel
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  let KA_F : Fin 2 → Matrix A A ℂ := ![E, P]
  let KB_F : Fin 2 → Matrix B B ℂ := ![1, V]
  let F : OpMap A B :=
    { toFun := fun X => ∑ r : Fin 2, (KA_F r ⊗ₖ KB_F r) * X * (KA_F r ⊗ₖ KB_F r)ᴴ
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun s X => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum] }
  have hF_tp : IsTP F := by
    have hsum1 : ∑ r : Fin 2, (KA_F r ⊗ₖ KB_F r)ᴴ * (KA_F r ⊗ₖ KB_F r) = 1 := by
      rw [Fin.sum_univ_two]
      simp only [KA_F, KB_F, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hEh, hPh, hEE, hPP,
        Matrix.conjTranspose_one, Matrix.one_mul, hVV, ← Matrix.add_kronecker]
      have hEP : E + P = 1 := by simp [P]
      rw [hEP, Matrix.one_kronecker_one]
    intro X
    change (∑ r : Fin 2, (KA_F r ⊗ₖ KB_F r) * X * (KA_F r ⊗ₖ KB_F r)ᴴ).trace = X.trace
    rw [trace_sum]
    have hcyc : ∀ r : Fin 2,
        ((KA_F r ⊗ₖ KB_F r) * X * (KA_F r ⊗ₖ KB_F r)ᴴ).trace =
        (((KA_F r ⊗ₖ KB_F r)ᴴ * (KA_F r ⊗ₖ KB_F r)) * X).trace :=
      fun r => Matrix.trace_mul_cycle _ _ _
    simp_rw [hcyc, ← trace_sum, ← Matrix.sum_mul, hsum1, Matrix.one_mul]
  let ω : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
  let KA4 : Fin 4 → Matrix A A ℂ := fun r => (2 : ℂ)⁻¹ • (P + ω r • E)
  let KB4 : Fin 4 → Matrix B B ℂ := fun r => (1 : Matrix B B ℂ) + star (ω r) • V
  refine ⟨F, ⟨⟨2, KA_F, KB_F, fun _ => rfl⟩, hF_tp⟩, 4, KA4, KB4, fun X => ?_⟩
  have hprod4 : ∀ r : Fin 4,
      KA4 r ⊗ₖ KB4 r =
        (2 : ℂ)⁻¹ • (multiCGate a₀ V + ω r • (E ⊗ₖ (1 : Matrix B B ℂ)) +
          star (ω r) • (P ⊗ₖ V)) := by
    intro r
    have hω1 : ω r * star (ω r) = 1 := by fin_cases r <;> simp [ω]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [KA4, KB4, multiCGate, E, P, kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination
      (Matrix.single a₀ a₀ (1 : ℂ) a₁ a₂ * V b₁ b₂ * (2 : ℂ)⁻¹) * hω1
  simp_rw [hprod4]
  rw [four_phase_polarization (multiCGate a₀ V) (E ⊗ₖ 1) (P ⊗ₖ V) X]
  simp only [LinearMap.add_apply, krausOp_apply, one_smul, F,
    LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, KA_F, KB_F, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_assoc]

theorem opSepRob_multiCGate_le_one {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (a₀ : A) {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    opSepRob (krausOp (multiCGate a₀ V)) ≤ 1 :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨by norm_num, exists_sepCPTP_multiCGate_one a₀ hV⟩

/-- Universal product-input lower bound for `multiCGate a₀ V`: for any `|A| ≥ 2` and any unit
vector `x : B → ℂ`, `√(1 - |⟨x|V|x⟩|²) ≤ R_g(multiCGate a₀ V)`. -/
theorem sqrt_one_sub_sq_norm_expect_le_opGlobalRob_multiCGate {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (hA : 2 ≤ Fintype.card A) (a₀ : A)
    {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ)
    {x : B → ℂ} (hx : star x ⬝ᵥ x = 1) :
    Real.sqrt (1 - ‖star x ⬝ᵥ (V *ᵥ x)‖ ^ 2) ≤ opGlobalRob (krausOp (multiCGate a₀ V)) := by
  have hex : ∃ a₁ : A, a₁ ≠ a₀ := by
    by_contra hall
    push Not at hall
    have hcard : Fintype.card A ≤ 1 := by
      have hsub : (Finset.univ : Finset A) ⊆ {a₀} := fun a _ => Finset.mem_singleton.2 (hall a)
      simpa using Finset.card_le_card hsub
    omega
  obtain ⟨a₁, ha₁⟩ := hex
  let u₀ : A → ℂ := Pi.single a₁ 1
  let u₁ : A → ℂ := Pi.single a₀ 1
  let plusA : A → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (u₀ + u₁)
  have hu00 : star u₀ ⬝ᵥ u₀ = 1 := by simp [u₀, dotProduct, Pi.single_apply]
  have hu11 : star u₁ ⬝ᵥ u₁ = 1 := by simp [u₁, dotProduct, Pi.single_apply]
  have hu01 : star u₀ ⬝ᵥ u₁ = 0 := by simp [u₀, u₁, dotProduct, Pi.single_apply, Ne.symm ha₁]
  have hu10 : star u₁ ⬝ᵥ u₀ = 0 := by simp [u₀, u₁, dotProduct, Pi.single_apply, ha₁]
  have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hplus_u : star plusA ⬝ᵥ plusA = 1 := by
    have hst : star plusA = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (star u₀ + star u₁) := by
      ext a
      simp only [plusA, Pi.star_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.star_def,
        map_mul, map_add, map_inv₀, Complex.conj_ofReal]
    rw [hst, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      hu00, hu01, hu10, hu11]
    simp only [smul_eq_mul, add_zero, zero_add]
    have h11 : (1 : ℂ) + 1 = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [hs2_sq]; norm_num
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
    rw [h11]; field_simp
  have hα : IsDensity (pureProj plusA) :=
    ⟨Matrix.posSemidef_vecMulVec_self_star plusA, by rw [trace_pureProj, hplus_u]⟩
  have hβ : IsDensity (pureProj x) :=
    ⟨Matrix.posSemidef_vecMulVec_self_star x, by rw [trace_pureProj, hx]⟩
  have hne_glob : {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap A B,
      IsCPTP F ∧ IsSepCP (krausOp (multiCGate a₀ V) + (t : ℂ) • F)}.Nonempty := by
    obtain ⟨F, hF, hS⟩ := exists_sepCPTP_multiCGate_one a₀ hV
    exact ⟨1, by norm_num, F, hF.isCPTP, hS⟩
  have hmono := globalStateRob_apply_prod_le_opGlobalRob
    (isCPTP_krausOp_of_unitary (multiCGate_mem_unitary a₀ hV)) hα hβ hne_glob
  let ψ : A × B → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (kronVec u₀ x + kronVec u₁ (V *ᵥ x))
  have hact : krausOp (multiCGate a₀ V) (pureProj plusA ⊗ₖ pureProj x) = pureProj ψ := by
    rw [← pureProj_kronVec]
    have hmv : multiCGate a₀ V *ᵥ kronVec plusA x = ψ := by
      ext ⟨a, b⟩
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, multiCGate, Matrix.add_apply,
        Matrix.sub_apply, kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply, kronVec, plusA,
        u₀, u₁, ψ, Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · by_cases ha : a = a₀
        · subst ha
          simp only [↓reduceIte, and_self, sub_self, zero_mul, zero_add, one_mul, ha₁.symm,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => by ring
        · simp only [ha, Ne.symm ha, ↓reduceIte, and_self, sub_zero, one_mul, zero_mul, add_zero]
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [Ne.symm hb']
          · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => ?_
        have hnot : ¬ (a₀ = a ∧ a₀ = a') := fun ⟨h1, h2⟩ => ha' (h2.symm.trans h1)
        simp [Ne.symm ha', hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext p q
    simp only [krausOp_apply, pureProj, Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply,
      Pi.star_apply]
    have hlhs : ∑ r : A × B,
        (∑ s : A × B, multiCGate a₀ V p s * (kronVec plusA x s * star (kronVec plusA x r))) *
          star (multiCGate a₀ V q r) =
        (∑ s : A × B, multiCGate a₀ V p s * kronVec plusA x s) *
          star (∑ r : A × B, multiCGate a₀ V q r * kronVec plusA x r) := by
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [star_mul', Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hlhs]
    change (multiCGate a₀ V *ᵥ kronVec plusA x) p * star ((multiCGate a₀ V *ᵥ kronVec plusA x) q) =
      ψ p * star (ψ q)
    rw [hmv]
  have hVx_u : star (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = 1 := by
    have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    rw [Matrix.star_mulVec, dotProduct_mulVec, vecMul_vecMul, hVV, Matrix.vecMul_one]
    exact hx
  have hrob : globalStateRob (pureProj ψ) = Real.sqrt (1 - ‖star x ⬝ᵥ (V *ᵥ x)‖ ^ 2) :=
    globalStateRob_pure_two_branch hu00 hu11 hu01 hu10 hx hVx_u
  rwa [hact, hrob] at hmono

/-- Scalar multi-controlled case (`c = 1`): `multiCGate a₀ (μ • 1)` is a product unitary, so
`R_s = 0`. -/
private theorem opSepRob_multiCGate_le_zero_of_scalar {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (a₀ : A)
    {V U : Matrix B B ℂ} {lam : B → ℂ} (hU : U ∈ Matrix.unitaryGroup B ℂ)
    (hlam : ∀ b, ‖lam b‖ = 1) (hV_eq : V = U * Matrix.diagonal lam * Uᴴ)
    {μ : ℂ} (hμ : ‖μ‖ = 1) (harc : ∀ b, 1 ≤ (star μ * lam b).re) :
    opSepRob (krausOp (multiCGate a₀ V)) ≤ 0 := by
  have hμ_u : star μ * μ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hμ, Complex.ofReal_one, one_pow]
  have hμ_u' : μ * star μ = 1 := by rw [mul_comm, hμ_u]
  let Dμ : Matrix A A ℂ := Matrix.diagonal fun a => if a = a₀ then μ else 1
  have hDμ_u : Dμ ∈ Matrix.unitaryGroup A ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext a
    by_cases ha : a = a₀
    · simp only [ha, ↓reduceIte, Pi.star_apply]; exact hμ_u
    · simp [ha]
  have hlam_eq : ∀ b, lam b = μ := by
    intro b
    have h1 : 1 ≤ (star μ * lam b).re := harc b
    have hnorm : ‖star μ * lam b‖ = 1 := by simp [hμ, hlam b]
    have hsq : (star μ * lam b).re ^ 2 + (star μ * lam b).im ^ 2 = 1 := by
      have h := Complex.sq_norm (star μ * lam b)
      rw [hnorm, one_pow, Complex.normSq_apply] at h; linarith
    have hre1 : (star μ * lam b).re = 1 := by nlinarith [sq_nonneg (star μ * lam b).im]
    have him0 : (star μ * lam b).im = 0 := by nlinarith
    have hprod1 : star μ * lam b = 1 := Complex.ext hre1 him0
    calc lam b = μ * (star μ * lam b) := by rw [← mul_assoc, hμ_u', one_mul]
      _ = μ := by rw [hprod1, mul_one]
  have hV_scalar : V = μ • (1 : Matrix B B ℂ) := by
    have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hdiag : Matrix.diagonal lam = μ • (1 : Matrix B B ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, hlam_eq]
    rw [hV_eq, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
  have hprod : multiCGate a₀ V = Dμ ⊗ₖ (1 : Matrix B B ℂ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [multiCGate, Dμ, hV_scalar, Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply,
      Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul]
    by_cases h1 : a₁ = a₂
    · subst h1; by_cases ha : a₁ = a₀ <;> simp [ha, Ne.symm]
    · have hnot : ¬ (a₀ = a₁ ∧ a₀ = a₂) := fun ⟨h2, h3⟩ => h1 (h2.symm.trans h3)
      simp [h1, hnot]
  have hFsep : IsSepCPTP (krausOp (multiCGate a₀ V)) :=
    ⟨⟨1, fun _ => Dμ, fun _ => 1, fun X => by simp [hprod]⟩,
      isTP_krausOp_of_unitary (by rw [hprod]; exact kronecker_mem_unitaryGroup hDμ_u (one_mem _))⟩
  have hsep0 : IsSepCP (krausOp (multiCGate a₀ V) + ((0 : ℝ) : ℂ) • krausOp (multiCGate a₀ V)) :=
    ⟨1, fun _ => Dμ, fun _ => 1, fun X => by simp [hprod]⟩
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_refl 0, krausOp (multiCGate a₀ V), hFsep, hsep0⟩

/-- Arc upper bound for `multiCGate a₀ V`: if `V = U * diagonal lam * Uᴴ` with
`∀ b, c ≤ (star μ * lam b).re` (`0 < c ≤ 1`, `‖μ‖ = 1`), then
`R_s(multiCGate a₀ V) ≤ √(1 - c²)`. -/
private theorem opSepRob_multiCGate_le_of_arc_bound {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (a₀ : A)
    {V U : Matrix B B ℂ} {lam : B → ℂ} (hU : U ∈ Matrix.unitaryGroup B ℂ)
    (hlam : ∀ b, ‖lam b‖ = 1) (hV_eq : V = U * Matrix.diagonal lam * Uᴴ)
    {μ : ℂ} (hμ : ‖μ‖ = 1) {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (harc : ∀ b, c ≤ (star μ * lam b).re) :
    opSepRob (krausOp (multiCGate a₀ V)) ≤ Real.sqrt (1 - c ^ 2) := by
  have hμ_u : star μ * μ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hμ, Complex.ofReal_one, one_pow]
  have hμ_u' : μ * star μ = 1 := by rw [mul_comm, hμ_u]
  let Dμ : Matrix A A ℂ := Matrix.diagonal fun a => if a = a₀ then μ else 1
  have hDμ_u : Dμ ∈ Matrix.unitaryGroup A ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext a
    by_cases ha : a = a₀
    · simp only [ha, ↓reduceIte, Pi.star_apply]; exact hμ_u
    · simp [ha]
  rcases eq_or_lt_of_le hc_le with rfl | hc_lt
  · simpa using opSepRob_multiCGate_le_zero_of_scalar a₀ hU hlam hV_eq hμ harc
  · set t : ℝ := Real.sqrt (1 - c ^ 2)
    have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith
    have ht_pos : 0 < t := Real.sqrt_pos.2 h1mc2
    let p : ℝ := (1 - c) / 2
    let q : ℝ := (1 + c) / 2
    have hp_pos : 0 < p := by dsimp [p]; linarith
    have hq_pos : 0 < q := by dsimp [q]; linarith
    have hp_lt_q : p < q := by dsimp [p, q]; linarith
    set γ : ℝ := Real.sqrt (p / q)
    have hγ_pos : 0 < γ := Real.sqrt_pos.2 (div_pos hp_pos hq_pos)
    have hγ_sq : γ ^ 2 = p / q := Real.sq_sqrt (div_nonneg hp_pos.le hq_pos.le)
    have hγ_lt1 : γ < 1 := by
      have h1 : p / q < 1 := (div_lt_one hq_pos).2 hp_lt_q
      nlinarith [hγ_sq, hγ_pos]
    set α : ℝ := Real.sqrt (Real.sqrt γ)
    have hα_pos : 0 < α := Real.sqrt_pos.2 (Real.sqrt_pos.2 hγ_pos)
    have hα4 : α ^ 4 = γ := by
      calc α ^ 4 = (α ^ 2) ^ 2 := by ring
        _ = (Real.sqrt γ) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg γ)]
        _ = γ := Real.sq_sqrt hγ_pos.le
    let φ : B → ℝ := fun b => (star μ * lam b).arg
    have hexp_φ : ∀ b, Complex.exp ((φ b : ℂ) * Complex.I) = star μ * lam b := by
      intro b
      have h := Complex.norm_mul_exp_arg_mul_I (star μ * lam b)
      have hn : ‖star μ * lam b‖ = 1 := by simp [hμ, hlam b]
      rwa [hn, Complex.ofReal_one, one_mul] at h
    have hcos_φ : ∀ b, Real.cos (φ b) = (star μ * lam b).re := by
      intro b
      have h := congrArg Complex.re (hexp_φ b)
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] at h
      linarith
    have hd_le : ∀ b, α ^ 4 * Real.cos (φ b / 2) ^ 2 + (α ^ 4)⁻¹ * Real.sin (φ b / 2) ^ 2 ≤ t := by
      intro b
      rw [hα4]
      have hsin2 : Real.sin (φ b / 2) ^ 2 ≤ p := by
        have h1 : Real.cos (φ b) = 1 - 2 * Real.sin (φ b / 2) ^ 2 := by
          have h := Real.cos_two_mul (φ b / 2)
          have hsc := Real.sin_sq_add_cos_sq (φ b / 2)
          rw [show 2 * (φ b / 2) = φ b by ring] at h; linarith
        have h2 := harc b
        rw [← hcos_φ b, h1] at h2; dsimp [p]; linarith
      have hsc : Real.cos (φ b / 2) ^ 2 = 1 - Real.sin (φ b / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (φ b / 2)]
      have hγ_le_inv : γ ≤ γ⁻¹ := by
        rw [le_inv_comm₀ hγ_pos hγ_pos]
        have : γ ^ 2 < 1 := by nlinarith
        nlinarith [inv_mul_cancel₀ hγ_pos.ne']
      have h1 : γ * Real.cos (φ b / 2) ^ 2 + γ⁻¹ * Real.sin (φ b / 2) ^ 2 ≤
          γ * (1 - p) + γ⁻¹ * p := by
        have hmul := mul_le_mul_of_nonneg_left hsin2 (sub_nonneg.2 hγ_le_inv)
        rw [hsc]; linarith
      have h2 : γ * (1 - p) + γ⁻¹ * p = t := by
        have h1mp : 1 - p = q := by dsimp [p, q]; ring
        rw [h1mp]
        have hsq_eq : (γ * q + γ⁻¹ * p) ^ 2 = t ^ 2 := by
          have h4pq : 4 * p * q = 1 - c ^ 2 := by dsimp [p, q]; ring
          have ht2 : t ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1mc2.le
          have hinv2 : (γ⁻¹) ^ 2 = q / p := by rw [inv_pow, hγ_sq, inv_div]
          calc (γ * q + γ⁻¹ * p) ^ 2
              = γ ^ 2 * q ^ 2 + 2 * (γ * γ⁻¹) * (p * q) + (γ⁻¹) ^ 2 * p ^ 2 := by ring
            _ = (p / q) * q ^ 2 + 2 * 1 * (p * q) + (q / p) * p ^ 2 := by
                rw [hγ_sq, hinv2, mul_inv_cancel₀ hγ_pos.ne']
            _ = 4 * p * q := by field_simp; ring
            _ = t ^ 2 := by rw [h4pq, ht2]
        have hnn : 0 ≤ γ * q + γ⁻¹ * p := by positivity
        nlinarith [hsq_eq, ht_pos]
      exact h1.trans_eq h2
    let ZA : Matrix A A ℂ := Matrix.diagonal fun a => if a = a₀ then (-1 : ℂ) else 1
    have hZA_u : ZAᴴ * ZA = 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext a; by_cases ha : a = a₀ <;> simp [ha]
    let C : Matrix B B ℂ := Matrix.diagonal fun b => (Real.cos (φ b / 2) : ℂ)
    let S : Matrix B B ℂ := Matrix.diagonal fun b => (Real.sin (φ b / 2) : ℂ)
    let U' : Matrix (A × B) (A × B) ℂ := (1 : Matrix A A ℂ) ⊗ₖ C + (-Complex.I • ZA) ⊗ₖ S
    let Dhalf : Matrix B B ℂ :=
      Matrix.diagonal fun b => Complex.exp (((φ b / 2 : ℝ) : ℂ) * Complex.I)
    have hDhalf_u : Dhalf ∈ Matrix.unitaryGroup B ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext b
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I,
        Complex.ofReal_one, one_pow]
    have hmc_eq : multiCGate a₀ V = (Dμ ⊗ₖ (U * Dhalf)) * U' * ((1 : Matrix A A ℂ) ⊗ₖ Uᴴ) := by
      have h0 : Dhalf * (C - Complex.I • S) = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Dhalf, C, S, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul]
          have hcm : (Real.cos (φ i / 2) : ℂ) - Complex.I * (Real.sin (φ i / 2) : ℂ) =
              Complex.exp (-(((φ i / 2 : ℝ) : ℂ) * Complex.I)) := by
            rw [show -(((φ i / 2 : ℝ) : ℂ) * Complex.I) = ((-(φ i / 2) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              Real.cos_neg, Real.sin_neg]
            push_cast; ring
          rw [hcm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        · simp [Dhalf, C, S, Matrix.diagonal_mul, hij]
      have h1 : μ • (Dhalf * (C + Complex.I • S)) = Matrix.diagonal lam := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Dhalf, C, S, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.add_apply,
            Matrix.diagonal_apply_eq, smul_eq_mul]
          have hcp : (Real.cos (φ i / 2) : ℂ) + Complex.I * (Real.sin (φ i / 2) : ℂ) =
              Complex.exp (((φ i / 2 : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
          rw [hcp, ← Complex.exp_add]
          have harg : (((φ i / 2 : ℝ) : ℂ) * Complex.I + ((φ i / 2 : ℝ) : ℂ) * Complex.I) =
              (φ i : ℂ) * Complex.I := by push_cast; ring
          rw [harg, hexp_φ i, ← mul_assoc, hμ_u', one_mul]
        · simp [Dhalf, C, S, Matrix.diagonal_mul, hij]
      have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
      have hU'_blk : U' = ((1 : Matrix A A ℂ) - Matrix.single a₀ a₀ 1) ⊗ₖ (C - Complex.I • S) +
          Matrix.single a₀ a₀ 1 ⊗ₖ (C + Complex.I • S) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [U', ZA, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.single_apply,
          smul_eq_mul]
        by_cases h1 : a₁ = a₂
        · subst h1
          by_cases ha : a₁ = a₀
          · simp [ha, sub_eq_add_neg]
          · simp [ha, Ne.symm ha, sub_eq_add_neg]
        · have hnot : ¬ (a₀ = a₁ ∧ a₀ = a₂) := fun ⟨h2, h3⟩ => h1 (h2.symm.trans h3)
          simp [h1, hnot]
      rw [hU'_blk, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      have hA0 : Dμ * ((1 : Matrix A A ℂ) - Matrix.single a₀ a₀ 1) * 1 =
          (1 : Matrix A A ℂ) - Matrix.single a₀ a₀ 1 := by
        ext i j
        simp only [Dμ, Matrix.mul_one, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply,
          Matrix.single_apply]
        by_cases hi : i = a₀
        · simp [hi]
        · simp [hi, Ne.symm hi]
      have hA1 : Dμ * Matrix.single a₀ a₀ 1 * 1 = μ • Matrix.single a₀ a₀ 1 := by
        ext i j
        simp only [Dμ, Matrix.mul_one, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.single_apply,
          smul_eq_mul]
        by_cases hi : i = a₀
        · simp [hi]
        · simp [hi, Ne.symm hi]
      have hB0 : U * Dhalf * (C - Complex.I • S) * Uᴴ = 1 := by
        rw [Matrix.mul_assoc U Dhalf, h0, Matrix.mul_one, hUU']
      have hB1 : μ • (U * Dhalf * (C + Complex.I • S) * Uᴴ) = V := by
        rw [Matrix.mul_assoc U Dhalf, ← Matrix.smul_mul, ← Matrix.mul_smul, h1, ← hV_eq]
      rw [hA0, hA1, hB0, Matrix.smul_kronecker, ← Matrix.kronecker_smul, hB1]
      rfl
    have hrob_eq := (localUnitary_equiv_robustness hDμ_u (Submonoid.mul_mem _ hU hDhalf_u)
      (one_mem _) (conjTranspose_mem_unitaryGroup hU) U').2.2
    rw [← hmc_eq] at hrob_eq
    rw [hrob_eq]
    exact opSepRob_arc_core_le hZA_u φ ht_pos hα_pos hd_le

/-- **Exact operational robustness of every multi-controlled unitary `multiCGate a₀ V`**:
for every finite `A` with `2 ≤ |A|`, every finite nonempty `B`, and every unitary `V ∈ U(B)`,
`R_g(multiCGate a₀ V) = R_s(multiCGate a₀ V) = √(1 - (numRangeDistZero V)²)`. -/
theorem multiCGate_opRob_eq {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty B]
    (hA : 2 ≤ Fintype.card A) (a₀ : A) {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    opGlobalRob (krausOp (multiCGate a₀ V)) = Real.sqrt (1 - numRangeDistZero V ^ 2) ∧
      opSepRob (krausOp (multiCGate a₀ V)) = Real.sqrt (1 - numRangeDistZero V ^ 2) := by
  obtain ⟨U, lam, hU, hlam, hV_eq⟩ := exists_unitary_diag_of_unitary hV
  obtain ⟨x₀, hx₀_u, hx₀_dist, hdist_nn, hdist_le1, hsupp⟩ :=
    exists_min_numRange_of_unitary hU hlam hV_eq
  set z₀ : ℂ := star x₀ ⬝ᵥ (V *ᵥ x₀)
  have hne_sep : {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap A B,
      IsSepCPTP F ∧ IsSepCP (krausOp (multiCGate a₀ V) + (t : ℂ) • F)}.Nonempty :=
    ⟨1, by norm_num, exists_sepCPTP_multiCGate_one a₀ hV⟩
  have hgl_le_sep :
      opGlobalRob (krausOp (multiCGate a₀ V)) ≤ opSepRob (krausOp (multiCGate a₀ V)) :=
    opGlobalRob_le_opSepRob hne_sep
  have hlb : Real.sqrt (1 - numRangeDistZero V ^ 2) ≤ opGlobalRob (krausOp (multiCGate a₀ V)) := by
    rw [← hx₀_dist]
    exact sqrt_one_sub_sq_norm_expect_le_opGlobalRob_multiCGate hA a₀ hV hx₀_u
  have hub : opSepRob (krausOp (multiCGate a₀ V)) ≤ Real.sqrt (1 - numRangeDistZero V ^ 2) := by
    rcases eq_or_lt_of_le hdist_nn with h0 | hpos
    · rw [← h0]; simpa using opSepRob_multiCGate_le_one a₀ hV
    · have hz₀_pos : 0 < ‖z₀‖ := by rwa [hx₀_dist]
      set μ : ℂ := z₀ / (‖z₀‖ : ℂ)
      have hμ_norm : ‖μ‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z₀), div_self hz₀_pos.ne']
      have harc : ∀ b : B, numRangeDistZero V ≤ (star μ * lam b).re := by
        intro b
        have h1 : (star μ * lam b).re = (star z₀ * lam b).re / ‖z₀‖ := by
          have : star μ * lam b = (star z₀ * lam b) / (‖z₀‖ : ℂ) := by
            simp only [μ, Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div]
          rw [this, Complex.div_ofReal_re]
        rw [h1, le_div_iff₀ hz₀_pos, ← hx₀_dist, ← sq]
        exact hsupp b
      exact opSepRob_multiCGate_le_of_arc_bound a₀ hU hlam hV_eq hμ_norm hpos hdist_le1 harc
  exact ⟨le_antisymm (hgl_le_sep.trans hub) hlb, le_antisymm hub (hlb.trans hgl_le_sep)⟩

end MultiControlled

/-! ### Universal strict separation for `|A| ≥ 3`, Toffoli / `CCZ`, and unbounded ratio -/

section SeparationCorollaries

/-- **Universal strict separation for every control dimension `|A| ≥ 3`**:
for every finite `A` with `3 ≤ |A|`, every finite nonempty `B`, and **every** non-scalar unitary
`V ∈ U(B)` (even for a qubit target `|B| = 2` and even when `tr V = 0`), both Harrow–Nielsen
inequalities (73)–(74) are strict:
`R(ρ(multiCGate a₀ V)) < R_g(multiCGate a₀ V) = R_s(multiCGate a₀ V)`. -/
theorem multiCGate_strict_sep_of_three_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty B]
    (hA : 3 ≤ Fintype.card A) (a₀ : A) {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ)
    (hnonscalar : ∀ c : ℂ, V ≠ c • (1 : Matrix B B ℂ)) :
    stateRob (choiState (krausOp (multiCGate a₀ V))) <
        opGlobalRob (krausOp (multiCGate a₀ V)) ∧
      opGlobalRob (krausOp (multiCGate a₀ V)) = opSepRob (krausOp (multiCGate a₀ V)) := by
  have hA2 : 2 ≤ Fintype.card A := by omega
  have hst := stateRob_choiState_multiCGate hA2 a₀ hV
  obtain ⟨hgl, hsp⟩ := multiCGate_opRob_eq hA2 a₀ hV
  refine ⟨?_, hgl.trans hsp.symm⟩
  rw [hst, hgl]
  set m : ℝ := (Fintype.card A : ℝ)
  have hm3 : (3 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hA
  have hfac_lt : 2 * Real.sqrt (m - 1) / m < 1 := by
    rw [div_lt_one (by linarith)]
    have hsq : (2 * Real.sqrt (m - 1)) ^ 2 < m ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (m - 1)]
  obtain ⟨U, lam, hU, hlam, hV_eq⟩ := exists_unitary_diag_of_unitary hV
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have htr_lam : V.trace = ∑ b : B, lam b := by
    rw [hV_eq, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  -- numRangeDistZero V ≤ ‖tr V‖ / |B|
  have hdist_le_tr : numRangeDistZero V ≤ ‖V.trace‖ / (Fintype.card B : ℝ) := by
    have hd_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hd_ne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    let y : B → ℂ := fun _ => ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹
    let x : B → ℂ := U *ᵥ y
    have hx_u : star x ⬝ᵥ x = 1 := by
      have hy_u : star y ⬝ᵥ y = 1 := by
        simp only [y, dotProduct, Pi.star_apply, Complex.star_def, map_inv₀, Complex.conj_ofReal,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hsq : ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) = (Fintype.card B : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]; simp
        rw [← mul_inv, hsq, mul_inv_cancel₀ hd_ne]
      simp only [x, Matrix.star_mulVec, dotProduct_mulVec, vecMul_vecMul, hUU, Matrix.vecMul_one]
      exact hy_u
    have hexp : star x ⬝ᵥ (V *ᵥ x) = V.trace / (Fintype.card B : ℂ) := by
      have hVx : V *ᵥ x = U *ᵥ (Matrix.diagonal lam *ᵥ y) := by
        calc V *ᵥ x = (U * Matrix.diagonal lam * Uᴴ * U) *ᵥ y := by
              simp only [hV_eq, x, Matrix.mulVec_mulVec]
          _ = U *ᵥ (Matrix.diagonal lam *ᵥ y) := by
              rw [Matrix.mul_assoc, hUU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      have hdot_y : star x ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ y)) =
          star y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by
        calc star x ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ y))
            = (star y ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ y)) := by
                simp only [x, Matrix.star_mulVec]
          _ = (star y ᵥ* (Uᴴ * U)) ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by
                rw [dotProduct_mulVec, vecMul_vecMul]
          _ = star y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by rw [hUU, Matrix.vecMul_one]
      rw [hVx, hdot_y]
      simp only [dotProduct, Matrix.mulVec_diagonal, y, Pi.star_apply, Complex.star_def, map_inv₀,
        Complex.conj_ofReal]
      have hsq : ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) = (Fintype.card B : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]; simp
      calc ∑ b : B, ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹ *
              (lam b * ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹)
          = (∑ b : B, lam b) * (((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) *
              ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ))⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by rw [mul_inv]; ring
        _ = V.trace / (Fintype.card B : ℂ) := by rw [hsq, ← htr_lam, div_eq_mul_inv]
    have hle : numRangeDistZero V ≤ ‖star x ⬝ᵥ (V *ᵥ x)‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx_u, rfl⟩
    simpa [hexp] using hle
  -- Non-scalar V has two distinct eigenvalues, so numRangeDistZero V < 1
  have hdist_lt1 : numRangeDistZero V < 1 := by
    obtain ⟨x₀, hx₀_u, hx₀_dist, _, hdist_le1, _⟩ := exists_min_numRange_of_unitary hU hlam hV_eq
    have hex_pair : ∃ b₁ b₂ : B, lam b₁ ≠ lam b₂ := by
      by_contra hall
      push Not at hall
      let b₀ := Classical.arbitrary B
      have hV_sc : V = lam b₀ • (1 : Matrix B B ℂ) := by
        have hdiag : Matrix.diagonal lam = lam b₀ • (1 : Matrix B B ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij, hall _ b₀]
        rw [hV_eq, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
      exact hnonscalar (lam b₀) hV_sc
    obtain ⟨b₁, b₂, hbne⟩ := hex_pair
    let y : B → ℂ := fun b =>
      if b = b₁ then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else if b = b₂ then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
    let x : B → ℂ := U *ᵥ y
    have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    have hy_u : star y ⬝ᵥ y = 1 := by
      simp only [dotProduct, Pi.star_apply, y]
      have h1 : ∀ b : B,
          star (if b = b₁ then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
            else if b = b₂ then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) *
          (if b = b₁ then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
            else if b = b₂ then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) =
          if b = b₁ then (2 : ℂ)⁻¹ else if b = b₂ then (2 : ℂ)⁻¹ else 0 := by
        intro b
        by_cases h1 : b = b₁
        · subst h1
          simp only [↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, hs2_sq]
        · by_cases h2 : b = b₂
          · subst h2
            simp only [h1, ↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
              hs2_sq]
          · simp [h1, h2]
      simp_rw [h1]
      have hne12 : b₁ ≠ b₂ := fun h => hbne (by rw [h])
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne12.symm, Finset.mem_univ b₂⟩)]
      simp only [↓reduceIte, hne12.symm]
      have hrest : ∑ b ∈ (Finset.univ.erase b₁).erase b₂,
          (if b = b₁ then (2 : ℂ)⁻¹ else if b = b₂ then (2 : ℂ)⁻¹ else 0) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hnb2 : b ≠ b₂ := (Finset.mem_erase.1 hb).1
        have hnb1 : b ≠ b₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hb).2).1
        simp [hnb1, hnb2]
      rw [hrest, add_zero]; norm_num
    have hx_u : star x ⬝ᵥ x = 1 := by
      simp only [x, Matrix.star_mulVec, dotProduct_mulVec, vecMul_vecMul, hUU, Matrix.vecMul_one]
      exact hy_u
    have hexp : star x ⬝ᵥ (V *ᵥ x) = (lam b₁ + lam b₂) / 2 := by
      have hVx : V *ᵥ x = U *ᵥ (Matrix.diagonal lam *ᵥ y) := by
        calc V *ᵥ x = (U * Matrix.diagonal lam * Uᴴ * U) *ᵥ y := by
              simp only [hV_eq, x, Matrix.mulVec_mulVec]
          _ = U *ᵥ (Matrix.diagonal lam *ᵥ y) := by
              rw [Matrix.mul_assoc, hUU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      have hdot_y : star x ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ y)) =
          star y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by
        calc star x ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ y))
            = (star y ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ y)) := by
                simp only [x, Matrix.star_mulVec]
          _ = (star y ᵥ* (Uᴴ * U)) ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by
                rw [dotProduct_mulVec, vecMul_vecMul]
          _ = star y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by rw [hUU, Matrix.vecMul_one]
      rw [hVx, hdot_y]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, y]
      have hne12 : b₁ ≠ b₂ := fun h => hbne (by rw [h])
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne12.symm, Finset.mem_univ b₂⟩)]
      simp only [↓reduceIte, hne12.symm, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hrest : ∑ b ∈ (Finset.univ.erase b₁).erase b₂,
          (starRingEnd ℂ) (if b = b₁ then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
            else if b = b₂ then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) *
          (lam b * (if b = b₁ then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
            else if b = b₂ then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hnb2 : b ≠ b₂ := (Finset.mem_erase.1 hb).1
        have hnb1 : b ≠ b₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hb).2).1
        simp [hnb1, hnb2]
      rw [hrest, add_zero]
      have hmul2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, hs2_sq]
      calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (lam b₁ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (lam b₂ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
          = (lam b₁ + lam b₂) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by ring
        _ = (lam b₁ + lam b₂) / 2 := by rw [hmul2, div_eq_mul_inv]
    have hmid_lt : ‖(lam b₁ + lam b₂) / 2‖ < 1 := by
      have hpar : ‖lam b₁ + lam b₂‖ ^ 2 + ‖lam b₁ - lam b₂‖ ^ 2 = 4 := by
        have h1 : (lam b₁).re ^ 2 + (lam b₁).im ^ 2 = 1 := by
          have h := Complex.sq_norm (lam b₁)
          rw [hlam b₁, one_pow, Complex.normSq_apply] at h; linarith
        have h2 : (lam b₂).re ^ 2 + (lam b₂).im ^ 2 = 1 := by
          have h := Complex.sq_norm (lam b₂)
          rw [hlam b₂, one_pow, Complex.normSq_apply] at h; linarith
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
        linarith
      have hdiff_pos : 0 < ‖lam b₁ - lam b₂‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hbne))
      have hsum_lt : ‖lam b₁ + lam b₂‖ < 2 := by nlinarith [norm_nonneg (lam b₁ + lam b₂)]
      rw [norm_div, Complex.norm_ofNat]; linarith
    have hle : numRangeDistZero V ≤ ‖star x ⬝ᵥ (V *ᵥ x)‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx_u, rfl⟩
    rw [hexp] at hle
    exact hle.trans_lt hmid_lt
  have hdist_nn : 0 ≤ numRangeDistZero V :=
    Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  have hsqrt_pos : 0 < Real.sqrt (1 - numRangeDistZero V ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith)
  have hsqrt_le : Real.sqrt (1 - (‖V.trace‖ / (Fintype.card B : ℝ)) ^ 2) ≤
      Real.sqrt (1 - numRangeDistZero V ^ 2) := by
    apply Real.sqrt_le_sqrt
    have htr_nn : 0 ≤ ‖V.trace‖ / (Fintype.card B : ℝ) :=
      div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  have hfac_nn : 0 ≤ 2 * Real.sqrt (m - 1) / m := by positivity
  calc 2 * Real.sqrt (m - 1) / m * Real.sqrt (1 - (‖V.trace‖ / (Fintype.card B : ℝ)) ^ 2)
      ≤ 2 * Real.sqrt (m - 1) / m * Real.sqrt (1 - numRangeDistZero V ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt_le hfac_nn
    _ < 1 * Real.sqrt (1 - numRangeDistZero V ^ 2) :=
        mul_lt_mul_of_pos_right hfac_lt hsqrt_pos
    _ = Real.sqrt (1 - numRangeDistZero V ^ 2) := one_mul _

/-- The three-qubit **Toffoli gate (`CCX`)** across the bipartition `(2 controls) : (1 target)`
(`Fin 4 × Fin 2`). -/
def toffoliGate : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
  multiCGate (3 : Fin 4) (pauli2 1)

/-- The three-qubit **`CCZ` gate** across the bipartition `(2 controls) : (1 target)`
(`Fin 4 × Fin 2`). -/
def cczGate : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
  multiCGate (3 : Fin 4) (pauli2 3)

/-- The **`k`-controlled NOT gate `C^k-X`** across the bipartition `(k controls) : (1 target)`
(`Fin (2 ^ k) × Fin 2`). -/
def multiCNOT (k : ℕ) : Matrix (Fin (2 ^ k) × Fin 2) (Fin (2 ^ k) × Fin 2) ℂ :=
  multiCGate ⟨2 ^ k - 1, Nat.sub_lt (by positivity) (by omega)⟩ (pauli2 1)

private theorem numRangeDistZero_pauliX_eq_zero : numRangeDistZero (pauli2 1) = 0 := by
  apply le_antisymm
  · have h0 : star ![1, 0] ⬝ᵥ (![1, 0] : Fin 2 → ℂ) = 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    have hexp : star ![1, 0] ⬝ᵥ (pauli2 1 *ᵥ (![1, 0] : Fin 2 → ℂ)) = 0 := by
      simp [pauli2, dotProduct, mulVec, Fin.sum_univ_two]
    have hle : numRangeDistZero (pauli2 1) ≤
        ‖star ![1, 0] ⬝ᵥ (pauli2 1 *ᵥ (![1, 0] : Fin 2 → ℂ))‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨![1, 0], h0, rfl⟩
    simpa [hexp] using hle
  · exact Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

private theorem numRangeDistZero_pauliZ_eq_zero : numRangeDistZero (pauli2 3) = 0 := by
  apply le_antisymm
  · let p : Fin 2 → ℂ := ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹]
    have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hp : star p ⬝ᵥ p = 1 := by
      simp only [p, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have h11 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
          2 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ := by ring
      rw [h11, hs2_sq]; norm_num
    have hZ : pauli2 3 = !![(1 : ℂ), 0; 0, -1] := rfl
    have hexp : star p ⬝ᵥ (pauli2 3 *ᵥ p) = 0 := by
      rw [hZ]
      simp [p, dotProduct, mulVec, Fin.sum_univ_two]
    have hle : numRangeDistZero (pauli2 3) ≤ ‖star p ⬝ᵥ (pauli2 3 *ᵥ p)‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨p, hp, rfl⟩
    simpa [hexp] using hle
  · exact Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

/-- **Exact strict separation for the three-qubit Toffoli gate (`CCX`)**:
`R(ρ(CCX)) = √3 / 2 < 1 = R_g(CCX) = R_s(CCX)`. -/
theorem toffoli_strict_sep :
    stateRob (choiState (krausOp toffoliGate)) = Real.sqrt 3 / 2 ∧
      stateRob (choiState (krausOp toffoliGate)) < opGlobalRob (krausOp toffoliGate) ∧
      opGlobalRob (krausOp toffoliGate) = 1 ∧
      opSepRob (krausOp toffoliGate) = 1 := by
  have hX : pauli2 1 ∈ Matrix.unitaryGroup (Fin 2) ℂ := pauli2_mem_unitary 1
  have htr : (pauli2 1).trace = 0 := by simp [pauli2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hst := stateRob_choiState_multiCGate (A := Fin 4) (by simp) (3 : Fin 4) hX
  have hop := multiCGate_opRob_eq (A := Fin 4) (by simp) (3 : Fin 4) hX
  have hst_val : stateRob (choiState (krausOp toffoliGate)) = Real.sqrt 3 / 2 := by
    change stateRob (choiState (krausOp (multiCGate (3 : Fin 4) (pauli2 1)))) = _
    rw [hst, htr]; norm_num; ring
  have hgl_val : opGlobalRob (krausOp toffoliGate) = 1 := by
    change opGlobalRob (krausOp (multiCGate (3 : Fin 4) (pauli2 1))) = 1
    rw [hop.1, numRangeDistZero_pauliX_eq_zero]; norm_num
  have hsp_val : opSepRob (krausOp toffoliGate) = 1 := by
    change opSepRob (krausOp (multiCGate (3 : Fin 4) (pauli2 1))) = 1
    rw [hop.2, numRangeDistZero_pauliX_eq_zero]; norm_num
  refine ⟨hst_val, ?_, hgl_val, hsp_val⟩
  rw [hst_val, hgl_val]
  have h3lt4 : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  linarith

/-- **Exact strict separation for the three-qubit `CCZ` gate**:
`R(ρ(CCZ)) = √3 / 2 < 1 = R_g(CCZ) = R_s(CCZ)`. -/
theorem ccz_strict_sep :
    stateRob (choiState (krausOp cczGate)) = Real.sqrt 3 / 2 ∧
      stateRob (choiState (krausOp cczGate)) < opGlobalRob (krausOp cczGate) ∧
      opGlobalRob (krausOp cczGate) = 1 ∧
      opSepRob (krausOp cczGate) = 1 := by
  have hZ : pauli2 3 ∈ Matrix.unitaryGroup (Fin 2) ℂ := pauli2_mem_unitary 3
  have htr : (pauli2 3).trace = 0 := by simp [pauli2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hst := stateRob_choiState_multiCGate (A := Fin 4) (by simp) (3 : Fin 4) hZ
  have hop := multiCGate_opRob_eq (A := Fin 4) (by simp) (3 : Fin 4) hZ
  have hst_val : stateRob (choiState (krausOp cczGate)) = Real.sqrt 3 / 2 := by
    change stateRob (choiState (krausOp (multiCGate (3 : Fin 4) (pauli2 3)))) = _
    rw [hst, htr]; norm_num; ring
  have hgl_val : opGlobalRob (krausOp cczGate) = 1 := by
    change opGlobalRob (krausOp (multiCGate (3 : Fin 4) (pauli2 3))) = 1
    rw [hop.1, numRangeDistZero_pauliZ_eq_zero]; norm_num
  have hsp_val : opSepRob (krausOp cczGate) = 1 := by
    change opSepRob (krausOp (multiCGate (3 : Fin 4) (pauli2 3))) = 1
    rw [hop.2, numRangeDistZero_pauliZ_eq_zero]; norm_num
  refine ⟨hst_val, ?_, hgl_val, hsp_val⟩
  rw [hst_val, hgl_val]
  have h3lt4 : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  linarith

/-- **Exponential separation for the `k`-controlled NOT gate `C^k-X`** (`k ≥ 2`):
`R(ρ(C^k-X)) = 2 √(2^k - 1) / 2^k` while `R_g(C^k-X) = R_s(C^k-X) = 1`. -/
theorem multiCNOT_exponential_sep {k : ℕ} (hk : 2 ≤ k) :
    stateRob (choiState (krausOp (multiCNOT k))) =
        2 * Real.sqrt ((2 ^ k : ℝ) - 1) / (2 ^ k : ℝ) ∧
      stateRob (choiState (krausOp (multiCNOT k))) < opGlobalRob (krausOp (multiCNOT k)) ∧
      opGlobalRob (krausOp (multiCNOT k)) = 1 ∧
      opSepRob (krausOp (multiCNOT k)) = 1 := by
  have hX : pauli2 1 ∈ Matrix.unitaryGroup (Fin 2) ℂ := pauli2_mem_unitary 1
  have htr : (pauli2 1).trace = 0 := by simp [pauli2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have h2k_ge4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hcard : 2 ≤ Fintype.card (Fin (2 ^ k)) := by simp; omega
  have hst := stateRob_choiState_multiCGate (A := Fin (2 ^ k)) hcard
    ⟨2 ^ k - 1, Nat.sub_lt (by positivity) (by omega)⟩ hX
  have hop := multiCGate_opRob_eq (A := Fin (2 ^ k)) hcard
    ⟨2 ^ k - 1, Nat.sub_lt (by positivity) (by omega)⟩ hX
  have hst_val : stateRob (choiState (krausOp (multiCNOT k))) =
      2 * Real.sqrt ((2 ^ k : ℝ) - 1) / (2 ^ k : ℝ) := by
    change stateRob (choiState (krausOp (multiCGate _ (pauli2 1)))) = _
    rw [hst, htr]; simp
  have hgl_val : opGlobalRob (krausOp (multiCNOT k)) = 1 := by
    change opGlobalRob (krausOp (multiCGate _ (pauli2 1))) = 1
    rw [hop.1, numRangeDistZero_pauliX_eq_zero]; norm_num
  have hsp_val : opSepRob (krausOp (multiCNOT k)) = 1 := by
    change opSepRob (krausOp (multiCGate _ (pauli2 1))) = 1
    rw [hop.2, numRangeDistZero_pauliX_eq_zero]; norm_num
  refine ⟨hst_val, ?_, hgl_val, hsp_val⟩
  rw [hst_val, hgl_val]
  have hm4 : (4 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast h2k_ge4
  rw [div_lt_one (by linarith)]
  have hsq : (2 * Real.sqrt ((2 ^ k : ℝ) - 1)) ^ 2 < ((2 ^ k : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
  nlinarith [Real.sqrt_nonneg ((2 ^ k : ℝ) - 1)]

/-- **Unbounded separation ratio between gate robustness and Choi-state robustness**:
for every `ε > 0`, there exist `m ≥ 2` and a bipartite unitary `U ∈ U(ℂ^m ⊗ ℂ²)` with
`R(ρ(U)) < ε` while `R_g(U) = R_s(U) = 1`. Consequently, no constant factor bounds
`R_g(U) / R(ρ(U))` or `R_s(U) / R(ρ(U))`. -/
theorem exists_unitary_stateRob_lt_and_opRob_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (U : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ),
      2 ≤ m ∧ U ∈ Matrix.unitaryGroup (Fin m × Fin 2) ℂ ∧
      stateRob (choiState (krausOp U)) < ε ∧
      opGlobalRob (krausOp U) = 1 ∧
      opSepRob (krausOp U) = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
  let m : ℕ := max 2 N
  have hm2 : 2 ≤ m := le_max_left 2 N
  have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 2 N
  have hm_gt : 4 / ε ^ 2 < (m : ℝ) := hN.trans_le hmN
  have hX : pauli2 1 ∈ Matrix.unitaryGroup (Fin 2) ℂ := pauli2_mem_unitary 1
  have htr : (pauli2 1).trace = 0 := by simp [pauli2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  let a₀ : Fin m := ⟨0, by omega⟩
  let U : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ := multiCGate a₀ (pauli2 1)
  have hU : U ∈ Matrix.unitaryGroup (Fin m × Fin 2) ℂ := multiCGate_mem_unitary a₀ hX
  have hst := stateRob_choiState_multiCGate (A := Fin m) (by simpa using hm2) a₀ hX
  have hop := multiCGate_opRob_eq (A := Fin m) (by simpa using hm2) a₀ hX
  have hst_val : stateRob (choiState (krausOp U)) =
      2 * Real.sqrt ((m : ℝ) - 1) / (m : ℝ) := by
    change stateRob (choiState (krausOp (multiCGate a₀ (pauli2 1)))) = _
    rw [hst, htr]; simp
  have hgl_val : opGlobalRob (krausOp U) = 1 := by
    change opGlobalRob (krausOp (multiCGate a₀ (pauli2 1))) = 1
    rw [hop.1, numRangeDistZero_pauliX_eq_zero]; norm_num
  have hsp_val : opSepRob (krausOp U) = 1 := by
    change opSepRob (krausOp (multiCGate a₀ (pauli2 1))) = 1
    rw [hop.2, numRangeDistZero_pauliX_eq_zero]; norm_num
  refine ⟨m, U, hm2, hU, ?_, hgl_val, hsp_val⟩
  rw [hst_val]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [div_lt_iff₀ hm_pos]
  have h4 : 4 < (m : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).1 hm_gt
  have hsq : (2 * Real.sqrt ((m : ℝ) - 1)) ^ 2 < (ε * (m : ℝ)) ^ 2 := by
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    rw [mul_pow, Real.sq_sqrt hm1]
    have h4m : 4 * ((m : ℝ) - 1) < 4 * (m : ℝ) := by linarith
    have h4m2 : 4 * (m : ℝ) < (m : ℝ) * ((m : ℝ) * ε ^ 2) := by
      nlinarith
    nlinarith
  nlinarith [Real.sqrt_nonneg ((m : ℝ) - 1), mul_pos hε hm_pos]

end SeparationCorollaries

end HarrowNielsen
