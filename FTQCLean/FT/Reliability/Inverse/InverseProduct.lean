/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Inverse.InverseChannel
import QICLean.Channel.KrausMap.SupportCompletion

/-!
# Multiplicativity at inverse order one

We express multiplicativity of the maximum trace of the inverse by an
equivalence of bounds for every real threshold h. This convention covers
channels with singular outputs without assigning an inverse trace to them.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace Reliability.Inverse

noncomputable section

/-- The actual trace-and-replace channel on one qubit. -/
def site (r : ℝ) : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ :=
  (r : ℂ) • LinearMap.id + (((1 - r) / 2 : ℝ) : ℂ) • tracePrepareMap 1

theorem site_tp {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : IsKrausCPTP (site r) := by
  apply isKrausCPTP_of_isKrausCP_trace_preserving
    ((isKrausCPTP_id.isKrausCP.nonneg_smul hr).add
      ((tracePrepareMap_isKrausCP _ PosSemidef.one).nonneg_smul
        (by linarith : 0 ≤ (1 - r) / 2)))
  intro X
  simp [tracePrepareMap_apply, Q]
  ring

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype B] [DecidableEq B] in
theorem site_apply (r : ℝ) (M : Joint B) :
    tensorMapId (site r) M = depol r M := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [tensorMapId_apply, site, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, tracePrepareMap_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, bipartiteSlice_apply, depol, firstId, kroneckerMap_apply,
    Complex.real_smul, partialTraceLeft_apply, Matrix.trace, Matrix.diag]
  ring

/-- Tensor the given channel with depolarization on a qubit. -/
def extend (r : ℝ) (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    Joint A →ₗ[ℂ] Joint B :=
  tensorMapIdLM (site r) ∘ₗ idTensorMapLM T

theorem extend_tp {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (ht : IsKrausCPTP T) :
    IsKrausCPTP (extend r T) :=
  isKrausCPTP_comp (idTensorMapLM_isKrausCPTP ht) (tensorMapIdLM_isKrausCPTP (site_tp hr hr'))

theorem Moment.extend {r h : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (ht : IsKrausCPTP T) (hm : Moment T h) :
    Moment (extend r T) (4 * h / (1 - r ^ 2)) := by
  intro ρ hp he
  rw [Reliability.Inverse.extend, LinearMap.comp_apply, tensorMapIdLM_apply,
    idTensorMapLM_apply, site_apply]
  obtain ⟨ha, hb⟩ := hm.depolarizing ht hp he hr hr'
  exact ⟨ha, (le_div_iff₀ (by nlinarith : 0 < 1 - r ^ 2)).mpr (by rwa [mul_comm])⟩

def pure : Matrix Q Q ℂ := diagonal ![1, 0]

theorem pure_state : pure.PosSemidef ∧ pure.trace = 1 := by
  refine ⟨PosSemidef.diagonal (by intro i; fin_cases i <;> simp), ?_⟩
  simp [pure, Q, Fin.sum_univ_two]

theorem site_pure (r : ℝ) :
    site r pure = diagonal ![(((1 + r) / 2 : ℝ) : ℂ), (((1 - r) / 2 : ℝ) : ℂ)] := by
  ext i j
  simp only [site, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    tracePrepareMap_apply, pure_state.2, one_smul]
  fin_cases i <;> fin_cases j <;> simp [pure]
  ring

theorem pure_inv {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (site r pure)⁻¹.trace = ((4 / (1 - r ^ 2) : ℝ) : ℂ) := by
  rw [site_pure]
  let V : Matrix Q Q ℂ := diagonal ![((2 / (1 + r) : ℝ) : ℂ), ((2 / (1 - r) : ℝ) : ℂ)]
  have hp : (1 : ℂ) + r ≠ 0 := by exact_mod_cast (by linarith : 1 + r ≠ 0)
  have hn : (1 : ℂ) - r ≠ 0 := by exact_mod_cast (by linarith : 1 - r ≠ 0)
  have he : diagonal ![(((1 + r) / 2 : ℝ) : ℂ), (((1 - r) / 2 : ℝ) : ℂ)] * V = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
  rw [inv_eq_right_inv he]
  have hw : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by nlinarith : 1 - r ^ 2 ≠ 0)
  simp [V, Q, Fin.sum_univ_two]
  field_simp
  ring

omit [Fintype B] [DecidableEq B] in
private theorem extract {D : Matrix B B ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ((site r pure) ⊗ₖ D).PosDef) : D.PosDef := by
  have hp := h.submatrix (e := fun i ↦ (0, i)) (by
    intro i j he
    exact congrArg Prod.snd he)
  have he : (((site r pure) ⊗ₖ D).submatrix (fun i ↦ (0, i)) (fun i ↦ (0, i))) =
      ((1 + r) / 2) • D := by
    ext i j
    simp [site_pure, Complex.real_smul]
  rw [he] at hp
  have hc : 0 < (1 + r) / 2 := by linarith
  have hu := hp.smul (inv_pos.mpr hc)
  rwa [inv_smul_smul₀ hc.ne'] at hu

/-- Equality in the order-one optimization problem with a depolarizing factor.
No compactness or choice of an optimizing input is needed. -/
theorem multiplicative {r h : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (ht : IsKrausCPTP T) :
    Moment (extend r T) (4 * h / (1 - r ^ 2)) ↔ Moment T h := by
  refine ⟨?_, fun hm ↦ hm.extend hr hr' ht⟩
  intro hm ρ hp he
  have h₁ := hm (pure ⊗ₖ ρ) (pure_state.1.kronecker hp)
    (by rw [trace_kronecker, pure_state.2, he, mul_one])
  rw [extend, LinearMap.comp_apply, idTensorMapLM_apply, tensorMapIdLM_apply,
    idTensorMap_kronecker, tensorMapId_kronecker] at h₁
  refine ⟨extract hr h₁.1, ?_⟩
  have hh := h₁.2
  rw [inv_kronecker, trace_kronecker, pure_inv hr hr', Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, div_mul_eq_mul_div] at hh
  have h₂ : 0 < 1 - r ^ 2 := by nlinarith
  exact le_of_mul_le_mul_left ((div_le_div_iff_of_pos_right h₂).mp hh) (by norm_num)


end

end Reliability.Inverse
