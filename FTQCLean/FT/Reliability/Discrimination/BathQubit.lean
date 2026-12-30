/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.BathMemory
import QICLean.Channel.Entanglement.MaxEntangledOverlap
import QICLean.Channel.KrausMap.LocalizedKrausCPTP

/-!
# An exponential limit for retention of an unknown qubit

Sending one half of a Bell pair through the entire encoding, noisy
evolution and decoding gives a joint output. The probability of equal
outcomes in the computational basis bounds the Bell overlap from above.
-/

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Reliability.Bath

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The basis state with specified computational outcome. -/
def basisState (i : Q) : Matrix Q Q ℂ := single i i 1

private theorem basis_pos (i : Q) : (basisState i).PosSemidef := by
  have h : basisState i = diagonal (fun j ↦ if i = j then 1 else 0) := by
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [basisState]
  rw [h, posSemidef_diagonal_iff]
  intro j
  split <;> simp

private theorem basis_le : basisState 0 ≤ 1 := by
  apply Matrix.le_iff.mpr
  have h : 1 - basisState 0 = basisState 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [basisState]
  rw [h]
  exact basis_pos _

private theorem omega_entry (i j k l : Q) :
    omegaProj 2 (i, j) (k, l) = if i = j ∧ k = l then (2 : ℂ)⁻¹ else 0 := by
  rw [omegaProj_apply, omegaVec_apply, omegaVec_apply]
  by_cases hi : i = j <;> by_cases hk : k = l
  · have hs : ((√(2 : ℝ) : ℝ) : ℂ) * (√(2 : ℝ) : ℝ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      norm_num
    simp [hi, hk, ← mul_inv, hs]
  all_goals simp [hi, hk]

private theorem omega_block (i : Q) : bipartiteBlock (omegaProj 2) i i =
    (2 : ℂ)⁻¹ • basisState i := by
  ext j k
  rw [bipartiteBlock_apply, omega_entry]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [basisState]

private theorem bell_diagonal {X : Matrix (Q × Q) (Q × Q) ℂ} (hx : X.PosSemidef) :
    maxEntangledOverlap 2 X ≤ (X (0, 0) (0, 0)).re + (X (1, 1) (1, 1)).re := by
  let v : Q × Q → ℂ := fun z ↦ if z = (0, 0) then 1 else if z = (1, 1) then -1 else 0
  let H : Matrix (Q × Q) (Q × Q) ℂ := single (0, 0) (0, 0) 1 + single (1, 1) (1, 1) 1
  have h : H - omegaProj 2 = (2 : ℂ)⁻¹ • dyad v v := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.sub_apply, omega_entry]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [H, dyad, v, vecMulVec_apply]
  have hm : (H - omegaProj 2).PosSemidef := by
    rw [h]
    exact (posSemidef_vecMulVec_self_star v).smul (by positivity : 0 ≤ (2 : ℂ)⁻¹)
  have he := hm.re_trace_mul_nonneg hx
  rw [maxEntangledOverlap_def]
  rw [sub_mul, trace_sub, Complex.sub_re] at he
  unfold H at he
  rw [add_mul, trace_add, trace_single_mul, trace_single_mul, one_smul, one_smul,
    Complex.add_re] at he
  linarith

/-- Bell fidelity for a channel on one qubit. -/
def fidelity (F : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ) : ℝ :=
  maxEntangledOverlap 2 (idTensorMap F (omegaProj 2))

/-- The advantage for the basis inputs bounds twice the excess of the
Bell fidelity over one half. -/
theorem bell_advantage {F : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ} (hf : IsKrausCPTP F) :
    2 * fidelity F - 1 ≤ advantage (F (basisState 0) - F (basisState 1)) := by
  have hb := bell_diagonal ((idTensorMapLM_isKrausCPTP hf).map_posSemidef (omegaProj_posSemidef 2))
  rw [idTensorMapLM_apply, idTensorMap_apply, idTensorMap_apply, omega_block, omega_block,
    map_smul, map_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at hb
  have hm := (hf.map_posSemidef (basis_pos 0)).isHermitian.sub
    (hf.map_posSemidef (basis_pos 1)).isHermitian
  have he := hm.re_trace_effect_le_posPart (nonneg_iff_posSemidef.mpr (basis_pos 0)) basis_le
  rw [mul_sub, basisState, trace_sub, trace_single_mul, trace_single_mul, one_smul, one_smul,
    Complex.sub_re] at he
  have ht := congrArg Complex.re (hf.trace_map (basisState 1))
  rw [show (basisState 1).trace = 1 from trace_single_eq_same _ _, Complex.one_re,
    Matrix.trace, Fin.sum_univ_two, Complex.add_re, diag_apply, diag_apply] at ht
  change (F (basisState 0) 0 0).re - (F (basisState 1) 0 0).re ≤
    (F (basisState 0) - F (basisState 1))⁺.trace.re at he
  have hi : (2 : ℂ)⁻¹ = ((2 : ℝ)⁻¹ : ℝ) := by norm_num
  rw [hi] at hb
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hb
  unfold fidelity advantage
  norm_num at hb
  linarith

/-- The noisy memory as a linear map on the register. -/
def runMap (C N : ℕ → KrausFamily A A) : ℕ → Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ
  | 0 => LinearMap.id
  | t + 1 => (N t).map.comp ((C t).map.comp (runMap C N t))

omit [DecidableEq A] in
theorem runMap_apply (C N : ℕ → KrausFamily A A) (T : ℕ) (X : Matrix A A ℂ) :
    runMap C N T X = run C N X T := by
  induction T with
  | zero => rfl
  | succ t ih => rw [runMap, LinearMap.comp_apply, LinearMap.comp_apply, ih, run]

theorem runMap_cptp {C N : ℕ → KrausFamily A A}
    (hc : ∀ t, (C t).IsTP) (hn : ∀ t, (N t).IsTP) (T : ℕ) :
    IsKrausCPTP (runMap C N T) := by
  induction T with
  | zero => exact isKrausCPTP_id
  | succ t ih =>
    exact isKrausCPTP_comp (isKrausCPTP_comp ih (KrausFamily.isKrausCPTP_map (hc t)))
      (KrausFamily.isKrausCPTP_map (hn t))

/-- The product of one-step contraction bounds also controls the Bell
test after arbitrary encoding and recovery. -/
theorem qubit_test [Nonempty A] {C N : ℕ → KrausFamily A A}
    (hc : ∀ t, (C t).IsTP) (hn : ∀ t, (N t).IsTP)
    {a : ℕ → ℝ} (ha : ∀ t, Contracts (N t) (a t))
    {E : KrausFamily Q A} {D : KrausFamily A Q} (he : E.IsTP) (hd : D.IsTP)
    (T : ℕ) {ε : ℝ} (hf : 1 - ε ≤ fidelity (D.map.comp ((runMap C N T).comp E.map))) :
    1 - 2 * ε ≤ ∏ t ∈ Finset.range T, √(1 - a t) := by
  have hb := bell_advantage (isKrausCPTP_comp
    (isKrausCPTP_comp (KrausFamily.isKrausCPTP_map he)
      (runMap_cptp hc hn T)) (KrausFamily.isKrausCPTP_map hd))
  have hp := (KrausFamily.isKrausCPTP_map he).map_posSemidef (basis_pos 0)
  have hr := (KrausFamily.isKrausCPTP_map he).map_posSemidef (basis_pos 1)
  have ht (i : Q) : (E.map (basisState i)).trace = 1 :=
    (KrausFamily.trace_map he _).trans (trace_single_eq_same _ _)
  obtain ⟨hh, ht', h⟩ := run_bound hc hn
    ha (hp.isHermitian.sub hr.isHermitian)
    (by rw [trace_sub, ht, ht, sub_self]) T
  have h₁ := advantage_le hp hr
  rw [ht, Complex.one_re] at h₁
  have h₂ := (control_contracts hd hh ht').trans (h.trans
    (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _) h₁))
  rw [run_sub, map_sub, ← runMap_apply, ← runMap_apply] at h₂
  exact le_trans (by linarith only [hf] : 1 - 2 * ε ≤ 2 * fidelity
    (D.map.comp ((runMap C N T).comp E.map)) - 1) (hb.trans h₂)

/-- The memory bound for one logical qubit, with a noisy channel on each
physical qubit, an arbitrary encoder and decoder, and unrestricted control
channels on the entire register at each time. -/
theorem qubit_memory {n : ℕ} {K : KrausFamily Q Q} (hk : K.IsTP)
    {C : ℕ → KrausFamily (Wires n) (Wires n)} (hc : ∀ t, (C t).IsTP)
    {E : KrausFamily Q (Wires n)} {D : KrausFamily (Wires n) Q} (he : E.IsTP) (hd : D.IsTP)
    (T : ℕ) {ε : ℝ} (hf : 1 - ε ≤ fidelity
      (D.map.comp ((runMap C (fun _ ↦ noise K n) T).comp E.map))) :
    1 - 2 * ε ≤ √(1 - loss (K.map 1) ^ n) ^ T := by
  simpa only [Finset.prod_const, Finset.card_range] using
    qubit_test hc (fun _ ↦ noise_tp hk n)
      (fun _ ↦ (noise_separates hk n).contracts (noise_tp hk n)) he hd T hf

end

end Reliability.Bath
