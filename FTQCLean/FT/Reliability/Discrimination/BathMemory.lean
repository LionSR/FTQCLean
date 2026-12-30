/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.EnvironmentTest

/-!
# An exponential limit for every nonunital qubit channel

Ben-Or, Gottesman and Hassidim ask how long a computer subject to
nonunital noise can run (*Quantum Refrigerator*, arXiv:1301.1995,
pp. 10–11). We consider the task of retaining one uniform bit. All
controls are arbitrary channels on the entire register. Both encodings
and the final binary measurement are unrestricted. No other system
carries information between steps.
-/

open Matrix
open scoped MatrixOrder ComplexOrder BigOperators

namespace Reliability.Bath

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- On traceless differences this is half the trace norm. -/
def advantage (X : Matrix A A ℂ) : ℝ := X⁺.trace.re

theorem advantage_nonneg (X : Matrix A A ℂ) : 0 ≤ advantage X :=
  (Complex.nonneg_iff.mp
    (nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)).trace_nonneg).1

omit [DecidableEq B] in
theorem hermitian_image {K : KrausFamily A B} (hk : K.IsTP)
    {X : Matrix A A ℂ} (hx : X.IsHermitian) : (K.map X).IsHermitian := by
  classical
  have hp := (KrausFamily.isKrausCPTP_map hk).map_posSemidef
    (nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X))
  have hn := (KrausFamily.isKrausCPTP_map hk).map_posSemidef
    (nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X))
  have h := hp.isHermitian.sub hn.isHermitian
  rwa [← map_sub, CFC.posPart_sub_negPart X hx] at h

theorem advantage_le {P R : Matrix A A ℂ} (hp : P.PosSemidef) (hr : R.PosSemidef) :
    advantage (P - R) ≤ P.trace.re := by
  have hh := hp.isHermitian.sub hr.isHermitian
  have h₀ := hh.posPartSupportProj_posSemidef.re_trace_mul_nonneg hr
  have h₁ := (Matrix.le_iff.mp hh.posPartSupportProj_le_one).re_trace_mul_nonneg hp
  rw [sub_mul, one_mul, trace_sub, Complex.sub_re] at h₁
  rw [advantage, ← hh.re_trace_posPartSupportProj_eq_posPart, mul_sub, trace_sub, Complex.sub_re]
  linarith

/-- A contraction estimate for one channel from a bound on its environment.
Both input and output types can be arbitrary finite indices. -/
theorem contracts [Nonempty B] {K : KrausFamily A B} (hk : K.IsTP)
    {a : ℝ} (ha : Separates K a) {X : Matrix A A ℂ} (hx : X.IsHermitian)
    (ht : X.trace = 0) : advantage (K.map X) ≤ √(1 - a) * advantage X := by
  have hp := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)
  have hn := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)
  have hh := hermitian_image hk hx
  have he : X⁺.trace = X⁻.trace := by
    rw [← sub_eq_zero, ← trace_sub, CFC.posPart_sub_negPart X hx, ht]
  have h₁ := ha.overlap hp hn
  have h₂ := test_overlap (nonneg_iff_posSemidef.mpr hh.posPartSupportProj_posSemidef)
    hh.posPartSupportProj_le_one ((KrausFamily.isKrausCPTP_map hk).map_posSemidef hp)
    ((KrausFamily.isKrausCPTP_map hk).map_posSemidef hn)
    (by rw [KrausFamily.trace_map hk, KrausFamily.trace_map hk, he])
  rw [← he, Complex.mul_re, ← (Complex.nonneg_iff.mp hp.trace_nonneg).2, zero_mul,
    sub_zero] at h₁
  rw [← map_sub, CFC.posPart_sub_negPart X hx, hh.posPartSupportProj_mul_self,
    KrausFamily.trace_map hk] at h₂
  apply (sq_le_sq₀ (advantage_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (advantage_nonneg _))).mp
  rw [mul_pow]
  refine le_trans (b := (1 - a) * advantage X ^ 2) ?_
    (mul_le_mul_of_nonneg_right (by rw [Real.sq_sqrt']; exact le_max_left _ _) (sq_nonneg _))
  unfold advantage
  linarith only [h₁, h₂]

theorem control_contracts [Nonempty B] {K : KrausFamily A B} (hk : K.IsTP)
    {X : Matrix A A ℂ} (hx : X.IsHermitian) (ht : X.trace = 0) :
    advantage (K.map X) ≤ advantage X := by
  have hs : Separates K 0 := ⟨le_rfl, fun Y ↦ by simpa using hs_nonneg (env K Y)⟩
  simpa using contracts hk hs hx ht

/-- Each layer acts by a control followed by a noise channel. -/
def run (C N : ℕ → KrausFamily A A) (X : Matrix A A ℂ) : ℕ → Matrix A A ℂ
  | 0 => X
  | t + 1 => (N t).map ((C t).map (run C N X t))

omit [DecidableEq A] in
theorem run_sub (C N : ℕ → KrausFamily A A) (P R : Matrix A A ℂ) (t : ℕ) :
    run C N (P - R) t = run C N P t - run C N R t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, map_sub, map_sub, run, run]

/-- A one-step estimate on the contraction of the testing advantage. -/
def Contracts (K : KrausFamily A B) (a : ℝ) : Prop :=
  ∀ ⦃X : Matrix A A ℂ⦄, X.IsHermitian → X.trace = 0 →
    advantage (K.map X) ≤ √(1 - a) * advantage X

theorem Separates.contracts [Nonempty B] {K : KrausFamily A B} (hk : K.IsTP)
    {a : ℝ} (ha : Separates K a) : Contracts K a := fun _ ↦ Bath.contracts hk ha

theorem run_bound [Nonempty A] {C N : ℕ → KrausFamily A A}
    (hc : ∀ t, (C t).IsTP) (hn : ∀ t, (N t).IsTP)
    {a : ℕ → ℝ} (ha : ∀ t, Contracts (N t) (a t))
    {X : Matrix A A ℂ} (hx : X.IsHermitian) (ht : X.trace = 0) (T : ℕ) :
    (run C N X T).IsHermitian ∧ (run C N X T).trace = 0 ∧
      advantage (run C N X T) ≤ (∏ t ∈ Finset.range T, √(1 - a t)) * advantage X := by
  induction T with
  | zero => simpa [run] using And.intro hx (And.intro ht (le_refl (advantage X)))
  | succ t ih =>
    obtain ⟨hh, ht', h⟩ := ih
    have hc' := hermitian_image (hc t) hh
    have hf := ha t hc' ((KrausFamily.trace_map (hc t) _).trans ht')
    rw [run]
    refine ⟨hermitian_image (hn t) hc', ?_, hf.trans ?_⟩
    · rw [KrausFamily.trace_map (hn t), KrausFamily.trace_map (hc t), ht']
    rw [Finset.prod_range_succ, mul_comm _ (√(1 - a t)), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((control_contracts (hc t) hh ht').trans h)
      (Real.sqrt_nonneg _)

/-- The average error of a test accepting its first hypothesis on M. -/
def bitError (M P R : Matrix A A ℂ) : ℝ :=
  (1 - (M * P).trace.re + (M * R).trace.re) / 2

/-- Time-dependent version. Each noise channel can itself be a
heterogeneous product by applying `Separates.prod` at each time. -/
theorem bit_test [Nonempty A] {C N : ℕ → KrausFamily A A}
    (hc : ∀ t, (C t).IsTP) (hn : ∀ t, (N t).IsTP)
    {a : ℕ → ℝ} (ha : ∀ t, Contracts (N t) (a t))
    {P R M : Matrix A A ℂ} (hp : P.PosSemidef) (hr : R.PosSemidef)
    (hpt : P.trace = 1) (hrt : R.trace = 1) (hm : 0 ≤ M) (hm' : M ≤ 1) (T : ℕ) :
    1 - 2 * bitError M (run C N P T) (run C N R T) ≤
      ∏ t ∈ Finset.range T, √(1 - a t) := by
  obtain ⟨hh, _, h⟩ := run_bound hc hn ha (hp.isHermitian.sub hr.isHermitian)
    (by rw [trace_sub, hpt, hrt, sub_self]) T
  have h' := (hh.re_trace_effect_le_posPart hm hm').trans h
  have h₁ := advantage_le hp hr
  rw [hpt, Complex.one_re] at h₁
  replace h' := h'.trans (mul_le_of_le_one_right
    (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _) h₁)
  rw [run_sub, Matrix.mul_sub, trace_sub, Complex.sub_re] at h'
  unfold bitError
  linarith

/-- The nonunital memory bound for a uniform classical bit. With n wires
one loses at least the displayed fraction of the discrimination advantage
at each step, even with arbitrary channels for the controls. -/
theorem nonunital_memory {n : ℕ} {K : KrausFamily Q Q} (hk : K.IsTP)
    {C : ℕ → KrausFamily (Wires n) (Wires n)} (hc : ∀ t, (C t).IsTP)
    {P R M : Matrix (Wires n) (Wires n) ℂ} (hp : P.PosSemidef) (hr : R.PosSemidef)
    (hpt : P.trace = 1) (hrt : R.trace = 1) (hm : 0 ≤ M) (hm' : M ≤ 1)
    (T : ℕ) {ε : ℝ} (he : bitError M (run C (fun _ ↦ noise K n) P T)
      (run C (fun _ ↦ noise K n) R T) ≤ ε) :
    1 - 2 * ε ≤ √(1 - loss (K.map 1) ^ n) ^ T := by
  have h := bit_test hc (fun _ ↦ noise_tp hk n)
    (fun _ ↦ (noise_separates hk n).contracts (noise_tp hk n))
    hp hr hpt hrt hm hm' T
  rw [Finset.prod_const, Finset.card_range] at h
  linarith

end

end Reliability.Bath
