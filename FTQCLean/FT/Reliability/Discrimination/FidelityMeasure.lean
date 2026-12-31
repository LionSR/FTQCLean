/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.FidelityProduct
import FTQCLean.FT.Reliability.Discrimination.BathMemory

/-!
# Binary discrimination from complementary factorizations

A test and its complement give two joint Gram matrices. Weight the
two hypotheses reciprocally on the two outcomes. The resulting trace
inequality is bilinear in the input states, so it passes from vectors
to arbitrary positive operators.
-/

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Reliability.Bath

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

private def outcome (K : KrausFamily A B) (M : Matrix B B ℂ) (u v : A → ℂ) :
    Matrix K.Index K.Index ℂ :=
  (imageVec K u)ᵀ * Mᵀ * (imageVec K v)ᵀᴴ

private theorem outcome_pos (K : KrausFamily A B) {M : Matrix B B ℂ} (hm : M.PosSemidef)
    (u v : A → ℂ) :
    Gram (outcome K M u u) (outcome K M u v) (outcome K M v v) :=
  (Gram.positive hm.transpose).transform (imageVec K u)ᵀ (imageVec K v)ᵀ

private theorem trace_outcome (K : KrausFamily A B) (M : Matrix B B ℂ) (u : A → ℂ) :
    (outcome K M u u).trace = (M * K.map (dyad u u)).trace := by
  rw [map_dyad, ← trace_transpose (M * _), transpose_mul, transpose_mul,
    trace_mul_cycle, trace_mul_cycle, outcome]
  rfl

private theorem outcome_add [DecidableEq B] (K : KrausFamily A B)
    (M : Matrix B B ℂ) (u v : A → ℂ) :
    outcome K M u v + outcome K (1 - M) u v = env K (dyad u v) := by
  rw [outcome, outcome, ← Matrix.add_mul, ← Matrix.mul_add, ← transpose_add,
    add_sub_cancel, transpose_one, Matrix.mul_one, env_dyad, transpose_mul]
  rfl

private def weighted (K : KrausFamily A B) (M : Matrix B B ℂ) (b : ℝ)
    (P : Matrix A A ℂ) : ℝ :=
  P.trace.re + b * (P.trace.re - 2 * (M * K.map P).trace.re)

private theorem trace_weight [DecidableEq A] [DecidableEq B]
    {K : KrausFamily A B} (hk : K.IsTP) (M : Matrix B B ℂ) (u : A → ℂ) (b : ℝ) :
    (((↑(1 - b) : ℂ) • outcome K M u u) +
      ((↑(1 + b) : ℂ) • outcome K (1 - M) u u)).trace.re =
        weighted K M b (dyad u u) := by
  simp only [trace_add, trace_smul, smul_eq_mul, trace_outcome, Complex.mul_re,
    Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.sub_mul,
    one_mul, trace_sub, Complex.sub_re, KrausFamily.trace_map hk, weighted]
  ring


private theorem vector_test [DecidableEq A] [DecidableEq B]
    {K : KrausFamily A B} (hk : K.IsTP) {a : ℝ} (ha : Fidelity K a)
    {M : Matrix B B ℂ} (hm : 0 ≤ M) (hm' : M ≤ 1) (u v : A → ℂ)
    {b : ℝ} (hb : -1 ≤ b) (hb' : b ≤ 1) :
    (1 - b ^ 2) * a * (mass u * mass v) ≤
      weighted K M b (dyad u u) * weighted K M (-b) (dyad v v) := by
  have hc : 0 ≤ 1 - b := sub_nonneg.mpr hb'
  have hd : 0 ≤ 1 + b := by linarith
  have h := ((outcome_pos K (nonneg_iff_posSemidef.mp hm) u v).weights hc hd).add
    ((outcome_pos K (Matrix.le_iff.mp hm') u v).weights hd hc)
  rw [mul_comm (1 + b) (1 - b), ← smul_add, outcome_add] at h
  have hh := ha.scaled h
  rw [Real.sq_sqrt (mul_nonneg hc hd), trace_weight hk] at hh
  rw [← trace_weight hk M v (-b), sub_neg_eq_add, ← sub_eq_add_neg]
  convert hh using 2
  ring

private theorem weighted_sum (K : KrausFamily A B) (M : Matrix B B ℂ) (b : ℝ)
    (u : A → A → ℂ) :
    weighted K M b (∑ i, dyad (u i) (u i)) =
      ∑ i, weighted K M b (dyad (u i) (u i)) := by
  simp only [weighted, trace_sum, map_sum, Complex.re_sum, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

private theorem sum_cross {z : ℝ} {a b c d : A → ℝ}
    (h : ∀ i j, z * (a i * b j) ≤ c i * d j) :
    z * ((∑ i, a i) * ∑ j, b j) ≤ (∑ i, c i) * ∑ j, d j := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j

/-- Every effect and every real tilt give a bilinear inequality between
the input weights and the two output distributions. -/
theorem Fidelity.tilt [DecidableEq A] [DecidableEq B]
    {K : KrausFamily A B} (hk : K.IsTP) {a : ℝ} (ha : Fidelity K a)
    {M : Matrix B B ℂ} (hm : 0 ≤ M) (hm' : M ≤ 1)
    {P Q₁ : Matrix A A ℂ} (hp : P.PosSemidef) (hq : Q₁.PosSemidef)
    {b : ℝ} (hb : -1 ≤ b) (hb' : b ≤ 1) :
    (1 - b ^ 2) * a * (P.trace.re * Q₁.trace.re) ≤
      (P.trace.re + b * (P.trace.re - 2 * (M * K.map P).trace.re)) *
      (Q₁.trace.re - b * (Q₁.trace.re - 2 * (M * K.map Q₁).trace.re)) := by
  have hh : Q₁.trace.re - b * (Q₁.trace.re - 2 * (M * K.map Q₁).trace.re) =
      weighted K M (-b) Q₁ := by rw [weighted, neg_mul, sub_eq_add_neg]
  rw [hh, ← weighted]
  obtain ⟨u, rfl⟩ := columns hp
  obtain ⟨v, rfl⟩ := columns hq
  rw [weighted_sum, weighted_sum]
  simp only [trace_sum, Complex.re_sum]
  refine sum_cross ?_
  intro i j
  exact vector_test hk ha hm hm' (u i) (v j) hb hb'


private theorem scalar_tilt {x y z a : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hx : x ≤ z) (hy : 0 ≤ y)
    (hh : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → (1 - b ^ 2) * a * (z * z) ≤
      (z + b * (z - 2 * x)) * (z - b * (z - 2 * y))) :
    x - y ≤ √(1 - a) * z := by
  let d := x - y
  have hd : d ≤ z := by unfold d; linarith
  have hs (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
      (1 - b ^ 2) * a * (z * z) ≤ (z - b * d) ^ 2 := by
    refine le_trans (hh b hb hb') ?_
    unfold d
    linarith [sq_nonneg (b * (z - x - y))]
  rcases lt_or_ge a 1 with h | h
  · let r := √(1 - a)
    have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr h)
    have he : r ^ 2 = 1 - a := Real.sq_sqrt (sub_nonneg.mpr h.le)
    have hr' : r ≤ 1 := by nlinarith
    have hu := hs r hr.le hr'
    have h₀ : 0 ≤ z - r * d := by
      linarith [mul_le_mul_of_nonneg_left hd hr.le, mul_le_of_le_one_left hz hr']
    have hv : a * z ≤ z - r * d := by
      apply (sq_le_sq₀ (mul_nonneg ha hz) h₀).mp
      rw [he] at hu
      linarith
    apply le_of_mul_le_mul_left _ hr
    change r * d ≤ r * (r * z)
    rw [← mul_assoc, ← sq, he]
    linarith
  by_cases hd' : d ≤ 0
  · exact hd'.trans (mul_nonneg (Real.sqrt_nonneg _) hz)
  have he : 0 < d := lt_of_not_ge hd'
  have hz' := he.trans_le hd
  let b := d / (2 * z)
  have hb : 0 < b := div_pos he (by positivity)
  have hb' : b ≤ 1/2 := by
    unfold b
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have heq : b * z = d / 2 := by unfold b; field_simp
  have ht := hs b hb.le (by linarith)
  have hi : (1 - b ^ 2) * (z * z) ≤ (z - b * d) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by nlinarith) h) (by positivity)) ht
  have hm := mul_le_mul_of_nonneg_right (show b ^ 2 ≤ 1/4 by nlinarith) (sq_nonneg d)
  exfalso
  linarith [congrArg (fun u : ℝ ↦ u ^ 2) heq, congrArg (· * d) heq, sq_pos_of_pos he]


/-- Distinguishing two positive operators of the same (arbitrary)
trace after the channel. The test is any effect on the whole output. -/
theorem Fidelity.effect [DecidableEq A] [DecidableEq B]
    {K : KrausFamily A B} (hk : K.IsTP) {a : ℝ} (ha : Fidelity K a)
    {M : Matrix B B ℂ} (hm : 0 ≤ M) (hm' : M ≤ 1)
    {P Q₁ : Matrix A A ℂ} (hp : P.PosSemidef) (hq : Q₁.PosSemidef)
    (ht : P.trace = Q₁.trace) :
    (M * K.map P).trace.re - (M * K.map Q₁).trace.re ≤ √(1 - a) * P.trace.re := by
  have hh := KrausFamily.isKrausCPTP_map hk
  have hx := (Matrix.le_iff.mp hm').re_trace_mul_nonneg (hh.map_posSemidef hp)
  rw [Matrix.sub_mul, one_mul, trace_sub, Complex.sub_re, KrausFamily.trace_map hk] at hx
  refine scalar_tilt (Complex.nonneg_iff.mp hp.trace_nonneg).1 ha.1
    (sub_nonneg.mp hx) ((nonneg_iff_posSemidef.mp hm).re_trace_mul_nonneg
      (hh.map_posSemidef hq)) ?_
  intro b hb hb'
  simpa only [← ht] using ha.tilt hk hm hm' hp hq (by linarith : -1 ≤ b) hb'

/-- The factorization bound gives a trace-norm contraction on all
traceless Hermitian inputs. No ancillary identity channel is assumed. -/
theorem Fidelity.contracts [DecidableEq A] [DecidableEq B]
    {K : KrausFamily A B} (hk : K.IsTP) {a : ℝ} (ha : Fidelity K a) :
    Contracts K a := by
  intro X hx ht
  have hp := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)
  have hn := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)
  have hh := hermitian_image hk hx
  have he : X⁺.trace = X⁻.trace := by
    rw [← sub_eq_zero, ← trace_sub, CFC.posPart_sub_negPart X hx, ht]
  have h := ha.effect hk (nonneg_iff_posSemidef.mpr hh.posPartSupportProj_posSemidef)
    hh.posPartSupportProj_le_one hp hn he
  rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub, ← map_sub,
    CFC.posPart_sub_negPart X hx, hh.posPartSupportProj_mul_self] at h
  exact h

end

end Reliability.Bath
