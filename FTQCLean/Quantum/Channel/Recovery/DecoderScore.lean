/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity

/-!
# Competing recoveries of one quantum system

The entanglement fidelities of a single decoder on
Hilbert–Schmidt orthogonal isometries with the same range
sum to at most one. This is Bessel's inequality applied
to the restrictions of the Kraus operators to that range.
There is no measurement restriction on the decoder.
-/

open Finset Matrix Capacity
open scoped ComplexOrder MatrixOrder

namespace KrausFamily

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {D : KrausFamily A B} {U : I → Matrix A B ℂ} {S : Finset I}

/-- Entanglement fidelity after applying the isometry `V`
and the decoder `D`, with a full logical reference. -/
noncomputable def score (D : KrausFamily A B) (V : Matrix A B ℂ) : ℝ :=
  entFidelity (D.comp (KrausFamily.single V)).map

omit [DecidableEq A] in
theorem score_eq (D : KrausFamily A B) (V : Matrix A B ℂ) :
    D.score V = (∑ i, Complex.normSq (D.op i * V).trace) / (Fintype.card B : ℝ) ^ 2 := by
  rw [score, entFidelity_map]
  change (∑ i : D.Index × Unit, Complex.normSq (D.op i.1 * V).trace) / _ = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]

omit [DecidableEq A] in
theorem score_nonneg (D : KrausFamily A B) (V : Matrix A B ℂ) : 0 ≤ D.score V :=
  entFidelity_map_nonneg _

theorem IsTP.score_le_one (hD : D.IsTP) {V : Matrix A B ℂ} (hv : Vᴴ * V = 1) :
    D.score V ≤ 1 := by
  have hi : (KrausFamily.single V).IsTP := by rw [isTP_iff_effect_eq_one, effect_single, hv]
  exact entFidelity_map_le_one (hD.comp hi)

omit [DecidableEq A] in
private theorem trace_bessel [Nonempty B] (X : Matrix B A ℂ)
    (hu : ∀ i ∈ S, (U i)ᴴ * U i = 1)
    (ho : (S : Set I).Pairwise fun i j => ((U i)ᴴ * U j).trace = 0) :
    ∑ i ∈ S, Complex.normSq (X * U i).trace ≤ (Fintype.card B : ℝ) * (X * Xᴴ).trace.re := by
  let d : ℝ := Fintype.card B
  let q := ∑ i ∈ S, Complex.normSq (X * U i).trace
  let Y := ∑ i ∈ S, (X * U i).trace • (U i)ᴴ
  have hd : 0 < d := by unfold d; positivity
  have hy (Z : Matrix B A ℂ) :
      (Z * Yᴴ).trace = ∑ i ∈ S, star (X * U i).trace * (Z * U i).trace := by
    simp only [Y, conjTranspose_sum, conjTranspose_smul, conjTranspose_conjTranspose,
      Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
  have hx : (X * Yᴴ).trace.re = q := by
    simp only [hy, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum,
      Complex.ofReal_re, q]
  have hx' : (Y * Xᴴ).trace.re = q := by
    rw [← show (X * Yᴴ)ᴴ = Y * Xᴴ by rw [conjTranspose_mul, conjTranspose_conjTranspose],
      trace_conjTranspose, Complex.star_def, Complex.conj_re, hx]
  have hm (i) (hi : i ∈ S) : (Y * U i).trace = (X * U i).trace * (Fintype.card B : ℂ) := by
    unfold Y
    rw [Matrix.sum_mul, trace_sum, sum_eq_single_of_mem i hi]
    · rw [Matrix.smul_mul, hu i hi, trace_smul, trace_one, smul_eq_mul]
    · intro j hj hn
      rw [Matrix.smul_mul, trace_smul, ho hj hi hn, smul_zero]
  have hq : (Y * Yᴴ).trace.re = q * d := by
    rw [hy, Complex.re_sum]
    unfold q d
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [hm i hi, ← mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have ht := (Complex.nonneg_iff.mp
    (posSemidef_self_mul_conjTranspose (d • X - Y)).trace_nonneg).1
  rw [conjTranspose_sub, conjTranspose_smul, star_trivial, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub] at ht
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul, hx, hx', hq] at ht
  change q ≤ d * _
  exact le_of_mul_le_mul_left (by linarith) hd

/-- **Dimension budget for mutually orthogonal encodings.** The
decoder receives all alternatives in the same subspace. A subspace
of dimension one logical register gives a unit budget. -/
theorem IsTP.sum_score_le [Nonempty B] (hD : D.IsTP)
    (hu : ∀ i ∈ S, (U i)ᴴ * U i = 1)
    (ho : (S : Set I).Pairwise fun i j => ((U i)ᴴ * U j).trace = 0)
    {P : Matrix A A ℂ} (hp : P.IsHermitian) (hi : P * P = P)
    (hr : ∀ i ∈ S, P * U i = U i) :
    ∑ i ∈ S, D.score (U i) ≤ P.trace.re / Fintype.card B := by
  have hB : 0 < (Fintype.card B : ℝ) := by positivity
  have he (i) (hi : i ∈ S) (j : D.Index) :
      D.op j * U i = D.op j * P * U i := by rw [Matrix.mul_assoc, hr i hi]
  have htrace :
      ∑ j, (D.op j * P * (D.op j * P)ᴴ).trace.re = P.trace.re := by
    rw [← Complex.re_sum, ← trace_sum]
    have hm (j) : D.op j * P * (D.op j * P)ᴴ = D.op j * P * (D.op j)ᴴ := by
      rw [conjTranspose_mul, hp.eq, ← Matrix.mul_assoc, Matrix.mul_assoc (D.op j), hi]
    simp only [hm]
    rw [← D.map_apply, trace_map hD]
  simp only [score_eq]
  rw [← Finset.sum_div, sq, div_eq_mul_inv, mul_inv, ← mul_assoc, ← div_eq_mul_inv,
    ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ hB.le
  rw [div_le_iff₀ hB, sum_comm, mul_comm]
  calc
    _ ≤ ∑ j, (Fintype.card B : ℝ) * (D.op j * P * (D.op j * P)ᴴ).trace.re := by
      refine sum_le_sum fun j _ => le_trans ?_ (trace_bessel (D.op j * P) hu ho)
      exact le_of_eq (sum_congr rfl fun i hi => by rw [he i hi j])
    _ = _ := by rw [← Finset.mul_sum, htrace]

end KrausFamily
