/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.LogicalDimension
import QICLean.Analysis.FunctionalCalculus.SpectralQuadraticForm

/-!
# Conditional point masses from a protected logical dimension

A positive operator on the code that commutes with the logical actions
has largest eigenvalue at most its trace divided by the protected
dimension. Apply this to a compressed measurement event on a logical
invariant subspace. Any single basis outcome inside the event has mass
at most the same fraction of the mass of the event.

The invariant subspace can itself be chosen as an eigenspace of a
compressed test, allowing bounds on its mixed state to control arbitrary
codewords.
-/

open Finset Matrix Module
open scoped ComplexOrder

namespace QCode

variable {n : Type*} [Fintype n] [DecidableEq n] {Q V : QCode n}
    {L : Set (Matrix n n ℂ)} {K : ℕ}

/-- A comparison on each eigenvalue is valid for every quadratic form. -/
theorem _root_.Matrix.IsHermitian.mul_re_dotProduct_le_of_eigenvalues
    {H : Matrix n n ℂ} (hh : H.IsHermitian) (a b : ℝ)
    (h : ∀ i, a * hh.eigenvalues i ≤ b) (v : n → ℂ) :
    a * (star v ⬝ᵥ (H *ᵥ v)).re ≤ b * (star v ⬝ᵥ v).re := by
  have hw : ∑ i, hh.spectralWeight v i = (star v ⬝ᵥ v).re := by
    simpa [← hh.cfc_eq, cfc_const_one ℝ H] using
      (hh.re_dotProduct_cfc_mulVec_eq_sum (fun _ => 1) v).symm
  rw [hh.re_dotProduct_mulVec_eq_sum, ← hw, Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm, mul_comm b]
  exact mul_le_mul_of_nonneg_left (h i) (hh.spectralWeight_nonneg v i)

theorem projMatrix_mul_of_le (hq : V ≤ Q) :
    Q.projMatrix * V.projMatrix = V.projMatrix := by
  apply Matrix.ext_iff_mulVec.2
  intro v
  rw [← mulVec_mulVec]
  exact Q.projMatrix_mulVec_of_mem (hq (V.projMatrix_mulVec_mem _))

theorem mul_projMatrix_of_le (hq : V ≤ Q) :
    V.projMatrix * Q.projMatrix = V.projMatrix := by
  simpa only [conjTranspose_mul, Submodule.conjTranspose_projMatrix] using
    congrArg Matrix.conjTranspose (projMatrix_mul_of_le hq)

theorem eigenvalue_mul_projMatrix {H : Matrix n n ℂ} {c : ℂ}
    (he : ∀ v ∈ V, H *ᵥ v = c • v) : H * V.projMatrix = c • V.projMatrix := by
  apply Matrix.ext_iff_mulVec.2
  intro v
  rw [← mulVec_mulVec, smul_mulVec, he _ (V.projMatrix_mulVec_mem _)]

/-- In a positive observable supported on the code and commuting with
the logical actions, the trace pays for each eigenvalue at least `K` times. -/
theorem LogicalDimensionGE.mul_eigenvalue_le_trace (h : Q.LogicalDimensionGE L K)
    {H : Matrix n n ℂ} (hh : H.PosSemidef) (hr : ∀ v, H *ᵥ v ∈ Q)
    (hc : ∀ B ∈ L, Commute B H) (i : n) :
    K * hh.isHermitian.eigenvalues i ≤ H.trace.re := by
  by_cases hi : hh.isHermitian.eigenvalues i = 0
  · rw [hi, mul_zero]
    exact (Complex.nonneg_iff.1 hh.trace_nonneg).1
  obtain ⟨V, _, _, hd, he, _⟩ := h.exists_eigenspace hh.isHermitian hr hc i hi
  have ho : (1 - V.projMatrix).PosSemidef := by
    have ho' := posSemidef_conjTranspose_mul_self (1 - V.projMatrix)
    rwa [conjTranspose_sub, conjTranspose_one, Submodule.conjTranspose_projMatrix,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, V.projMatrix_mul_self,
      sub_self, sub_zero] at ho'
  have ht := (Complex.nonneg_iff.1 (hh.trace_mul_nonneg ho)).1
  rw [Matrix.mul_sub, Matrix.mul_one, eigenvalue_mul_projMatrix he, trace_sub, trace_smul,
    Submodule.trace_projMatrix, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re, mul_comm] at ht
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (hh.eigenvalues_nonneg i)).trans
    (sub_nonneg.1 ht)

/-- A single column of a factor has squared norm at most the total
squared norm divided by the protected dimension. -/
theorem LogicalDimensionGE.mul_gram_diag_le_trace (h : Q.LogicalDimensionGE L K)
    {A : Matrix n n ℂ} (hr : ∀ v, A *ᵥ v ∈ Q)
    (hc : ∀ B ∈ L, Commute B (A * Aᴴ)) (y : n) :
    K * ((Aᴴ * A) y y).re ≤ (Aᴴ * A).trace.re := by
  let v := A.col y
  let H := A * Aᴴ
  have he : (Aᴴ * A) y y = star v ⬝ᵥ v := rfl
  have hn (u : n → ℂ) : (star u ⬝ᵥ u).re = ‖WithLp.toLp 2 u‖ ^ 2 :=
    re_star_dotProduct_self_eq_norm_sq _
  rw [he, trace_mul_comm]
  have hh : H.PosSemidef := posSemidef_self_mul_conjTranspose A
  have ht := hh.isHermitian.mul_re_dotProduct_le_of_eigenvalues K H.trace.re
    (h.mul_eigenvalue_le_trace hh (fun u => by unfold H; rw [← mulVec_mulVec]; exact hr _) hc) v
  by_cases hv : v = 0
  · rw [hv, dotProduct_zero, Complex.zero_re, mul_zero]
    exact (Complex.nonneg_iff.1 hh.trace_nonneg).1
  have hpos : 0 < (star v ⬝ᵥ v).re := (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 hv)).1
  have hs : (star v ⬝ᵥ v).re ^ 2 ≤ (star v ⬝ᵥ (H *ᵥ v)).re := by
    have hx : (Aᴴ *ᵥ v) y = star v ⬝ᵥ v := rfl
    unfold H
    rw [← mulVec_mulVec, star_dotProduct_mulVec, hn (Aᴴ *ᵥ v),
      EuclideanSpace.norm_sq_eq]
    refine le_trans ?_ (single_le_sum (f := fun i => ‖(Aᴴ *ᵥ v) i‖ ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ y))
    rw [hx]
    exact pow_le_pow_left₀ hpos.le (Complex.re_le_norm _) _
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ht

/-- Input-basis probabilities of the maximally mixed state on a subspace.
The columns of the unitary give the measurement basis. -/
noncomputable def basisMass (V : QCode n) (U : Matrix n n ℂ) (y : n) : ℝ :=
  ((Uᴴ * V.projMatrix * U) y y).re / (finrank ℂ V : ℝ)

theorem basisMass_nonneg (V : QCode n) (U : Matrix n n ℂ) (y : n) :
    0 ≤ V.basisMass U y := by
  have hp : (Uᴴ * V.projMatrix * U).PosSemidef := by
    have he := posSemidef_conjTranspose_mul_self (V.projMatrix * U)
    rwa [conjTranspose_mul, Submodule.conjTranspose_projMatrix, ← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ V.projMatrix V.projMatrix, V.projMatrix_mul_self] at he
  exact div_nonneg (Complex.nonneg_iff.1 hp.diag_nonneg).1 (Nat.cast_nonneg _)

theorem sum_basisMass (hv : V ≠ ⊥) {U : Matrix n n ℂ} (hu : U ∈ unitaryGroup n ℂ) :
    ∑ y, V.basisMass U y = 1 := by
  have hd : finrank ℂ V ≠ 0 := mt Submodule.finrank_eq_zero.1 hv
  unfold basisMass
  rw [← Finset.sum_div, ← Complex.re_sum]
  change (Uᴴ * V.projMatrix * U).trace.re / _ = _
  rw [trace_mul_cycle, show U * Uᴴ = 1 from Unitary.mul_star_self_of_mem hu, Matrix.one_mul,
    Submodule.trace_projMatrix, Complex.natCast_re, div_self (by positivity)]

/-- The average in a nonzero eigenspace is its eigenvalue. This form
allows the eigenproblem to be compressed to a larger subspace. -/
theorem sum_basisMass_mul_of_eigenvalue (hq : V ≤ Q) (hv : V ≠ ⊥)
    (U : Matrix n n ℂ) (f : n → ℝ) {c : ℝ}
    (he : ∀ v ∈ V, (Q.projMatrix * (U * diagonal (fun y => (f y : ℂ)) * Uᴴ) *
      Q.projMatrix) *ᵥ v = (c : ℂ) • v) :
    ∑ y, V.basisMass U y * f y = c := by
  have ht := congrArg Matrix.trace (eigenvalue_mul_projMatrix he)
  rw [Matrix.mul_assoc _ Q.projMatrix, projMatrix_mul_of_le hq,
    trace_mul_cycle, mul_projMatrix_of_le hq, ← Matrix.mul_assoc, trace_mul_cycle,
    ← Matrix.mul_assoc,
    trace_smul, Submodule.trace_projMatrix, smul_eq_mul] at ht
  have hd : finrank ℂ V ≠ 0 := mt Submodule.finrank_eq_zero.1 hv
  have hre := congrArg Complex.re ht
  simp only [trace, diag_apply, Complex.re_sum, mul_diagonal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.natCast_re] at hre
  simp only [basisMass, div_mul_eq_mul_div, ← Finset.sum_div]
  exact (div_eq_iff (by positivity)).2 hre

/-- **Conditional mass bound.** If a basis event commutes with the logical
actions after compression, any specified outcome inside it has at most a
`1/K` share of its probability on every reducing subspace of the code. -/
theorem LogicalDimensionGE.mul_basisMass_le_sum (h : Q.LogicalDimensionGE L K)
    (hq : V ≤ Q) (hV : ∀ B ∈ L, Commute B V.projMatrix) (U : Matrix n n ℂ)
    (p : n → Prop) [DecidablePred p]
    (hc : ∀ B ∈ L, Commute B (Q.projMatrix *
      (U * diagonal (fun z => if p z then 1 else 0) * Uᴴ) * Q.projMatrix))
    (y : n) (hy : p y) : K * V.basisMass U y ≤ ∑ z with p z, V.basisMass U z := by
  let D : Matrix n n ℂ := diagonal (fun z => if p z then 1 else 0)
  let A := V.projMatrix * U * D
  have hs : Dᴴ = D := by simp [D, diagonal_conjTranspose, Pi.star_def, apply_ite star]
  have hi : D * D = D := by
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext z
    split <;> simp
  have hr (v : n → ℂ) : A *ᵥ v ∈ Q := by
    unfold A
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact hq (V.projMatrix_mulVec_mem _)
  have hcomm (B : Matrix n n ℂ) (hb : B ∈ L) : Commute B (A * Aᴴ) := by
    have hh := ((hV B hb).mul_right (hc B hb)).mul_right (hV B hb)
    change Commute B (V.projMatrix * (Q.projMatrix * (U * D * Uᴴ) * Q.projMatrix) *
      V.projMatrix) at hh
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ Q.projMatrix, projMatrix_mul_of_le hq,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, mul_projMatrix_of_le hq] at hh
    unfold A
    rw [conjTranspose_mul, conjTranspose_mul, hs, Submodule.conjTranspose_projMatrix,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ D D, hi]
    simpa only [Matrix.mul_assoc] using hh
  have he (z : n) : (Aᴴ * A) z z = if p z then (Uᴴ * V.projMatrix * U) z z else 0 := by
    unfold A
    rw [conjTranspose_mul, hs, conjTranspose_mul, Submodule.conjTranspose_projMatrix,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ V.projMatrix V.projMatrix,
      Submodule.projMatrix_mul_self, Matrix.mul_assoc D, Matrix.mul_assoc D]
    unfold D
    rw [mul_diagonal, diagonal_mul]
    split <;> simp
  have ht := h.mul_gram_diag_le_trace hr hcomm y
  rw [he, ite_eq_left hy, trace, Complex.re_sum] at ht
  simp only [diag_apply, he, apply_ite Complex.re, Complex.zero_re] at ht
  rw [← sum_filter] at ht
  simp only [basisMass, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)

/-- **From an average on invariant subspaces to a worst-case projection.**
Suppose a nonnegative diagonal test accepts the designated basis input
with certainty and its compression commutes with the logical actions.
Then the projection probability of the input is at most the average
acceptance on some nonzero reducing subspace, unless the projection
vanishes. -/
theorem LogicalDimensionGE.exists_basisMass_ge (h : Q.LogicalDimensionGE L K)
    (U : Matrix n n ℂ) (f : n → ℝ) (hf : ∀ y, 0 ≤ f y) (x : n) (hx : f x = 1)
    (hc : ∀ B ∈ L, Commute B (Q.projMatrix * (U * diagonal (fun y => (f y : ℂ)) * Uᴴ) *
      Q.projMatrix))
    (hp : 0 < ‖WithLp.toLp 2 (Q.projMatrix *ᵥ U.col x)‖ ^ 2) :
    ∃ V : QCode n, V ≤ Q ∧ V ≠ ⊥ ∧ (∀ B ∈ L, Commute B V.projMatrix) ∧
      ‖WithLp.toLp 2 (Q.projMatrix *ᵥ U.col x)‖ ^ 2 ≤ ∑ y, V.basisMass U y * f y := by
  let H := Q.projMatrix * (U * diagonal (fun y => (f y : ℂ)) * Uᴴ) * Q.projMatrix
  have hh : H.IsHermitian := by
    simp only [H, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
      Submodule.conjTranspose_projMatrix, diagonal_conjTranspose, Pi.star_def,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  have hr (v : n → ℂ) : H *ᵥ v ∈ Q := by
    unfold H
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact Q.projMatrix_mulVec_mem _
  let v := Q.projMatrix *ᵥ U.col x
  let p := ‖WithLp.toLp 2 v‖ ^ 2
  have hn : (star v ⬝ᵥ v).re = p := re_star_dotProduct_self_eq_norm_sq _
  have hv : v ∈ Q := Q.projMatrix_mulVec_mem _
  have hlow : p * p ≤ (star v ⬝ᵥ (H *ᵥ v)).re := by
    let u := Uᴴ *ᵥ v
    have he : u x = star v ⬝ᵥ v := by
      change star (U.col x) ⬝ᵥ v = _
      simpa only [Q.projMatrix_mulVec_of_mem hv] using
        (star_projMatrix_mulVec_dotProduct Q (U.col x) v).symm
    unfold H
    rw [star_dotProduct_projMatrix_mul_mul_mulVec, Q.projMatrix_mulVec_of_mem hv,
      ← mulVec_mulVec, ← mulVec_mulVec, star_dotProduct_mulVec]
    have he' : (star u ⬝ᵥ (diagonal (fun y => (f y : ℂ)) *ᵥ u)).re =
        ∑ y, Complex.normSq (u y) * f y := by
      rw [dotProduct, Complex.re_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mulVec_diagonal, Pi.star_apply, mul_left_comm, Complex.star_def,
        ← Complex.normSq_eq_conj_mul_self, Complex.mul_re]
      simp [mul_comm]
    rw [he']
    refine le_trans ?_ (single_le_sum (f := fun y => Complex.normSq (u y) * f y)
      (fun y _ => mul_nonneg (Complex.normSq_nonneg _) (hf y)) (mem_univ x))
    rw [hx, mul_one, he, ← hn, Complex.normSq_apply]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  obtain ⟨i, _, hi⟩ := exists_max_image univ hh.eigenvalues ⟨x, mem_univ _⟩
  have hhigh := hh.mul_re_dotProduct_le_of_eigenvalues 1 (hh.eigenvalues i)
    (fun j => by rw [one_mul]; exact hi j (mem_univ _)) v
  rw [one_mul, hn] at hhigh
  have hle := (mul_le_mul_iff_left₀ hp).1 (hlow.trans hhigh)
  obtain ⟨V, hq, hne, _, hv', hcomm⟩ := h.exists_eigenspace hh hr hc i (hp.trans_le hle).ne'
  refine ⟨V, hq, hne, hcomm, ?_⟩
  rw [sum_basisMass_mul_of_eigenvalue hq hne U f hv']
  exact hle

end QCode
