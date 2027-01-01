/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.IndependentChannels
import FTQCLean.FT.Decoding.SyndromeTransfer.LocalStochasticLaw

/-!
# Summing coherent masks with a shared bath

`V F r` is the output vector for the faulty locations `F` and the
orthogonal record `r`. The record can contain the final environment
basis index, with no factorization into independent bath indices.
At fixed `r` all amplitudes with the same local pattern are added before
taking any norm. A single bound per side suffices for every observable
and every subset of the classical records.
-/

open Finset Matrix LocationChannels
open scoped ComplexOrder

namespace AmplitudeMasks

noncomputable section

variable {L R N I : Type} [Fintype L] [DecidableEq L] [Fintype R] [Fintype N]

/-- Paired amplitudes, with the same final environment and raw readout. -/
abbrev Paths (L R : Type) := Finset L × Finset L × R

/-- The sum of all the fault amplitudes with a prescribed restriction. -/
def mask (V : Finset L → R → N → ℂ) (S T : Finset L) : R → N → ℂ :=
  ∑ F with F ∩ S = T, V F

/-- The total squared norm in the dilation space. -/
def mass (X : R → N → ℂ) : ℂ := ∑ r, star (X r) ⬝ᵥ X r

/-- The scalar is factored out so this formulation includes `η = 0`
without any division by a strength parameter. -/
def Bounded (V : Finset L → R → N → ℂ) (η : ℝ) : Prop :=
  ∀ S, ∀ T ⊆ S, ∃ X, mask V S T = ((η : ℂ) ^ #T) • X ∧ (mass X).re ≤ 1

variable (V : Finset L → R → N → ℂ) (H : Matrix N N ℂ)

/-- The reduced state after forgetting the final record. -/
def state : Matrix N N ℂ :=
  ∑ r, vecMulVec ((∑ F, V F) r) (star ((∑ F, V F) r))

/-- The weight of a ket and bra at a common outcome. -/
def weight (ω : Paths L R) : ℂ :=
  star (V ω.2.1 ω.2.2) ⬝ᵥ H *ᵥ V ω.1 ω.2.2

omit [DecidableEq L] [Fintype N] in
theorem hermitian : (state V).IsHermitian := by
  unfold Matrix.IsHermitian state
  rw [conjTranspose_sum]
  exact sum_congr rfl fun _ _ => (posSemidef_vecMulVec_self_star _).isHermitian

omit [DecidableEq L] in
theorem trace_state : (state V).trace = mass (∑ F, V F) := by
  rw [state, trace_sum]
  exact sum_congr rfl fun _ _ => (trace_vecMulVec _ _).trans (dotProduct_comm _ _)

omit [DecidableEq L] [Fintype L] [Fintype R] in
private theorem product_sum (A B : Finset (Finset L)) (C : Finset R) :
    ∑ ω ∈ A ×ˢ B ×ˢ C, weight V H ω =
      ∑ r ∈ C, star ((∑ G ∈ B, V G) r) ⬝ᵥ H *ᵥ ((∑ F ∈ A, V F) r) := by
  simp only [sum_product, weight, Finset.sum_apply, mulVec_sum, dotProduct_sum,
    star_sum, sum_dotProduct]
  rw [sum_comm (s := C)]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq L] in
theorem sum_weight : ∑ ω, weight V H ω = (H * state V).trace := by
  rw [← univ_product_univ, ← univ_product_univ, product_sum, state, Matrix.mul_sum, trace_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

private theorem restricted (S : Finset L) (J : Finset (L ⊕ L)) (f : R → Prop)
    [DecidablePred f] :
    ∑ ω : Paths L R with (ω.1.disjSum ω.2.1) ∩ (S.disjSum S) = J ∧ f ω.2.2,
        weight V H ω =
      ∑ r with f r, star (mask V S J.toRight r) ⬝ᵥ H *ᵥ mask V S J.toLeft r := by
  unfold mask
  rw [← product_sum]
  apply sum_congr _ fun _ _ => rfl
  ext ⟨F,G,r⟩
  have hi : F.disjSum G ∩ S.disjSum S = (F ∩ S).disjSum (G ∩ S) := by
    ext (l | l) <;> simp [and_comm]
  simp only [mem_filter, mem_univ, true_and, mem_product, hi, disjSum_eq_iff, and_assoc]

variable {V H} {η : ℝ}

private theorem selected (hH : Contracts H) (C : Finset R) {X Y : R → N → ℂ}
    (hx : (mass X).re ≤ 1) (hy : (mass Y).re ≤ 1) :
    ‖∑ r ∈ C, star (Y r) ⬝ᵥ H *ᵥ X r‖ ≤ 1 := by
  have h (W : R → N → ℂ) :
      ∑ r ∈ C, (star (W r) ⬝ᵥ W r).re ≤ (mass W).re := by
    rw [mass, Complex.re_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).1
  refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ => hH (X r) (Y r)).trans ?_)
  rw [← sum_div, sum_add_distrib]
  linarith only [(h X).trans hx, (h Y).trans hy]

/-- The restriction can also select any collection of physical outcomes. -/
theorem Bounded.restricted_le (hv : Bounded V η) (hη : 0 ≤ η) (hH : Contracts H)
    (S : Finset L) (J : Finset (L ⊕ L)) (hj : J ⊆ S.disjSum S)
    (f : R → Prop) [DecidablePred f] :
    ‖∑ ω : Paths L R with (ω.1.disjSum ω.2.1) ∩ (S.disjSum S) = J ∧ f ω.2.2,
      weight V H ω‖ ≤ η ^ #J := by
  obtain ⟨X,hx,hX⟩ := hv S J.toLeft (subset_disjSum.mp hj).1
  obtain ⟨Y,hy,hY⟩ := hv S J.toRight (subset_disjSum.mp hj).2
  rw [restricted, hx, hy]
  simp only [Pi.smul_apply, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    ← Finset.smul_sum, norm_smul, norm_star, norm_pow, Complex.norm_of_nonneg hη]
  rw [← mul_assoc, ← pow_add, card_toLeft_add_card_toRight]
  exact mul_le_of_le_one_right (pow_nonneg hη _) (selected hH _ hX hY)

variable [DecidableEq I]

/-- Charge each faulty location separately on each side. -/
def pairs (near : I → Finset L) (report : R → Finset I) :
    SyndromeTransfer.Paths (Paths L R) (L ⊕ L) I where
  touch i := (near i).disjSum (near i)
  faults ω := ω.1.disjSum ω.2.1
  report ω := report ω.2.2

/-- A joint system-environment mask bound implies the paired
complex-weight hypothesis used by the cluster expansion. -/
theorem Bounded.cylinder (hv : Bounded V η) (hη : 0 ≤ η) (hH : Contracts H)
    (near : I → Finset L) (report : R → Finset I) :
    (pairs near report).CylinderBound (weight V H) η := by
  intro U J hj B
  have he : (pairs near report).seen U =
      (U.biUnion near).disjSum (U.biUnion near) := by
    ext (l | l) <;> simp [SyndromeTransfer.Paths.seen, pairs]
  rw [he] at hj ⊢
  exact hv.restricted_le hη hH _ J hj (fun r => report r ∈ B)

theorem mass_smul (a : ℝ) (X : R → N → ℂ) :
    (mass ((a : ℂ) • X)).re = a ^ 2 * (mass X).re := by
  simp only [mass, Pi.smul_apply, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, ← Finset.mul_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sq, mul_assoc]

theorem mass_zero {X : R → N → ℂ} (h : (mass X).re ≤ 0) : X = 0 := by
  rw [mass, Complex.re_sum] at h
  have h₀ (r : R) := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (X r))
  funext r
  have hr := (single_le_sum (s := univ) (fun i _ => (h₀ i).1) (mem_univ r)).trans h
  exact dotProduct_star_self_eq_zero.mp (Complex.ext (le_antisymm hr (h₀ r).1) (h₀ r).2.symm)

/-- Equivalent squared-norm criterion. The restriction includes both
required faults and required ideal factors. -/
theorem bounded_iff :
    Bounded V η ↔ ∀ S, ∀ T ⊆ S, (mass (mask V S T)).re ≤ (η ^ #T) ^ 2 := by
  constructor
  · intro h S T ht
    obtain ⟨X,hx,hX⟩ := h S T ht
    rw [hx, ← Complex.ofReal_pow, mass_smul]
    exact mul_le_of_le_one_right (sq_nonneg _) hX
  · intro h S T ht
    have hb := h S T ht
    rw [← Complex.ofReal_pow]
    by_cases hz : η ^ #T = 0
    · rw [hz, zero_pow (by decide : 2 ≠ 0)] at hb
      exact ⟨0, by rw [mass_zero hb, smul_zero], by simp [mass]⟩
    refine ⟨(((η ^ #T)⁻¹ : ℝ) : ℂ) • mask V S T, ?_, ?_⟩
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hz, Complex.ofReal_one, one_smul]
    · rw [mass_smul, inv_pow]
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq
        (inv_mul_cancel₀ (pow_ne_zero 2 hz))

section Comparisons

/-- Changing the split between environment and output by an isometry
preserves the exact local mask condition. -/
theorem Bounded.post {S M : Type} [Fintype S] [Fintype M]
    (hv : Bounded V η) (F : (R → N → ℂ) →ₗ[ℂ] (S → M → ℂ))
    (hf : ∀ x, mass (F x) = mass x) :
    Bounded (fun e => F (V e)) η := by
  intro S T ht
  obtain ⟨X, hX, hx⟩ := hv S T ht
  refine ⟨F X, ?_, by rwa [hf]⟩
  rw [mask, ← map_sum, ← map_smul]
  exact congrArg F hX

open scoped MatrixOrder

variable [DecidableEq N]

private theorem reflection {P : Matrix N N ℂ} (hp : P.IsHermitian) (h : P * P = P) :
    Contracts (P + P - 1) := by
  have hu : (P + P - 1)ᴴ * (P + P - 1) = 1 := by
    rw [conjTranspose_sub, conjTranspose_add, hp.eq, conjTranspose_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add,
      Matrix.add_mul, h]
    abel
  intro u w
  have hb := contracts_of_effect (P := (1 : Matrix N N ℂ)) zero_le_one le_rfl
    ((P + P - 1) *ᵥ u) w
  rw [one_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec] at hb
  exact hb

omit [DecidableEq L] in
/-- The trace distance of two complete instruments can be estimated
by a half-difference of paired weights. The factor one half cancels
the norm cost of taking the difference. -/
theorem traceDistance_le_of_half_difference {W : Finset L → R → N → ℂ} {ε : ℝ}
    (ht : mass (∑ e, V e) = mass (∑ e, W e))
    (h : ∀ H, Contracts H → ‖∑ ω, (weight V H ω - weight W H ω) / 2‖ ≤ ε) :
    traceDistance (state V) (state W) ≤ ε := by
  have he : (state V).trace = (state W).trace := by rw [trace_state, trace_state, ht]
  have hy := (hermitian V).sub (hermitian W)
  have hx := h _ (reflection hy.posPartSupportProj_posSemidef.isHermitian
    hy.posPartSupportProj_mul_posPartSupportProj)
  rw [← sum_div, sum_sub_distrib, sum_weight, sum_weight, ← trace_sub, ← Matrix.mul_sub,
    Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, trace_sub, trace_add,
    hy.posPartSupportProj_mul_self, trace_sub, he, sub_self, sub_zero, ← two_mul,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at hx
  rw [← (re_trace_posPart_eq_traceDistance (hermitian V) (hermitian W) he).1]
  exact (Complex.re_le_norm _).trans hx

end Comparisons

end

end AmplitudeMasks
