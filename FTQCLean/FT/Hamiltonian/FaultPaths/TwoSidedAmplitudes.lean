/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.BathAmplitudesOn
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.OptimizedPureStateTraceError

/-!
# The threshold argument for two-sided expansions

`BathAmplitudes.traceDistance_le_of_amplitudes_on` expands the **vector** of the noisy state in
fault paths, `v = ∑_Φ y Φ`, and the state is `∑_k v_k v_k*`. Here the **state** itself is expanded,
`ρ = ∑_Φ X Φ`, with terms that need not be of the form `y y*`: a term may pair a ket path with a
different bra path. This is the form of the reduced state of a bath whose influence couples the two
paths (`docs/research/baths/noncommuting_bath_proof.md`, Lemmas 4–9).

## Main statements

* `Expands.traceNorm_sum_le_on`: the weighted sum of the terms, in trace norm, for terms bounded on
  the subsets of `V`.
* `traceDistance_le_of_twoSided`: **the threshold argument for a two-sided expansion.** If the sums
  of the terms over the fault paths that contain `S ⊆ V` have trace norm at most `p ^ #S`, the bad
  event has an expansion of weight `ε`, and every term with `f Φ ≠ 1` is a multiple of `ψψ*`, then
  the state has trace distance at most `ε` to `ψ`.
* `traceNorm_pairs_le`: the trace norm of `∑_k u_k v_k*` is at most `‖u‖ ‖v‖` (Cauchy–Schwarz).
-/

open Finset Matrix SignedNoise
open scoped Matrix.Norms.L2Operator

namespace SignedNoise

variable {Loc : Type*} {p : ℝ} {V : Set Loc} {f : Finset Loc → ℝ} {ε : ℝ}
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- **The weighted sum of the terms in trace norm**, for terms bounded on the subsets of `V` and an
expansion in the subsets of `V`. -/
theorem Expands.traceNorm_sum_le_on [Fintype Loc] [DecidableEq Loc] {X : Finset Loc → Matrix N N ℂ}
    (hX : ∀ S : Finset Loc, (∀ l ∈ S, l ∈ V) →
      rectangularTraceNorm (∑ Φ with S ⊆ Φ, X Φ) ≤ p ^ #S)
    (h : Expands p V f ε) : rectangularTraceNorm (∑ Φ, (f Φ : ℂ) • X Φ) ≤ ε := by
  obtain ⟨ι, _, a, S, h1, h2, h3⟩ := h
  have h4 : ∑ Φ, (f Φ : ℂ) • X Φ = ∑ i, (a i : ℂ) • ∑ Φ with S i ⊆ Φ, X Φ := by
    simp only [h2, Complex.ofReal_sum, Complex.ofReal_mul, sum_smul, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    by_cases h5 : S i ⊆ Φ
    · rw [ind_true h5, ite_eq_left h5, Complex.ofReal_one, mul_one]
    · rw [ind_false h5, ite_eq_right h5, Complex.ofReal_zero, mul_zero, zero_smul]
  rw [h4]
  refine (rectangularTraceNorm_sum_smul_le _ _ _).trans ((sum_le_sum fun i _ => ?_).trans h3)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hX _ (h1 i)) (abs_nonneg _)

end SignedNoise

namespace BathAmplitudes

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The trace norm of the pure state of a unit vector is `1`. -/
theorem traceNorm_vecMulVec_self {ψ : N → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    rectangularTraceNorm (vecMulVec ψ (star ψ)) = 1 := by
  have h := rectangularTraceNorm_euclideanOuterProduct_self (WithLp.toLp 2 ψ : EuclideanSpace ℂ N)
  have hn : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ N)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have e : ∑ i, ‖ψ i‖ ^ 2 = (star ψ ⬝ᵥ ψ).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa [hψ] using e
  rw [hn] at h
  exact h

/-- **The threshold argument for a two-sided expansion.** The state `∑_Φ X Φ` is expanded in fault
paths. The sums over the fault paths that contain `S ⊆ V` have trace norm at most `p ^ #S`; the
function `f` has an expansion of weight `ε` in the subsets of `V`; every term with `f Φ ≠ 1` is a
multiple of `ψψ*`; the state has trace `1`. Then it has trace distance at most `ε` to `ψ`. -/
theorem traceDistance_le_of_twoSided {Loc : Type} [Fintype Loc] [DecidableEq Loc]
    {ψ : N → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {X : Finset Loc → Matrix N N ℂ} {p ε : ℝ} {V : Set Loc}
    (hX : ∀ S : Finset Loc, (∀ l ∈ S, l ∈ V) →
      rectangularTraceNorm (∑ Φ with S ⊆ Φ, X Φ) ≤ p ^ #S)
    {f : Finset Loc → ℝ} (hbad : Expands p V f ε)
    (hgood : ∀ Φ, f Φ ≠ 1 → ∃ c : ℂ, X Φ = c • vecMulVec ψ (star ψ))
    (htr : (∑ Φ, X Φ).trace = 1) :
    traceDistance (vecMulVec ψ (star ψ)) (∑ Φ, X Φ) ≤ ε := by
  set P := vecMulVec ψ (star ψ)
  set B := ∑ Φ, (f Φ : ℂ) • X Φ
  have hB := hbad.traceNorm_sum_le_on hX
  have hgood' : ∀ Φ, ∃ c : ℂ, ((1 - f Φ : ℝ) : ℂ) • X Φ = c • P := by
    intro Φ
    by_cases h : f Φ = 1
    · exact ⟨0, by rw [h, sub_self, Complex.ofReal_zero, zero_smul, zero_smul]⟩
    · obtain ⟨c, hc⟩ := hgood Φ h
      exact ⟨((1 - f Φ : ℝ) : ℂ) * c, by rw [hc, smul_smul]⟩
  choose c hc using hgood'
  have hsplit : ∑ Φ, X Φ = B + (∑ Φ, c Φ) • P := by
    rw [sum_smul, ← sum_add_distrib]
    refine sum_congr rfl fun Φ _ => ?_
    rw [← hc Φ, ← add_smul, Complex.ofReal_sub, Complex.ofReal_one, add_sub_cancel, one_smul]
  have hPtr : P.trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hψ]
  have hc1 : ∑ Φ, c Φ = 1 - B.trace := by
    have h := htr
    rw [hsplit, trace_add, trace_smul, hPtr, smul_eq_mul, mul_one] at h
    linear_combination h
  have hdiff : P - ∑ Φ, X Φ = B.trace • P - B := by
    rw [hsplit, hc1, sub_smul, one_smul]
    abel
  unfold traceDistance
  rw [← rectangularTraceNorm_eq_re_trace_abs, hdiff]
  have h1 : rectangularTraceNorm (B.trace • P - B) ≤ ‖B.trace‖ * 1 + rectangularTraceNorm B := by
    rw [sub_eq_add_neg]
    refine (rectangularTraceNorm_add_le _ _).trans ?_
    rw [rectangularTraceNorm_smul, traceNorm_vecMulVec_self hψ, ← neg_one_smul ℂ B,
      rectangularTraceNorm_smul, norm_neg, norm_one, one_mul]
  have h2 := norm_trace_le_rectangularTraceNorm B
  linarith

/-- **Cauchy–Schwarz for pairs of vectors**: `‖∑_k u_k v_k*‖₁ ≤ ‖u‖ ‖v‖`. -/
theorem traceNorm_pairs_le {K : Type} [Fintype K] (u v : K → N → ℂ) :
    rectangularTraceNorm (∑ k, vecMulVec (u k) (star (v k))) ≤
      Real.sqrt (nsq u) * Real.sqrt (nsq v) := by
  let e : (N → ℂ) → EuclideanSpace ℂ N := fun x => WithLp.toLp 2 x
  have hn : ∀ x : N → ℂ, ‖e x‖ ^ 2 = (star x ⬝ᵥ x).re := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp only [e, dotProduct, Pi.star_apply, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsq : ∀ w : K → N → ℂ, Real.sqrt (nsq w) = Real.sqrt (∑ k, ‖e (w k)‖ ^ 2) := by
    intro w
    unfold nsq
    simp only [hn]
  apply rectangularTraceNorm_le_of_forall_contraction
  intro U hU
  have htr : ((∑ k, vecMulVec (u k) (star (v k)))ᴴ * U).trace =
      ∑ k, star (u k) ⬝ᵥ (U *ᵥ v k) := by
    rw [conjTranspose_sum, Matrix.sum_mul, trace_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [conjTranspose_vecMulVec, star_star, vecMulVec_mul, trace_vecMulVec, dotProduct_comm,
      ← dotProduct_mulVec]
  have hk : ∀ k, ‖star (u k) ⬝ᵥ (U *ᵥ v k)‖ ≤ ‖e (u k)‖ * ‖e (v k)‖ := by
    intro k
    have h1 : star (u k) ⬝ᵥ (U *ᵥ v k) = inner ℂ (e (u k)) (e (U *ᵥ v k)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [h1]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (l2_opNorm_mulVec U (e (v k))).trans
      (by simpa using mul_le_mul_of_nonneg_right hU (norm_nonneg (e (v k))))
  rw [htr, hsq, hsq]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hk k).trans ?_)
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end BathAmplitudes
