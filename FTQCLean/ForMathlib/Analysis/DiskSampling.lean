/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# From small samples in the disk to a bound at the origin

For a polynomial bounded on the unit circle, subtract its Lagrange
interpolant at interior nodes and move each resulting zero outside
the disk. The boundary norm does not change. This gives an estimate
that is independent of the degree of the original polynomial.
-/

open Polynomial Finset Metric
open scoped ComplexConjugate

namespace DiskSampling

variable {ι : Type*} {s : Finset ι} {v : ι → ℂ} {P : ℂ[X]} {B r : ℝ}

private theorem divide (hv : Set.InjOn v s) (hz : ∀ i ∈ s, P.eval (v i) = 0) :
    ∏ i ∈ s, (X - C (v i)) ∣ P := by
  induction s using Finset.cons_induction generalizing P with
  | empty => simp
  | cons i s hi ih =>
    have hin : i ∈ s.cons i hi := mem_cons_self ..
    have ha : X - C (v i) ∣ P := dvd_iff_isRoot.mpr (hz i hin)
    obtain ⟨Q,rfl⟩ := ha
    have hs : s ⊆ s.cons i hi := subset_cons ..
    rw [prod_cons]
    apply mul_dvd_mul_left
    refine ih (hv.mono hs) ?_
    intro j hj
    have he := hz j (hs hj)
    rw [eval_mul,eval_sub,eval_X,eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr fun h =>
      hi (hv (hs hj) hin h ▸ hj))

private theorem reflect_factor (a z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 - conj a * z‖ = ‖z - a‖ := by
  have he : 1 - conj a * z = conj (z - a) * z := by
    rw [map_sub,sub_mul,Complex.conj_mul',hz]
    norm_num
  rw [he,norm_mul,Complex.norm_conj,hz,mul_one]

private theorem center (P : ℂ[X]) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ B) :
    ‖P.eval 0‖ ≤ B := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1))
    P.differentiable.diffContOnCl ?_ (subset_closure (mem_ball_self zero_lt_one))
  simpa [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] using h

/-- A polynomial with interior zeros, counted once per distinct node. -/
theorem zeros (hv : Set.InjOn v s) (hz : ∀ i ∈ s, P.eval (v i) = 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ B) :
    ‖P.eval 0‖ ≤ (∏ i ∈ s, ‖v i‖) * B := by
  obtain ⟨Q,rfl⟩ := divide hv hz
  let R : ℂ[X] := (∏ i ∈ s, (1 - C (conj (v i)) * X)) * Q
  have hr : ‖R.eval 0‖ ≤ B := by
    apply center
    intro z he
    refine le_trans (le_of_eq ?_) (h z he)
    simp only [R,eval_mul,eval_prod,eval_sub,eval_one,eval_X,eval_C,norm_mul,norm_prod,
      reflect_factor _ z he]
  have hq : ‖Q.eval 0‖ ≤ B := by simpa [R,eval_prod] using hr
  simp only [eval_mul,eval_prod,eval_sub,eval_X,eval_C,zero_sub,norm_mul,norm_prod,norm_neg]
  exact mul_le_mul_of_nonneg_left hq (prod_nonneg fun _ _ => norm_nonneg _)

/-- Subtract an approximant, then use the zeros of the remainder. -/
theorem approximate {I : ℂ[X]} {D : ℝ} (hv : Set.InjOn v s)
    (he : ∀ i ∈ s, P.eval (v i) = I.eval (v i))
    (hr : ∀ i ∈ s, ‖v i‖ ≤ r) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ B)
    (hi : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖I.eval z‖ ≤ D) :
    ‖P.eval 0‖ ≤ r ^ s.card * B + 2 * D := by
  have hh : ‖(P-I).eval 0‖ ≤ (∏ i ∈ s, ‖v i‖) * (B+D) := by
    refine zeros hv (fun i he' => by rw [eval_sub,he i he',sub_self]) ?_
    intro z hz
    rw [eval_sub]
    exact (norm_sub_le _ _).trans (add_le_add (h z hz) (hi z hz.le))
  have hh' := hh.trans (mul_le_mul_of_nonneg_right (show (∏ i ∈ s, ‖v i‖) ≤ r ^ s.card by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) hr) (add_nonneg hB hD))
  have h₀ := hi 0 (by simp)
  rw [eval_sub] at hh'
  linarith only [hh',h₀,norm_le_norm_sub_add (P.eval 0) (I.eval 0),
    mul_le_of_le_one_left hD (pow_le_one₀ (n := s.card) hr₀ hr₁)]

end DiskSampling
