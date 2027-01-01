/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.StarDotProduct
import FTQCLean.Quantum.Channel.Capacity

/-!
# Access to a subsystem and vectors of recovery amplitudes

For a system split into a discarded and an accessible factor, a decoder
defines a linear map `T` taking a purification of the encoded state to
the traces of the composite Kraus operators. This file proves the
norm bounds on `T` and its adjoint, directly in coordinates. It does
not restrict the form of the encoding or decoding channel.
-/

open Finset Matrix
open scoped ComplexConjugate

namespace Capacity.Access

noncomputable section

variable {A B X Y K S : Type}

def bracket [Fintype X] (u v : X → ℂ) := ∑ x, u x * conj (v x)

theorem self [Fintype X] (u : X → ℂ) : bracket u u = (vecNormSq u : ℂ) := by
  simp [bracket,vecNormSq_eq_sum_norm_sq,Complex.sq_norm,Complex.mul_conj]

theorem cauchy [Fintype X] (u v : X → ℂ) :
    ‖bracket u v‖ ^ 2 ≤ vecNormSq u * vecNormSq v := by
  simpa only [bracket,vecNormSq_eq_sum_norm_sq,Complex.normSq_eq_norm_sq,Complex.norm_conj] using
    normSq_sum_mul_le u (fun x => conj (v x))

/-- The bound on a linear map also holds for its adjoint. -/
theorem adjoint_bound [Fintype X] [Fintype Y] {M : ℝ}
    (T : (X → ℂ) → Y → ℂ) (L : (Y → ℂ) → X → ℂ)
    (ha : ∀ u v, bracket u (L v) = bracket (T u) v)
    (hM : 0 ≤ M) (ht : ∀ u, vecNormSq (T u) ≤ M * vecNormSq u) (v : Y → ℂ) :
    vecNormSq (L v) ≤ M * vecNormSq v := by
  have h := (cauchy (T (L v)) v).trans
    (mul_le_mul_of_nonneg_right (ht _) (vecNormSq_nonneg v))
  rw [← ha,self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (vecNormSq_nonneg _)] at h
  rcases (vecNormSq_nonneg (L v)).eq_or_lt with h₀|hp
  · rw [← h₀]
    exact mul_nonneg hM (vecNormSq_nonneg _)
  exact le_of_mul_le_mul_left (by linarith only [h]) hp

section Columns

variable [Fintype K] [DecidableEq B] {D : KrausFamily B K}

/-- Joint orthogonality of the decoder's Kraus columns. -/
theorem columns (hd : D.IsTP) (b a : B) :
    ∑ j : D.Index × K, D.op j.1 j.2 a * conj (D.op j.1 j.2 b) =
      if b = a then 1 else 0 := by
  have h := congrFun (congrFun (KrausFamily.isTP_iff_effect_eq_one.mp hd) b) a
  rw [KrausFamily.effect,Matrix.sum_apply,Matrix.one_apply] at h
  simpa only [Fintype.sum_prod_type, Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    mul_comm] using h

/-- Restricted to any collection of distinct input columns, the stacked
Kraus matrices are an isometry. -/
theorem isometry [Fintype X] (hd : D.IsTP) (a : X → B) (ha : Function.Injective a)
    (u : X → ℂ) :
    ∑ j, ∑ i, ‖∑ x, D.op j i (a x) * u x‖ ^ 2 = ∑ x, ‖u x‖ ^ 2 := by
  classical
  let f (j : D.Index × K) (x : X) := D.op j.1 j.2 (a x) * u x
  apply Complex.ofReal_injective
  have hh : ∀ x y, (∑ j, f j x * star (f j y)) =
      if y = x then (↑(‖u x‖^2) : ℂ) else 0 := by
    intro x y
    have he (j : D.Index × K) : f j x * star (f j y) =
        D.op j.1 j.2 (a x) * conj (D.op j.1 j.2 (a y)) * (u x * conj (u y)) := by
      simp only [f, Complex.star_def,map_mul]
      ring
    simp_rw [he,← sum_mul,columns hd]
    simp only [ha.eq_iff]
    split
    · subst y
      simp [Complex.mul_conj,Complex.sq_norm]
    · simp
  have h := (sum_sum_sum_mul_star f).symm
  simp_rw [hh] at h
  simpa [f,Fintype.sum_prod_type,Complex.sq_norm] using h

end Columns

/-- Coordinates of the purified state before a subsystem is lost.
The reference is left unnormalized, so the squared norm is `|K|`. -/
def input (E : KrausFamily K X) : E.Index × X × K → ℂ :=
  fun p => E.op p.1 p.2.1 p.2.2

theorem input_energy [Fintype K] [Fintype X] [DecidableEq K]
    {E : KrausFamily K X} (he : E.IsTP) : vecNormSq (input E) = Fintype.card K := by
  simpa only [vecNormSq_eq_sum_norm_sq,input,Fintype.sum_prod_type,Complex.sq_norm,hsNormSq] using
      sum_hsNormSq_op he

variable (e : X ≃ A × B) (D : KrausFamily B K)

/-- Read the accessible part `B` and contract the decoder against the reference. -/
def apply [Fintype B] [Fintype K] (u : S × X × K → ℂ) (p : S × A × D.Index) :=
  ∑ i, ∑ b, D.op p.2.2 i b * u (p.1,e.symm (p.2.1,b),i)

/-- Lift a vector back to the full physical system and reference. -/
def pull (v : S × A × D.Index → ℂ) (p : S × X × K) :=
  ∑ j, conj (D.op j p.2.2 (e p.2.1).2) * v (p.1,(e p.2.1).1,j)

variable [Fintype K] [Fintype A] [Fintype B] [Fintype S] [Fintype X]

theorem adjoint (u : S × X × K → ℂ) (v : S × A × D.Index → ℂ) :
    bracket u (pull e D v) = bracket (apply e D u) v := by
  simp only [bracket,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  simp only [pull,apply,e.apply_symm_apply,map_sum,map_mul,starRingEnd_self_apply,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,sum_comm (f := fun j i => ∑ b, D.op j i b * _ * _)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring

variable {D} [DecidableEq B]

omit [Fintype A] [Fintype S] [Fintype X] in
private theorem single_slice (hd : D.IsTP) (u : B → K → ℂ) :
    ∑ j, ‖∑ i, ∑ b, D.op j i b * u b i‖ ^ 2 ≤
      Fintype.card K * ∑ b, ∑ i, ‖u b i‖ ^ 2 := by
  let f (j : D.Index) (i : K) := ∑ b, D.op j i b * u b i
  have hc (j : D.Index) : ‖∑ i, f j i‖ ^ 2 ≤ Fintype.card K * ∑ i, ‖f j i‖ ^ 2 := by
    simpa only [one_mul,Complex.normSq_eq_norm_sq,norm_one,one_pow,sum_const,card_univ,
      nsmul_eq_mul,mul_one] using normSq_sum_mul_le (fun _ => 1) (f j)
  refine (sum_le_sum fun j _ => hc j).trans ?_
  rw [← mul_sum,sum_comm,sum_comm (f := fun b i => ‖u b i‖ ^ 2)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
  have h := isometry hd id Function.injective_id (fun b => u b i)
  rw [← h]
  exact sum_le_sum fun j _ => single_le_sum
    (f := fun k => ‖∑ x, D.op j k (id x) * u x i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem apply_energy (hd : D.IsTP) (u : S × X × K → ℂ) :
    vecNormSq (apply e D u) ≤ Fintype.card K * vecNormSq u := by
  simp only [vecNormSq_eq_sum_norm_sq,Fintype.sum_prod_type,apply]
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← Equiv.sum_comp e.symm (fun x => ∑ i, ‖u (s,x,i)‖ ^ 2),Fintype.sum_prod_type,mul_sum]
  exact sum_le_sum fun a _ => single_slice hd (fun b i => u (s,e.symm (a,b),i))

omit [Fintype B] in
theorem pull_energy [Finite B] (hd : D.IsTP) (v : S × A × D.Index → ℂ) :
    vecNormSq (pull e D v) ≤ Fintype.card K * vecNormSq v := by
  let := Fintype.ofFinite B
  exact adjoint_bound (apply e D) (pull e D) (adjoint e D) (Nat.cast_nonneg _) (apply_energy e hd) v

/-- The unnormalized effect of the recovery test applied to the input. -/
def response (e : X ≃ A × B) (D : KrausFamily B K) (u : S × X × K → ℂ) :=
  pull e D (apply e D u)

omit [DecidableEq B] in
theorem response_score (u : S × X × K → ℂ) :
    bracket u (response e D u) = (vecNormSq (apply e D u) : ℂ) := by
  rw [response,adjoint,self]

omit [Fintype A] in
theorem response_energy [Finite A] (hd : D.IsTP) (u : S × X × K → ℂ) :
    vecNormSq (response e D u) ≤ (Fintype.card K : ℝ) ^ 2 * vecNormSq u := by
  let := Fintype.ofFinite A
  rw [sq,mul_assoc]
  exact (pull_energy e hd _).trans
    (mul_le_mul_of_nonneg_left (apply_energy e hd u) (Nat.cast_nonneg _))

end

end Capacity.Access
