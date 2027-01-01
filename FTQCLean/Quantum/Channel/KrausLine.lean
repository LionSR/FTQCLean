/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Control.InstrumentChoi

/-!
# Refinements of a single-Kraus operation

The deficit of the Choi-line test is exactly the squared Hilbert–Schmidt error
after projecting each refined Kraus operator onto its target line. In particular
every Kraus operator of a single-Kraus map is proportional to the given operator.
This includes zero maps and does not require a trace-preserving outcome.
-/

open Matrix Finset
open scoped Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι]

local notation "M" => Matrix ι ι ℂ

namespace Matrix

/-- Orthogonal projection onto the matrix line through `P`, or zero when `P = 0`. -/
noncomputable def linePart (P X : M) : M := (hsPair P X / hsPair P P) • P

theorem linePart_sq (P X : M) : ‖linePart P X‖ ^ 2 = lineWeight P X := by
  by_cases hp : P = 0
  · simp [hp, linePart, lineWeight]
  have hn : 0 < ‖P‖ := norm_pos_iff.mpr hp
  rw [linePart, norm_smul, norm_div, hsPair_self, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), lineWeight]
  field_simp

theorem linePart_error (P X : M) :
    ‖X - linePart P X‖ ^ 2 + lineWeight P X = ‖X‖ ^ 2 := by
  by_cases hp : P = 0
  · simp [hp, linePart, lineWeight]
  let Y := X - linePart P X
  have hn : hsPair P P ≠ 0 := by
    rw [hsPair_self]
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hx : hsPair P Y = 0 := by
    unfold Y linePart
    rw [hsPair, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul,
      ← hsPair, ← hsPair, div_mul_cancel₀ _ hn, sub_self]
  have hxy : hsPair (linePart P X) Y = 0 := by
    rw [linePart, hsPair, conjTranspose_smul, Matrix.smul_mul, trace_smul, ← hsPair, hx, smul_zero]
  have hyx : hsPair Y (linePart P X) = 0 := by
    rw [hsPair, ← conjTranspose_conjTranspose (linePart P X), ← conjTranspose_mul,
      trace_conjTranspose, ← hsPair, hxy, star_zero]
  rw [← linePart_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← hsPair_self, ← hsPair_self, ← hsPair_self]
  change hsPair Y Y + _ = _
  conv_rhs => rw [show X = Y + linePart P X from (sub_add_cancel _ _).symm]
  rw [hsPair_add_left, hsPair_add_right, hsPair_add_right, hxy, hyx, add_zero, zero_add]

end Matrix

namespace KrausFamily

variable {K : KrausFamily ι ι} {P : Matrix ι ι ℂ}

/-- Total mass of any refinement of a single operation. -/
theorem sum_sq_norm_of_single (h : K.map = (KrausFamily.single P).map) :
    (∑ i, ‖K.op i‖ ^ 2) = ‖P‖ ^ 2 := by
  classical
  have he := congrArg (fun f : M →ₗ[ℂ] M => (f 1).trace) h
  simp only [map_single] at he
  simp only [map_apply, trace_sum, Matrix.mul_one] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← hsPair_self, hsPair, trace_mul_comm]
  change (∑ i, (K.op i * (K.op i)ᴴ).trace) = (P * Pᴴ).trace at he
  rw [← he]
  exact sum_congr rfl fun i _ => by rw [← hsPair_self, hsPair, trace_mul_comm]

/-- Refining a single-Kraus operation cannot change its operator line. -/
theorem eq_smul_of_single [Nonempty ι] (h : K.map = (KrausFamily.single P).map) (i : K.Index) :
    ∃ z : ℂ, K.op i = z • P := by
  classical
  have hs : ∑ j, lineWeight P (K.op j) = ‖P‖ ^ 2 := by
    apply (div_left_inj₀ (by positivity : (Fintype.card ι : ℝ) ≠ 0)).mp
    rw [← lineTest_map, h, lineTest_single]
  have hz : (∑ j, ‖K.op j - linePart P (K.op j)‖ ^ 2) = 0 := by
    simp_rw [eq_sub_of_add_eq (linePart_error P _)]
    rw [sum_sub_distrib, hs, sum_sq_norm_of_single h, sub_self]
  have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (mem_univ _)
  exact ⟨_, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))⟩

end KrausFamily
