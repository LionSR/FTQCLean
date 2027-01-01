/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity.IdentityBranch

/-!
# One Kraus direction captures entanglement fidelity

For any channel on a register there is a contraction in its normalized
Kraus span with real trace equal to the dimension times the square
root of the entanglement fidelity. We keep the coefficients to recover
an exact identity component after restricting the input.
-/

open Matrix Finset Real
open scoped ComplexOrder MatrixOrder

namespace KrausFamily

variable {k m : Type} [Finite k] [Fintype m] [DecidableEq k]

/-- A normalized Kraus superposition is a contraction. -/
theorem IsTP.direction_le {K : KrausFamily k m} (hK : K.IsTP)
    (c : K.Index → ℂ) (hc : ∑ i, star (c i) * c i = 1)
    {B : Matrix m k ℂ} (hb : ∑ i, star (c i) • K.op i = B) :
    Bᴴ * B ≤ 1 := by
  let _ := Fintype.ofFinite k
  have ht : ∑ i, c i • (K.op i)ᴴ = Bᴴ := by
    simpa only [conjTranspose_sum, conjTranspose_smul, star_star] using
      congrArg Matrix.conjTranspose hb
  let L (i : K.Index) := K.op i - c i • B
  have he (i : K.Index) : (L i)ᴴ * L i =
      (K.op i)ᴴ * K.op i - (c i • (K.op i)ᴴ) * B - Bᴴ * (star (c i) • K.op i) +
        (star (c i) * c i) • (Bᴴ * B) := by
    simp only [L, conjTranspose_sub, conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul, mul_comm (c i) (star (c i))]
    abel
  have hh : ∑ i, (L i)ᴴ * L i = 1 - Bᴴ * B := by
    simp only [he, sum_add_distrib, sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum,
      ← Finset.sum_smul, ht, hb, hc, one_smul]
    rw [show (∑ i, (K.op i)ᴴ * K.op i) = 1 from isTP_iff_effect_eq_one.mp hK]
    abel
  rw [← sub_nonneg, ← hh]
  exact sum_nonneg fun i _ => (posSemidef_conjTranspose_mul_self _).nonneg

end KrausFamily

namespace Capacity

variable {k : Type} [Fintype k] [DecidableEq k] [Nonempty k] {K : KrausFamily k k}

/-- All the entanglement fidelity is captured by one operator. -/
theorem exists_trace_direction (hK : K.IsTP) (hf : 0 < entFidelity K.map) :
    ∃ (c : K.Index → ℂ) (B : Matrix k k ℂ),
      (∑ i, star (c i) * c i) = 1 ∧ (∑ i, star (c i) • K.op i) = B ∧ Bᴴ * B ≤ 1 ∧
      B.trace = ((Fintype.card k * √(entFidelity K.map) : ℝ) : ℂ) := by
  let a : ℝ := Fintype.card k * √(entFidelity K.map)
  have ha : 0 < a := by unfold a; positivity
  have he : a ^ 2 = ∑ i, Complex.normSq (K.op i).trace := by
    rw [show a = _ * _ from rfl, mul_pow, Real.sq_sqrt hf.le, entFidelity_map,
      mul_div_cancel₀ _ (by positivity)]
  let c (i : K.Index) := (K.op i).trace / (a : ℂ)
  have hc : ∑ i, star (c i) * c i = 1 := by
    have hh (i : K.Index) :
        star (c i) * c i = (Complex.normSq (K.op i).trace : ℂ) / (a : ℂ) ^ 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, show c i = _ / _ from rfl,
        map_div₀, Complex.normSq_ofReal, Complex.ofReal_div, Complex.ofReal_mul, sq]
    simp only [hh, ← sum_div, ← Complex.ofReal_sum, ← he, Complex.ofReal_pow,
      div_self (by positivity : (a : ℂ) ^ 2 ≠ 0)]
  refine ⟨c, _, hc, rfl, hK.direction_le c hc rfl, ?_⟩
  rw [trace_sum]
  simp only [trace_smul, smul_eq_mul]
  have hh (i : K.Index) : star (c i) * (K.op i).trace = star (c i) * c i * (a : ℂ) := by
    rw [mul_assoc, show c i = _ / _ from rfl, div_mul_cancel₀ _ (by positivity)]
  rw [sum_congr rfl (fun i _ => hh i), ← sum_mul, hc, one_mul]

end Capacity
