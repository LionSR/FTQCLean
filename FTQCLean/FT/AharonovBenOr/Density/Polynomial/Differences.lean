/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Diagonal

/-!
# Imaginary diagonal differences

Exchanging two unequal entries and subtracting their original
diagonal selects exactly those two entries. Moving this difference
around gives each traceless diagonal generator.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

def poles (a b : N) (z : ℂ) : Mat := Matrix.single a a z - Matrix.single b b z

theorem imaginary {z : ℂ} (h : star z = -z) : z = z.im • Complex.I := by
  have hr := congrArg Complex.re h
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hr
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    linarith
  simp [Complex.real_smul]

theorem pole_difference (h : a ≠ b) (d : N → ℂ) :
    diagonal d - (exchange a b : Mat) * diagonal d * (exchange a b : Mat)ᴴ =
      poles a b (d a - d b) := by
  ext i j
  rw [Matrix.sub_apply, exchange, permute_entry, Equiv.symm_swap]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = a
    · subst i
      simp [poles, h.symm]
    by_cases hj : i = b
    · subst i
      simp [poles, h]
    simp [poles, Equiv.swap_apply_of_ne_of_ne hi hj, Ne.symm hi, Ne.symm hj]
  have ha : ¬(a = i ∧ a = j) := fun he => hij (he.1.symm.trans he.2)
  have hb : ¬(b = i ∧ b = j) := fun he => hij (he.1.symm.trans he.2)
  simp [poles, hij, ha, hb]

theorem move_poles (e : Equiv.Perm N) (a b : N) (z : ℂ) :
    (permutation e : Mat) * poles a b z * (permutation e : Mat)ᴴ = poles (e a) (e b) z := by
  ext i j
  rw [permute_entry]
  simp only [poles, Matrix.sub_apply, Matrix.single_apply, Equiv.eq_symm_apply]

theorem differences (hp : AllPerm K) (he : AllEdges K) {F : Un} (hf : F ∈ K)
    (hm : Mixes F) (i j : N) : poles i j Complex.I ∈ lieAlgebra K := by
  by_cases hij : i = j
  · subst i
    simp [poles]
  obtain ⟨d, hd, a, b, hab⟩ := he.varies hf hm
  have h : a ≠ b := by rintro rfl; exact hab rfl
  have hv (i : N) : star (d i) = -d i := by
    have ht := congrArg (fun M : Mat => M i i) (mem_lieAlgebra_iff.mp hd).1
    simpa using ht
  let z := d a - d b
  have hz : star z = -z := by
    rw [show z = d a - d b from rfl, star_sub, hv, hv, neg_sub_neg, neg_sub]
  have hn : z.im ≠ 0 := fun h' =>
    (sub_ne_zero.mpr hab) ((imaginary hz).trans (by rw [h', zero_smul]))
  have hr : exchange a b ∈ K := hp _
  have ht := (lieAlgebra K).sub_mem hd (conj_mem_lieAlgebra (K.le_topologicalClosure hr) hd)
  rw [pole_difference h] at ht
  change poles a b z ∈ lieAlgebra K at ht
  have hw : poles a b z = z.im • poles a b Complex.I := by
    simp only [poles, smul_sub, Matrix.smul_single, ← imaginary hz]
  rw [hw] at ht
  obtain ⟨e, rfl, rfl⟩ := ordered_pair h hij
  rw [← move_poles]
  apply conj_mem_lieAlgebra (K.le_topologicalClosure (hp _))
  have hu := (lieAlgebra K).smul_mem z.im⁻¹ ht
  rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at hu

end

end FTQCLean.AharonovBenOr.PolynomialDensity
