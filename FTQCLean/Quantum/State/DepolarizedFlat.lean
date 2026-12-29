/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.State.EntropyDeficit

/-!
# White noise on a flat state

Mix a normalized projector with the maximally mixed state. Both the
relative spectral bounds and the entropy deficit depend only on the
mixing parameter and the ratio of ambient dimension to rank. We allow
a signed parameter to study both directions through maximal mixing.
-/

open Finset Real InformationTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ} {a b r : ℝ}

theorem RelativeBounds.of_eigenvalues (hρ : ρ.IsHermitian)
    (h : ∀ i, Fintype.card α * hρ.eigenvalues i ∈ Set.Icc a b) : ρ.RelativeBounds a b := by
  unfold RelativeBounds
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
  constructor
  · apply (algebraMap_le_iff_le_spectrum hρ.isSelfAdjoint).mpr
    intro x hx
    obtain ⟨i, rfl⟩ := hρ.spectrum_real_eq_range_eigenvalues ▸ hx
    exact (div_le_iff₀' (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩))).mpr (h i).1
  apply (le_algebraMap_iff_spectrum_le hρ.isSelfAdjoint).mpr
  intro x hx
  obtain ⟨i, rfl⟩ := hρ.spectrum_real_eq_range_eigenvalues ▸ hx
  exact (le_div_iff₀' (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩))).mpr (h i).2

/-- The affine line from white noise to the input matrix. -/
noncomputable def whiteNoiseMix (ρ : Matrix α α ℂ) (t : ℝ) : Matrix α α ℂ :=
  ((1 - t) / Fintype.card α) • 1 + t • ρ

theorem IsHermitian.whiteNoiseMix (h : ρ.IsHermitian) (t : ℝ) :
    (ρ.whiteNoiseMix t).IsHermitian :=
  (isHermitian_one.smul (IsSelfAdjoint.all _)).add (h.smul (IsSelfAdjoint.all _))

theorem trace_whiteNoiseMix [Nonempty α] (ht : ρ.trace = 1) (t : ℝ) :
    (ρ.whiteNoiseMix t).trace = 1 := by
  rw [whiteNoiseMix, trace_add, trace_smul, trace_smul, trace_one, ht,
    Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  ring

/-- The two possible eigenvalues, scaled by dimension. -/
theorem eigenvalues_whiteNoiseMix (hρ : ρ.IsHermitian)
    (hflat : ρ * ρ = ((r / Fintype.card α : ℝ) : ℂ) • ρ) (t : ℝ) (i : α) :
    let x := Fintype.card α * (hρ.whiteNoiseMix t).eigenvalues i
    x = 1 - t ∨ x = 1 - t + r * t := by
  let d : ℝ := Fintype.card α
  have hd : 0 < d := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  let h := hρ.whiteNoiseMix t
  let v : α → ℂ := h.eigenvectorBasis i
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i)
  let y : ℝ := h.eigenvalues i - (1 - t) / d
  have hy : (t • ρ) *ᵥ v = (y : ℂ) • v := by
    have he : ρ.whiteNoiseMix t *ᵥ v = (h.eigenvalues i : ℂ) • v := by
      simpa only [v, RCLike.real_smul_eq_coe_smul (K := ℂ)] using! h.mulVec_eigenvectorBasis i
    change (((1 - t) / d) • 1 + t • ρ) *ᵥ v = _ at he
    rw [add_mulVec, Matrix.smul_mulVec, one_mulVec, ← Complex.coe_smul] at he
    rw [show (y : ℂ) = (h.eigenvalues i : ℂ) - (((1 - t) / d : ℝ) : ℂ) by
      exact Complex.ofReal_sub _ _, sub_smul]
    exact eq_sub_of_add_eq' he
  have hs : (t • ρ) * (t • ρ) = ((r / d * t : ℝ) : ℂ) • (t • ρ) := by
    dsimp only [d]
    rw [Matrix.smul_mul, Matrix.mul_smul, hflat, Complex.coe_smul, Complex.coe_smul, mul_smul,
      smul_comm t (r / (Fintype.card α : ℝ)), smul_comm t (r / (Fintype.card α : ℝ))]
  have hv' := congrArg (fun A => A *ᵥ v) hs
  rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul, hy, Matrix.smul_mulVec, hy,
    smul_smul, smul_smul] at hv'
  have he : y * y = r / d * t * y := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul] using smul_left_injective ℂ hv hv'
  change d * h.eigenvalues i = 1 - t ∨ d * h.eigenvalues i = 1 - t + r * t
  have he' : y * (y - r / d * t) = 0 := by linarith
  rcases mul_eq_zero.mp he' with hz | hz
  · exact Or.inl (by unfold y at hz; field_simp at hz; linarith)
  exact Or.inr (by unfold y at hz; field_simp at hz; linarith)

/-- Entropy deficit of a depolarized flat state. The parameter r is
the ratio of dimension to support rank. -/
noncomputable def flatDeficit (r t : ℝ) : ℝ :=
  (klFun (1 - t + r * t) + (r - 1) * klFun (1 - t)) / r

@[simp] theorem flatDeficit_one (t : ℝ) : flatDeficit 1 t = 0 := by
  simp [flatDeficit, klFun_one]

@[simp] theorem flatDeficit_zero (r : ℝ) : flatDeficit r 0 = 0 := by
  simp [flatDeficit, klFun_one]

theorem entropyDeficit_whiteNoiseMix [Nonempty α] (hρ : ρ.IsHermitian) (ht : ρ.trace = 1)
    (hr : 0 < r) (hflat : ρ * ρ = ((r / Fintype.card α : ℝ) : ℂ) • ρ) (t : ℝ) :
    entropyDeficit (ρ.whiteNoiseMix t) = flatDeficit r t := by
  let d : ℝ := Fintype.card α
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let h := hρ.whiteNoiseMix t
  let x := fun i => d * h.eigenvalues i
  have hsum : ∑ i, x i = d := by
    have he : ∑ i, h.eigenvalues i = 1 := by
      simpa using congrArg Complex.re
        (h.trace_eq_sum_eigenvalues.symm.trans (trace_whiteNoiseMix ht t))
    rw [show (∑ i, x i) = d * ∑ i, h.eigenvalues i from (mul_sum _ _ _).symm, he, mul_one]
  apply mul_left_cancel₀ hd.ne'
  rw [entropyDeficit_spectral h (trace_whiteNoiseMix ht t)]
  change ∑ i, klFun (x i) = d * flatDeficit r t
  have hx (i : α) : x i = 1 - t ∨ x i = 1 - t + r * t :=
    eigenvalues_whiteNoiseMix hρ hflat t i
  by_cases ht' : t = 0
  · have he (i : α) : x i = 1 := by simpa [ht'] using hx i
    simp [ht', he, klFun_one]
  have hi (i : α) : r * t * klFun (x i) =
      (x i - (1 - t)) * klFun (1 - t + r * t) +
        (1 - t + r * t - x i) * klFun (1 - t) := by
    rcases hx i with he | he <;> rw [he] <;> ring
  apply mul_left_cancel₀ (mul_ne_zero hr.ne' ht')
  rw [mul_sum]
  simp only [hi, sum_add_distrib, ← sum_mul, sum_sub_distrib, hsum, sum_const, card_univ,
    nsmul_eq_mul, flatDeficit]
  unfold d
  field_simp
  ring

end Matrix
