/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.DecoderAverage

/-!
# Detecting a noiseless component of a channel

If a contractive linear combination of Kraus operators implements `√r I`,
the channel transmits the input perfectly with weight at least `r`.
This is a statement about arbitrary inputs, including a reference system.
-/

open Matrix Finset Capacity IndependentNoise
open scoped ComplexOrder MatrixOrder

namespace KrausFamily

variable {B : Type} [Fintype B] [DecidableEq B] {K : KrausFamily B B} {r : ℝ}

private theorem scaled_bound (hr : 0 ≤ r)
    (h : ∀ ρ, (K.map ρ).trace = (r : ℂ) * ρ.trace) : diamondNorm K.map ≤ r := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    have hz := (K.map_posSemidef PosSemidef.one).trace_eq_zero_iff.mp
      ((h _).trans (by simp))
    rw [map_apply] at hz
    simp only [Matrix.mul_one] at hz
    have ho : ∀ i, K.op i = 0 := fun i => self_mul_conjTranspose_eq_zero.mp <|
      le_antisymm ((single_le_sum (f := fun j => K.op j * (K.op j)ᴴ)
        (fun j _ => (posSemidef_self_mul_conjTranspose _).nonneg)
          (mem_univ i)).trans_eq hz) (posSemidef_self_mul_conjTranspose _).nonneg
    have he : K.map = 0 := by ext1 X; simp [map_apply, ho]
    simp [he]
  · let L := weightedSum (fun _ : Unit => r⁻¹) fun _ => K
    have he : L.map = (r⁻¹ : ℂ) • K.map := by
      simp [L, map_weightedSum (fun _ => inv_nonneg.mpr hp.le)]
    have ht : L.IsTP := isTP_iff_forall_trace_map.mpr fun ρ => by
      rw [he, LinearMap.smul_apply, trace_smul, smul_eq_mul, h,
        inv_mul_cancel_left₀ (by exact_mod_cast hp.ne' : (r : ℂ) ≠ 0)]
    have hb := diamondNorm_map_le_one ht
    rw [he, diamondNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, inv_mul_le_iff₀ hp, mul_one] at hb
    exact hb

omit [DecidableEq B] in
private theorem split_unit (c : K.Index → ℂ) (hc : ∑ i, ‖c i‖ ^ 2 = 1)
    {A : Matrix B B ℂ} (ha : ∑ i, c i • K.op i = A) :
    ∃ L : KrausFamily B B, ∀ ρ, L.map ρ = K.map ρ - A * ρ * Aᴴ := by
  refine ⟨⟨K.Index, fun i => K.op i - star (c i) • A⟩, fun ρ => ?_⟩
  have hb : ∑ i, star (c i) • (K.op i)ᴴ = Aᴴ := by
    rw [← ha, conjTranspose_sum]
    simp_rw [conjTranspose_smul]
  have hd : ∑ i, c i * star (c i) = 1 := by
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum, hc, Complex.ofReal_one]
  change ∑ i, (K.op i - star (c i) • A) * ρ * (K.op i - star (c i) • A)ᴴ = _
  simp only [conjTranspose_sub, conjTranspose_smul, star_star, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, sum_sub_distrib, ← Finset.sum_smul]
  rw [hd, one_smul]
  have h₁ : ∑ i, c i • (K.op i * ρ * Aᴴ) = A * ρ * Aᴴ := by
    simp_rw [← Matrix.smul_mul, ← Matrix.sum_mul, ha]
  have h₂ : ∑ i, star (c i) • (A * ρ * (K.op i)ᴴ) = A * ρ * Aᴴ := by
    simp_rw [← Matrix.mul_smul, ← Matrix.mul_sum, hb]
  rw [h₁, h₂, map_apply]
  abel

omit [DecidableEq B] in
/-- Project the Kraus index space along a contractive linear combination.
The remainder after subtracting its operation is completely positive. -/
theorem split_component (c : K.Index → ℂ) (hc : ∑ i, ‖c i‖ ^ 2 ≤ 1)
    {A : Matrix B B ℂ} (ha : ∑ i, c i • K.op i = A) :
    ∃ L : KrausFamily B B, ∀ ρ, L.map ρ = K.map ρ - A * ρ * Aᴴ := by
  let K' : KrausFamily B B := ⟨Option K.Index, (Option.elim · 0 K.op)⟩
  let c' : Option K.Index → ℂ := (Option.elim · (↑(Real.sqrt (1 - ∑ i, ‖c i‖ ^ 2))) c)
  have hc' : ∑ i, ‖c' i‖ ^ 2 = 1 := by
    rw [Fintype.sum_option]
    simp [c', Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt (sub_nonneg.mpr hc)]
  have ha' : ∑ i, c' i • K'.op i = A := by
    rw [Fintype.sum_option]
    simp [K', c', ha]
  obtain ⟨L, hl⟩ := split_unit (K := K') c' hc' ha'
  refine ⟨L, fun ρ => ?_⟩
  rw [hl, map_apply, Fintype.sum_option]
  simp [K', map_apply]

/-- An identity component controls the entire diamond error with no
dimension factor or square-root loss. -/
theorem IsTP.half_diamondNorm_le_of_component (hk : K.IsTP)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (c : K.Index → ℂ) (hc : ∑ i, ‖c i‖ ^ 2 ≤ 1)
    (ha : ∑ i, c i • K.op i = (Real.sqrt r : ℂ) • (1 : Matrix B B ℂ)) :
    diamondNorm (LinearMap.id - K.map) / 2 ≤ 1 - r := by
  obtain ⟨L, hl⟩ := split_component (K := K) c hc ha
  have he (ρ) : L.map ρ = K.map ρ - (r : ℂ) • ρ := by
    rw [hl, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  have ht := scaled_bound (K := L) (sub_nonneg.mpr hr') fun ρ => by
    rw [he, trace_sub, trace_map hk, trace_smul, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_one, sub_mul, one_mul]
  have hq : LinearMap.id - K.map = ((↑(1 - r) : ℂ) • LinearMap.id) - L.map := by
    apply LinearMap.ext
    intro ρ
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, he,
      Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  rw [hq]
  have h := diamondNorm_sub_le ((↑(1 - r) : ℂ) •
    (LinearMap.id : Matrix B B ℂ →ₗ[ℂ] Matrix B B ℂ)) L.map
  rw [diamondNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (sub_nonneg.mpr hr')] at h
  have hi := mul_le_of_le_one_right (sub_nonneg.mpr hr') (diamondNorm_id_le (k := B))
  linarith

end KrausFamily
