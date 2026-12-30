/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.FidelitySlice

/-!
# Multiplicativity from a test on one environment

The one-site hypothesis is phrased entirely in terms of four positive
matrices. The second channel and the extent of entanglement across the
two inputs are unrestricted.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace Reliability.Bath

noncomputable section

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- A rank-one matrix reached by measuring a single environment, with
two simultaneous bounds on the cost of the measurement. -/
def Reaches (K : KrausFamily A B) (t : ℝ) : Prop :=
  ∀ (P Q₁ : Matrix A A ℂ) (R S : Matrix K.Index K.Index ℂ),
    P.PosSemidef → Q₁.PosSemidef → R.PosSemidef → S.PosSemidef →
    0 < P.trace.re → 0 < Q₁.trace.re →
    ∃ (T U : Matrix K.Index K.Index ℂ) (w : A → ℂ),
      T.PosSemidef ∧ U.PosSemidef ∧
      (∀ X, ((T - U) * env K X).trace = (t : ℂ) * (dyad w w * X).trace) ∧
      0 < (dyad w w * P).trace.re ∧ 0 < (dyad w w * Q₁).trace.re ∧
      ((T + U) * R).trace.re * P.trace.re ≤ R.trace.re * (dyad w w * P).trace.re ∧
      ((T + U) * S).trace.re * Q₁.trace.re ≤ S.trace.re * (dyad w w * Q₁).trace.re

theorem slice_trace_right [DecidableEq B] (T : Matrix A A ℂ)
    (X : Matrix (A × B) (A × B) ℂ) :
    (slice B T X).trace = (T * X.partialTraceRight).trace := by
  rw [trace_slice]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, partialTraceRight_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private def vectorSlice (w : A → ℂ) (u : A × B → ℂ) : B → ℂ :=
  fun i ↦ ∑ j, star (w j) * u (j, i)

private theorem slice_vector [DecidableEq B] (w : A → ℂ) (u v : A × B → ℂ) :
    slice B (dyad w w) (dyad u v) = dyad (vectorSlice w u) (vectorSlice w v) := by
  ext i j
  change (((dyad w w ⊗ₖ (1 : Matrix B B ℂ)) * dyad u v).partialTraceLeft) i j = _
  simp only [Matrix.mul_apply, partialTraceLeft_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, dyad, vecMulVec_apply, Pi.star_apply,
    vectorSlice, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem reach_map (K : KrausFamily A B) (L : KrausFamily C D)
    [DecidableEq L.Index] {T : Matrix K.Index K.Index ℂ} {w : A → ℂ} {t : ℝ}
    (ht : ∀ X, (T * env K X).trace = (t : ℂ) * (dyad w w * X).trace)
    (u v : A × C → ℂ) :
    slice L.Index T (env (K.prod L) (dyad u v)) =
      (t : ℂ) • env L (dyad (vectorSlice w u) (vectorSlice w v)) := by
  classical
  have he : slice L.Index T ∘ₗ env (K.prod L) =
      (t : ℂ) • ((env L) ∘ₗ slice C (dyad w w)) := by
    apply linearMap_ext_kronecker
    intro X Y
    change slice L.Index T (env (K.prod L) (X ⊗ₖ Y)) =
      (t : ℂ) • env L (slice C (dyad w w) (X ⊗ₖ Y))
    erw [env_prod, LinearMap.comp_apply, tensorMapIdLM_apply,
      idTensorMapLM_apply, tensorMapId_kronecker, idTensorMap_kronecker,
      slice_pure, ht, slice_pure,
      map_smul, mul_smul]
  rw [← slice_vector w u v]
  exact DFunLike.congr_fun he _

omit [Fintype A] in
theorem dyad_scale (u v : A → ℂ) (t : ℝ) :
    dyad ((t : ℂ) • u) v = (t : ℂ) • dyad u v := by
  ext i j
  simp [dyad, vecMulVec_apply, mul_assoc]

theorem mass_scale (u : A → ℂ) (t : ℝ) :
    mass ((t : ℂ) • u) = t ^ 2 * mass u := by
  have he : dyad u ((t : ℂ) • u) = (t : ℂ) • dyad u u := by
    ext i j
    simp [dyad, vecMulVec_apply]
    ring
  rw [mass, mass, dyad_scale, he, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  simp [Complex.mul_re]
  ring

theorem Fidelity.scaled {K : KrausFamily A B} {a : ℝ} (hk : Fidelity K a)
    {t : ℝ} {u v : A → ℂ} {P Q₁ : Matrix K.Index K.Index ℂ}
    (h : Gram P ((t : ℂ) • env K (dyad u v)) Q₁) :
    t ^ 2 * a * (mass u * mass v) ≤ P.trace.re * Q₁.trace.re := by
  rw [← map_smul, ← dyad_scale] at h
  have he := hk.gram h
  rw [mass_scale] at he
  convert he using 1
  ring

private theorem combine {x y r s c d m n a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hm : 0 < m) (hn : 0 < n)
    (h₁ : c * x ≤ r * m) (h₂ : d * y ≤ s * n) (h₃ : a * (m * n) ≤ c * d) :
    a * (x * y) ≤ r * s := by
  apply le_of_mul_le_mul_right _ (mul_pos hm hn)
  calc
    _ = a * (m * n) * (x * y) := by ring
    _ ≤ c * d * (x * y) := mul_le_mul_of_nonneg_right h₃ (mul_pos hx hy).le
    _ = c * x * (d * y) := by ring
    _ ≤ r * m * (s * n) := mul_le_mul h₁ h₂ (mul_nonneg hd hy.le)
      ((mul_nonneg hc hx.le).trans h₁)
    _ = _ := by ring

/-- A rank-one test for the first environment suffices for tensorization
with every partner, even for an entangled pair of input vectors. -/
theorem Reaches.prod {K : KrausFamily A B} {L : KrausFamily C D}
    {t a : ℝ} (hk : Reaches K t) (hl : Fidelity L a) :
    Fidelity (K.prod L) (t ^ 2 * a) := by
  classical
  refine ⟨mul_nonneg (sq_nonneg _) hl.1, ?_⟩
  intro u v J _ R S he
  rcases (mass_nonneg u).eq_or_lt with h | hu
  · rw [← h, zero_mul, mul_zero]
    exact mul_nonneg (hs_nonneg _) (hs_nonneg _)
  rcases (mass_nonneg v).eq_or_lt with h | hv
  · rw [← h, mul_zero, mul_zero]
    exact mul_nonneg (hs_nonneg _) (hs_nonneg _)
  let P : Matrix (K.Index × L.Index) (K.Index × L.Index) ℂ := R * Rᴴ
  let Q₁ : Matrix (K.Index × L.Index) (K.Index × L.Index) ℂ := S * Sᴴ
  have hp : P.PosSemidef := posSemidef_self_mul_conjTranspose _
  have hq : Q₁.PosSemidef := posSemidef_self_mul_conjTranspose _
  have hg : Gram P (env (K.prod L) (dyad u v)) Q₁ := ⟨J, inferInstance, R, S, rfl, he, rfl⟩
  obtain ⟨T, U, w, ht, hw, hmap, hx, hy, hx', hy'⟩ :=
    hk _ _ _ _ (dyad_pos u).partialTraceRight (dyad_pos v).partialTraceRight
      hp.partialTraceRight hq.partialTraceRight
      (by rw [trace_partialTraceRight]; exact hu) (by rw [trace_partialTraceRight]; exact hv)
  have he' := hg.slicePair ht hw
  erw [reach_map K L hmap u v] at he'
  have hf := hl.scaled he'
  have hvec (x : A × C → ℂ) :
      mass (vectorSlice w x) = (dyad w w * (dyad x x).partialTraceRight).trace.re := by
    rw [mass, ← slice_vector w x x, slice_trace_right]
  rw [hvec, hvec, slice_trace_right, slice_trace_right] at hf
  rw [trace_partialTraceRight, trace_partialTraceRight] at hx' hy'
  have hr : P.trace.re = hs R := by
    change (R * Rᴴ).trace.re = _
    rw [hs, trace_mul_comm R]
  have hs' : Q₁.trace.re = hs S := by
    change (S * Sᴴ).trace.re = _
    rw [hs, trace_mul_comm S]
  rw [hr] at hx'
  rw [hs'] at hy'
  exact combine hu hv ((ht.add hw).re_trace_mul_nonneg hp.partialTraceRight)
    ((ht.add hw).re_trace_mul_nonneg hq.partialTraceRight) hx hy hx' hy' hf

end

end Reliability.Bath
