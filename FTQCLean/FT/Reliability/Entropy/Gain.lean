/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.EntropyExport

/-!
# Entropy gain of a channel

The negative of the entropy gain is the conditional entropy of the
environment given the output. In particular the gain is convex even for
channels changing the dimension. The second assertion expresses the
consequence for a covariant channel and an average of two unitaries.
-/

open Matrix EntropyFresh
open scoped ComplexOrder

namespace Reliability.Entropy

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Convexity of the entropy gain, by concavity of conditional entropy. -/
theorem gain_convex {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (ht : IsKrausCPTP T)
    {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (ta : A.trace = 1)
    (hb : B.PosSemidef) (tb : B.trace = 1) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    stateEntropy (T ((1 - q) • A + q • B)) - stateEntropy ((1 - q) • A + q • B) ≤
      (1 - q) * (stateEntropy (T A) - stateEntropy A) +
        q * (stateEntropy (T B) - stateEntropy B) := by
  classical
  obtain ⟨r, F, hF, ht⟩ := ht
  let K := KrausFamily.mk (Fin r) F
  have hk : K.IsTP := ht
  let V := K.stinespring
  have hv : Vᴴ * V = 1 := hk.stinespring_isometry
  let e := Equiv.prodComm K.Index κ
  let W := fun X : Matrix ι ι ℂ ↦ (V * X * Vᴴ).submatrix e e
  have htr (X : Matrix ι ι ℂ) : (W X).trace = X.trace := by
    unfold W
    rw [trace_submatrix_equiv, trace_mul_comm, ← Matrix.mul_assoc, hv, one_mul]
  have hw (X : Matrix ι ι ℂ) (hx : X.PosSemidef) :
      condEntropy (W X) = stateEntropy X - stateEntropy (T X) := by
    have hh : partialTraceLeft (W X) = T X := by
      rw [hF]
      exact K.partialTraceRight_stinespring_conj X
    rw [condEntropy, hh]
    congr 1
    unfold W
    rw [stateEntropy_submatrix_equiv e (hx.mul_mul_conjTranspose_same V).isHermitian,
      stateEntropy_eq (hx.mul_mul_conjTranspose_same V).isHermitian, stateEntropy_eq hx.isHermitian]
    exact vonNeumannEntropy_singleKraus_isometry V hv X hx.isHermitian
  have hwa : (W A).PosSemidef := (ha.mul_mul_conjTranspose_same V).submatrix e
  have hwb : (W B).PosSemidef := (hb.mul_mul_conjTranspose_same V).submatrix e
  have h := condEntropy_mixture_ge hq hu hwa hwb ((htr A).trans ta) ((htr B).trans tb)
  have he : (1 - q) • W A + q • W B = W ((1 - q) • A + q • B) := by
    simp only [W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      submatrix_add, submatrix_smul]
    rfl
  rw [he, hw A ha, hw B hb, hw _ ((ha.smul (sub_nonneg.mpr hu)).add (hb.smul hq))] at h
  linarith

/-- Symmetry of an entropy gain implies that averaging over that symmetry
can only decrease the gain. -/
theorem gain_average {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (ht : IsKrausCPTP T)
    {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (he : ∀ X, T (U * X * Uᴴ) = V * T X * Vᴴ)
    {A : Matrix ι ι ℂ} (ha : A.PosSemidef) (ta : A.trace = 1)
    {q : ℝ} (hq : 0 ≤ q) (hw : q ≤ 1) :
    let B := (1 - q) • A + q • (U * A * Uᴴ)
    stateEntropy (T B) - stateEntropy B ≤ stateEntropy (T A) - stateEntropy A := by
  have h := gain_convex ht ha ta (ha.mul_mul_conjTranspose_same U)
    (by rw [trace_mul_comm, ← Matrix.mul_assoc, hu, one_mul, ta]) hq hw
  rw [he, stateEntropy_unitary_conj hu ha.isHermitian,
    stateEntropy_unitary_conj hv (ht.map_posSemidef ha).isHermitian] at h
  dsimp only
  linarith

end

end Reliability.Entropy
