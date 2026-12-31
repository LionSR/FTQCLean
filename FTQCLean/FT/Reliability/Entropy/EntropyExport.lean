/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Assumptions.DephasingStorage

/-!
# Entropy exported by a channel

A control which receives r pure bits and discards r bits has a Kraus
family of size at most 2^r. With an arbitrary untouched reference, such
a control lowers the joint entropy by at most r log 2.
-/

open Matrix DephasingStorage
open scoped ComplexOrder Kronecker

namespace Reliability.Entropy

noncomputable section

variable {R A B E : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- Joint entropy is preserved by an isometry on the register. -/
theorem local_isometry {V : Matrix B A ℂ} (hv : Vᴴ * V = 1)
    {ρ : Matrix (R × A) (R × A) ℂ} (hρ : ρ.IsHermitian) :
    stateEntropy (idTensorMap (singleKrausMap V) ρ) = stateEntropy ρ := by
  let W := (1 : Matrix R R ℂ) ⊗ₖ V
  have hw : Wᴴ * W = 1 := by
    simp only [W, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      hv, one_mul, one_kronecker_one]
  rw [idTensorMap_singleKrausMap, stateEntropy_eq (isHermitian_mul_mul_conjTranspose W hρ),
    stateEntropy_eq hρ]
  exact vonNeumannEntropy_singleKraus_isometry W hw ρ hρ

/-- Subadditivity bounds the entropy decrease on discarding one tensor factor. -/
theorem discard {ρ : Matrix (A × E) (A × E) ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    stateEntropy ρ ≤ stateEntropy (partialTraceRight ρ) + Real.log (Fintype.card E) := by
  have hs := _root_.Entropy.subadditivity ρ hρ ht
  have hd := _root_.Entropy.vonNeumannEntropy_le_log_card hρ.partialTraceLeft
    (by rw [trace_partialTraceLeft, ht])
  rw [stateEntropy_eq hρ.isHermitian, stateEntropy_eq hρ.partialTraceRight.isHermitian]
  exact hs.trans (add_le_add_right hd _)

omit [Fintype R] [DecidableEq R] [DecidableEq A] [DecidableEq B] in
private theorem extend (K : KrausFamily A B) (ρ : Matrix (R × A) (R × A) ℂ) :
    let e := Equiv.prodAssoc R B K.Index
    partialTraceRight ((idTensorMap (singleKrausMap K.stinespring) ρ).submatrix e e) =
      idTensorMap K.map ρ := by
  intro e
  ext ⟨r, b⟩ ⟨s, c⟩
  have h := K.partialTraceRight_stinespring_conj (bipartiteBlock ρ r s)
  rw [idTensorMap_apply, ← h]
  rfl

/-- The entropy that can be removed from a register and its untouched
reference is bounded by the logarithm of the number of Kraus operators. -/
theorem export_le {K : KrausFamily A B} (hk : K.IsTP)
    {ρ : Matrix (R × A) (R × A) ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    stateEntropy ρ ≤ stateEntropy (idTensorMap K.map ρ) + Real.log (Fintype.card K.Index) := by
  classical
  let e := Equiv.prodAssoc R B K.Index
  have hv := hk.stinespring_isometry
  have hm := idTensorMapLM_isKrausCPTP (δ := R) (singleKrausMap_isKrausCPTP _ hv)
  have h := discard ((hm.map_posSemidef hρ).submatrix e)
    (by rw [trace_submatrix_equiv, hm.trace_map, ht])
  rw [stateEntropy_submatrix_equiv e (hm.map_posSemidef hρ).isHermitian,
    idTensorMapLM_apply, local_isometry hv hρ.isHermitian, extend] at h
  exact h

end

end Reliability.Entropy
