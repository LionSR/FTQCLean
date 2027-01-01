/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Sectors
import FTQCLean.FT.Counting.FaultClusters.ClusterChannels

/-!
# Coherent CSS extraction by a moving array

The physical circuit writes the complete syndrome into fresh computational qubits. The
operator equality includes relative phases between sectors and holds on arbitrary inputs.
No independence of the checks is required. Only the entangling square is needed.
-/

open Finset Matrix ConstantOverheadCSS ExtractionSchedule

namespace AtomArray.Transport

variable {Q X Z : Type} [Fintype Q] [Fintype X] [Fintype Z]
  [DecidableEq Q] [DecidableEq X] [DecidableEq Z]
  {HX : Matrix X Q F2} {HZ : Matrix Z Q F2} {S : ℕ}
  {τX : X → Q → Fin S} {τZ : Z → Q → Fin S}
  {t u : ℕ} {F ticks : ℕ → ℕ} {params : Params}

/-- The coherent measurement isometry. Inconsistent syndromes contribute zero. -/
noncomputable def extractor (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) :
    Matrix (Wire Q X Z → F2) (Q → F2) ℂ :=
  ∑ s : X ⊕ Z → F2, initAncilla .inl (Sum.elim 0 s) *
    (Pauli.syndromeSpace (CSSCode.checkGenerators HX HZ) s).projMatrix

private theorem coherent_eq (hXZ : HX * HZᵀ = 0) (h : IsMeasuringCSS HX HZ τX τZ)
    {c : FlatCircuit (Wire Q X Z)}
    (hc : ∀ (ψ : (Wire Q X Z → F2) → ℂ) (s : Wire Q X Z → F2),
      (zeroOp c *ᵥ ψ) s = ψ (layersMap HX τX HZ τZ S s)) :
    zeroOp (hadamards (xSites Q X Z) ++ c ++ hadamards (xSites Q X Z)) * initAncilla .inl 0 =
      extractor HX HZ := by
  let M := CSSCode.checkGenerators HX HZ
  have gen := CSSCode.ofCheck_isGeneratedBy HX HZ hXZ
  have hsum := ClusterChannels.sum_projMatrix_syndromeSpace gen.isHermitian gen.commute
  let U := zeroOp (hadamards (xSites Q X Z) ++ c ++ hadamards (xSites Q X Z))
  change U * initAncilla .inl 0 = _
  rw [← Matrix.mul_one (U * _), ← hsum, Matrix.mul_sum, extractor]
  refine sum_congr rfl fun s _ ↦ ?_
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun ψ ↦ ?_
  let φ := (Pauli.syndromeSpace M s).projMatrix *ᵥ ψ
  have hφ : φ ∈ Pauli.syndromeSpace M s := Submodule.projMatrix_mulVec_mem _ _
  have hall : zeroOp c *ᵥ prepare φ = prepare φ ∘ layersMap HX τX HZ τZ S :=
    funext (hc _)
  simp only [U, mulVecLin_apply, zeroOp_append, ← mulVec_mulVec]
  rw [xSites_prepare, hall, sector_layers h hφ, mulVec_mulVec,
    zeroOp_hadamards_mul_self xSites_nodup, Matrix.one_mulVec]

/-- **Coherent CSS extraction.** The schedule implements the measurement isometry
including coherent superpositions of distinct syndromes. -/
theorem GridSpec.coherent (h : GridSpec params t u F ticks) {W : Finset Point}
    (hW : square 0 (3 * 2 ^ (t + 1)) ⊆ W)
    (p : Wire Q X Z ↪ Slot (t + 1)) (hN : Fintype.card (Wire Q X Z) ≤ 4 ^ t)
    (hXZ : HX * HZᵀ = 0) (hm : IsMeasuringCSS HX HZ τX τZ) :
    ∃ c : FlatCircuit (Wire Q X Z),
      Implements params u F W (centre p) (centre p) c
        (S * (48 * (t + 1) + 5) + 2) (S * layerTime params t ticks + 2 * params.tRaman) ∧
      c.numMeas = 0 ∧ zeroOp c * initAncilla .inl 0 = extractor HX HZ := by
  obtain ⟨c, hc, h0, hop⟩ := h.layers hW p hN hm.proper S
  have hh := Implements.hadamards (params := params) (u := u) (F := F)
    (fun i ↦ hW (centre_mem p i)) xSites_nodup
  refine ⟨_, ((hh.append hc).append hh).mono (by omega) (by omega), ?_,
    coherent_eq hXZ hm hop⟩
  simp [FlatCircuit.numMeas_append, numMeas_hadamards, h0]

end AtomArray.Transport
