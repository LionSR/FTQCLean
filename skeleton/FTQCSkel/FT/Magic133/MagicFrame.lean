/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lemma135.MagicCode
import FTQCLean.FT.GeneralCode.DistillationGadget

/-!
# The magic ancilla as an encoded magic state

The magic ancilla `(I ⊗ T̄_j)|Φ̄⟩` of the `T_j` gadget of Protocol 13.1 spans, with
`(I ⊗ Z̄_j T̄_j)|Φ̄⟩`, the code space of the stabilizer code `magicCode F z j` on the two blocks,
with one logical qubit and the distance of the code (`FTQCLean.FT.Lemma135.MagicCode`). This file
chooses a frame of that code in which the magic ancilla is the encoded state `T|+⟩`: the logical
`Z` is `± I ⊗ Z̄_j` and the logical `X` is `±` the Pauli operator `X̄_j` on both blocks. A
fault-tolerant preparation of `T|+⟩` in this code (Protocol 13.4) is then a fault-tolerant
preparation of the magic ancilla.

## Main statements

* `exists_magicLogicalFrame`, `exists_magicFrame`: the frame, of least weight.
* `mem_nearSpace_magicAnc_of_isFTPrep`: a fault-tolerant preparation of `T|+⟩` in that frame with
  `s ≤ t` faults is within `s` Pauli errors of the magic ancilla.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Protocol 13.1, Section 13.5 (the state `|T⟩` of Protocol 13.4).
-/

open Matrix

namespace StabProtocol.Multi

namespace Magic133

open PauliFrame PauliFrame.Ancilla ShorPrepared MagicPrep DistillGadget

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {k : ℕ} {κ : Type}

/-- Scaling a state does not enlarge the states within `s` Pauli errors of it. -/
theorem nearSpace_smul_le {Q : Type*} [Fintype Q] [DecidableEq Q] (c : ℂ) (ζ : (Q → F2) → ℂ)
    (s : ℕ) : nearSpace (c • ζ) s ≤ nearSpace ζ s := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨E, hE, rfl⟩
  rw [Matrix.mulVec_smul]
  exact Submodule.smul_mem _ c (toMatrix_mulVec_mem_nearSpace hE ζ)

-- SKEL unit=g13.mag_distill size=M route=Z̄=±Pauli of corrW, X̄=±ofSymp (pairSymp X̄_j X̄_j)
/-- **A logical frame of the code of the magic ancilla in which the magic ancilla encodes
`T|+⟩`**: for every encoded zero state of the frame, the encoder maps `T|+⟩` to a nonzero multiple
of `(I ⊗ T̄_j)|Φ̄⟩`. The logical `Z` is `± I ⊗ Z̄_j`, which exchanges the magic ancilla and
`(I ⊗ Z̄_j T̄_j)|Φ̄⟩`; the logical `X` is `±` the Pauli operator of `X̄_j` on both blocks, the
signs chosen so that the encoded `|0⟩` is the component of the magic ancilla with `x_j = 0` and
the encoded `|1⟩` the component with `x_j = 1` divided by the phase `e^{iπ/4}`. -/
theorem exists_magicLogicalFrame (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (j : Fin k) :
    ∃ L : (magicCode F z j).LogicalFrame (Fin 1), ∀ z₁ : L.ZeroState, ∃ c : ℂ, c ≠ 0 ∧
      L.encoderMatrix z₁ *ᵥ magicL = c • magicAnc F z j := by
  sorry

/-- **A frame of least weight of the code of the magic ancilla in which it encodes `T|+⟩`.** -/
theorem exists_magicFrame (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k) :
    ∃ F₁ : (magicCode F z j).Frame (Fin 1) (Fin (magicCode F z j).rank), F₁.IsMinWeight ∧
      ∀ z₁ : F₁.toLogicalFrame.ZeroState, ∃ c : ℂ, c ≠ 0 ∧
        F₁.encoderMatrix z₁ *ᵥ magicL = c • magicAnc F z j := by
  obtain ⟨L, hL⟩ := exists_magicLogicalFrame F z j
  obtain ⟨M, hM⟩ := (magicCode F z j).exists_isBasis
  obtain ⟨F₁, rfl, -, hMin⟩ := StabCode.exists_frame hM L
  exact ⟨F₁, hMin, hL⟩

/-- **A fault-tolerant preparation of `T|+⟩` in the code of the magic ancilla is close to the
magic ancilla** (Definitions 10.12 and 10.7): in a frame of least weight in which the magic
ancilla encodes `T|+⟩`, a state satisfying PPP and PCP for `T|+⟩` with `s ≤ t` faults is within
`s` Pauli errors of `(I ⊗ T̄_j)|Φ̄⟩`. -/
theorem mem_nearSpace_magicAnc_of_isFTPrep {κ₁ : Type} [Fintype κ₁] [DecidableEq κ₁]
    {F : S.Frame (Fin k) κ} {z : F.toLogicalFrame.ZeroState} {j : Fin k}
    {F₁ : (magicCode F z j).Frame (Fin 1) κ₁} {z₁ : F₁.toLogicalFrame.ZeroState}
    (hMin₁ : F₁.IsMinWeight) {t : ℕ} (hd₁ : (magicCode F z j).DistGE (2 * t + 1)) {c : ℂ}
    (hc : F₁.encoderMatrix z₁ *ᵥ magicL = c • magicAnc F z j) {ψ : (Fin 2 × ι → F2) → ℂ}
    {s : ℕ} (h : (F₁.toIdealDecoder z₁ hMin₁ hd₁).IsFTPrep magicL ψ s) (hs : s ≤ t) :
    ψ ∈ nearSpace (magicAnc F z j) s := by
  have hp := Gadget.IsPrep.mem_nearSpace hMin₁
    ((Gadget.isPrep_iff_isFTPrep F₁ z₁ hMin₁ hd₁).mpr h) hs
  rw [hc] at hp
  exact nearSpace_smul_le c _ s hp

end Magic133

end StabProtocol.Multi
