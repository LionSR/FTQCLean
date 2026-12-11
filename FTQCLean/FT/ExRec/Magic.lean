/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Simulation

/-!
# The extended rectangle of a `T` gate by magic-state injection

This file defines the extended rectangle of a logical `T` gate of a fault-tolerant protocol of
Theorem 13.3 (`PauliFrame.FTProtocol`), implemented by magic-state injection (Protocol 13.1,
gate teleportation, with the magic state `(I ⊗ T̄)|Φ̄⟩` as ancilla): a leading EC gadget, the
consumption of a verified magic ancilla through a transversal Bell measurement, the decoding of
the Bell record, the Clifford correction `T̄ P̄ T̄†` chosen by the decoded Bell outcome `P` (one of
the Clifford gadgets of the protocol), and a trailing EC gadget.
It proves that a good `T` exRec is correct (Theorem 14.1 for the `T` location). The magic ancilla
is the one the protocol prepares (a verified preparation with PPP and PCP); magic-state
distillation (Protocols 13.2–13.4) is not modelled.

## The model

A non-Clifford gate does not map Pauli frames to Pauli frames, so correctness of the `T` exRec is
stated, as for `PauliFrame.magicTeleport`, in two parts:

* **The frame part.** The magic ancilla is described in the `T̄`-conjugated frame, in which it has
  the frame description of the encoded Bell pair (Lemma 13.5). For a good branch (at most `t`
  faults in the leading EC, the ancilla preparation, the Bell measurement, the correction gadget
  actually applied, and the trailing EC):
  - the Clifford correction applied by the gadget is the correction for the *ideal* logical Bell
    outcome `ρ₀ + l + ℓ₁` of the decoded input `l` (ideal decoder after the leading EC) and of the
    decoded ancilla `ℓ₁`: the classical control is never wrong on a good exRec;
  - the ideal decoder after the exRec returns the action of that Clifford correction on the
    decoded output block of the ancilla (logical frame `ℓ₂ ≡ ℓ₁`).
* **The logical identity.** The exact identity of Protocol 13.1 in Hilbert space
  (`HierarchyTeleportation.gate_teleportation`): after the Bell outcome `P`, the correction
  `T̄ P̄ T̄†` turns the teleported state into `T̄ |ψ⟩` for every logical state `ψ`.

The fault count of the exRec involves the Clifford gadget that is actually applied, which is
chosen by the measured Bell record: a branch is good when the gadgets it actually runs have at
most `t` faults.

## Main definitions

* `PauliFrame.FTProtocol.tCorr`: the Clifford correction `T̄ P̄ T̄†` for the logical Bell outcome
  with frame `a`.
* `PauliFrame.FTProtocol.TExRecBranch`: a branch of the `T` exRec.
* `PauliFrame.FTProtocol.tRecord`, `tDecoded`, `tApplied`, `tOut`, `tFaults`: the Bell record, the
  decoded Bell record, the applied correction, the output frame and the faults of the `T` exRec.

## Main statements

* `PauliFrame.FTProtocol.tExRec_correct` (**Theorem 14.1 for `T` exRecs**, frame part): a good
  `T` exRec applies the correction of the ideal logical Bell outcome, and its output decodes to
  the action of that correction on the decoded ancilla.
* `PauliFrame.FTProtocol.tCorr_teleport` (logical identity of Protocol 13.1): the correction
  `tCorr j a` after the Bell outcome `a` gives `T̄ |ψ⟩`.
* `PauliFrame.FTProtocol.tExRec_correct_logical`: both together, for every logical state.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Protocol 13.1, Lemma 13.5, Theorem 13.3 (the `T` gadget), Definitions 14.2,
14.4, 14.5 and Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker

namespace PauliFrame

namespace FTProtocol

variable {ι lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} {L : S.LogicalFrame lam} {t : ℕ}

/-- **The Clifford correction of `T` injection** on the logical qubit `j` for the logical Bell
outcome with symplectic vector `a` (Protocol 13.1): `T̄ P̄ T̄†` for the Pauli `P` of `a`, a Clifford
gate since `T ∈ C_3`. -/
noncomputable def tCorr (j : lam) (a : Symp lam F2) : Clifford lam :=
  ⟨HierarchyTeleportation.teleportCorr (tUnitary j) (GenPauli.ofSymp a),
    HierarchyTeleportation.teleportCorr_mem_clifford (Clifford.tGate_mem_hierarchy_three j) _⟩

/-- **The logical identity of `T` injection** (Protocol 13.1, `HierarchyTeleportation`): after the
Bell outcome `a` of the teleportation of `|ψ⟩` through `(I ⊗ T)|Φ⟩`, the correction `tCorr j a`
gives `T |ψ⟩`. -/
theorem tCorr_teleport (j : lam) (a : Symp lam F2) (ψ : (lam → F2) → ℂ) :
    ((tCorr j a : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ
        HierarchyTeleportation.bellProj
          (HierarchyTeleportation.bellVec (Pauli.toMatrix (GenPauli.ofSymp a : Pauli lam)))
          (HierarchyTeleportation.joint ψ
            (((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Clifford.tGate j) *ᵥ
              HierarchyTeleportation.bellPair)) =
      Clifford.tGate j *ᵥ ψ := by
  change ((HierarchyTeleportation.teleportCorr (tUnitary j) (GenPauli.ofSymp a) :
    Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ _ = _
  rw [HierarchyTeleportation.coe_teleportCorr]
  exact HierarchyTeleportation.gate_teleportation (tUnitary j).property
    (Pauli.toMatrix_mem_unitaryGroup _) ψ

variable (Pr : FTProtocol S L t)

/-- A branch of the `T` exRec of a fault-tolerant protocol: the branches of the leading EC, of the
magic-state preparation and of the correction gadget, the faults of the transversal Bell
measurement, the ideal Bell record `ρ₀ ∈ N(S)`, and the branch of the trailing EC. -/
structure TExRecBranch (Pr : FTProtocol S L t) where
  /-- The branch of the leading EC. -/
  lead : Pr.Φe
  /-- The branch of the magic-state preparation. -/
  anc : Pr.Φμ
  /-- The faults of the transversal Bell measurement. -/
  bell : BellFaults ι
  /-- The ideal Bell record. -/
  ρ₀ : Symp.dual S.hat
  /-- The branch of the Clifford correction gadget. -/
  corr : Pr.Φc
  /-- The branch of the trailing EC. -/
  trail : Pr.Φe

variable {Pr}

/-- The Bell record of the `T` exRec on the logical qubit `j`, for the input frame `e`: the ideal
record and the Bell record of the data after the leading EC and the first block of the magic
ancilla. -/
def tRecord (j : lam) (e : Symp ι F2) (φ : Pr.TExRecBranch) : Symp ι F2 :=
  (φ.ρ₀ : Symp ι F2) + bellRecord (Pr.ec.out e φ.lead) ((Pr.magic j).out φ.anc).1 φ.bell

/-- The decoded Bell record, with the protocol's decoder of the transversal Bell measurement. -/
def tDecoded (j : lam) (e : Symp ι F2) (φ : Pr.TExRecBranch) : Symp ι F2 :=
  tRecord j e φ + Pr.bellDecoder (syn Subtype.val (tRecord j e φ))

/-- The Clifford correction applied by the `T` exRec: the correction of the logical Bell outcome
read from the decoded record. -/
noncomputable def tApplied (j : lam) (e : Symp ι F2) (φ : Pr.TExRecBranch) : Clifford lam :=
  tCorr j (logCoords L (tDecoded j e φ))

/-- **The output frame of the `T` exRec** (in the `T̄`-conjugated frame of the ancilla): the second
block of the magic ancilla after the applied Clifford correction gadget and the trailing EC. -/
noncomputable def tOut (j : lam) (e : Symp ι F2) (φ : Pr.TExRecBranch) : Symp ι F2 :=
  Pr.ec.out ((Pr.clifford (tApplied j e φ)).out ((Pr.magic j).out φ.anc).2 φ.corr) φ.trail

/-- The faults of the `T` exRec: those of the leading EC, of the magic-state preparation, of the
transversal Bell measurement, of the Clifford correction gadget actually applied and of the
trailing EC. A branch is *good* (Definition 14.4) when it has at most `t` of them. -/
noncomputable def tFaults (j : lam) (e : Symp ι F2) (φ : Pr.TExRecBranch) : ℕ :=
  Pr.ec.faults φ.lead + (Pr.magic j).faults φ.anc + φ.bell.count +
    (Pr.clifford (tApplied j e φ)).faults φ.corr + Pr.ec.faults φ.trail

/-- **Theorem 14.1 for `T` exRecs, the frame part.** Let `Pr` be a fault-tolerant protocol of a
code of distance at least `2 t + 1`, and let a branch of the `T` exRec on the logical qubit `j`
have at most `t` faults for the input frame `e`. Let `l` be the logical frame of the input after
the leading EC (ideal decoder). Then there are logical frames `ℓ₁ ≡ ℓ₂` of the two blocks of the
magic ancilla such that

* the Clifford correction applied is the one for the ideal logical Bell outcome `ρ₀ + l + ℓ₁`;
* the ideal decoder after the exRec returns the action of that correction on `ℓ₂`. -/
theorem tExRec_correct (hd : S.DistGE (2 * t + 1)) (j : lam) (e : Symp ι F2)
    (φ : Pr.TExRecBranch) (hgood : tFaults j e φ ≤ t) :
    ∃ ℓ₁ ℓ₂ : Symp ι F2, ℓ₁ ∈ Symp.dual S.hat ∧ ℓ₁ + ℓ₂ ∈ S.hat ∧
      tApplied j e φ = tCorr j (logCoords L ((φ.ρ₀ : Symp ι F2) +
        vDec S.hat (Pr.ec.out e φ.lead) + ℓ₁)) ∧
      vDec S.hat (tOut j e φ) + cliffordAction L (tApplied j e φ) ℓ₂ ∈ S.hat := by
  have hD : DecoderSpec (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
      S.hat t :=
    ⟨S.hat_le_dual, span_range_subtype_val _, StabCode.distGE_iff_frame.1 hd,
      isSympDecoder_minWeightSympDecoder _ t⟩
  unfold tFaults at hgood
  obtain ⟨l, hl, hdec, hlD⟩ := hD.exists_lead Pr.ec_ftec e φ.lead (by omega)
  obtain ⟨ℓ₁, ℓ₂, h₁, h₁₂, hrec, -, hout⟩ := Pr.magic_injection hd j (tApplied j e φ) hl hdec
    φ.anc φ.bell φ.ρ₀ φ.corr (by omega)
  have hℓ₂ : ℓ₂ ∈ Symp.dual S.hat := by
    have : ℓ₂ = ℓ₁ + (ℓ₁ + ℓ₂) := by f2_abel
    rw [this]
    exact (Symp.dual S.hat).add_mem h₁ (S.hat_le_dual h₁₂)
  have hwℓ := (isFrameAction_cliffordAction L (tApplied j e φ)).map_dual ℓ₂ hℓ₂
  have htr := Pr.ec_ftec.decodes hD.iso hD.dist hwℓ hout (φ := φ.trail) (by omega)
  have hfin := hD.idealDec_add_mem (by omega) hwℓ htr
  have hrec' : tDecoded j e φ + ((φ.ρ₀ : Symp ι F2) + l + ℓ₁) ∈ S.hat := hrec
  have hlD' : vDec S.hat (Pr.ec.out e φ.lead) + l ∈ S.hat := hlD
  have hcoords : logCoords L (tDecoded j e φ) =
      logCoords L ((φ.ρ₀ : Symp ι F2) + vDec S.hat (Pr.ec.out e φ.lead) + ℓ₁) := by
    have : tDecoded j e φ = (tDecoded j e φ + ((φ.ρ₀ : Symp ι F2) + l + ℓ₁)) +
        ((φ.ρ₀ : Symp ι F2) + vDec S.hat (Pr.ec.out e φ.lead) + ℓ₁) +
        (vDec S.hat (Pr.ec.out e φ.lead) + l) := by f2_abel
    rw [this, map_add, map_add, logCoords_eq_zero L hrec', logCoords_eq_zero L hlD', zero_add,
      add_zero]
  refine ⟨ℓ₁, ℓ₂, h₁, h₁₂, ?_, hfin⟩
  rw [tApplied, hcoords]

/-- **Theorem 14.1 for `T` exRecs.** A good `T` exRec is correct: the applied correction is the
one of the ideal logical Bell outcome `a = ρ₀ + l + ℓ₁` of the decoded input and ancilla, the
output decodes to the action of that correction on the decoded ancilla, and that correction,
applied after the Bell outcome `a`, turns the teleported logical state `ψ` into `T̄ |ψ⟩`
(Protocol 13.1). -/
theorem tExRec_correct_logical (hd : S.DistGE (2 * t + 1)) (j : lam) (e : Symp ι F2)
    (φ : Pr.TExRecBranch) (hgood : tFaults j e φ ≤ t) :
    ∃ (ℓ₁ ℓ₂ : Symp ι F2) (a : Symp lam F2), ℓ₁ ∈ Symp.dual S.hat ∧ ℓ₁ + ℓ₂ ∈ S.hat ∧
      a = logCoords L ((φ.ρ₀ : Symp ι F2) + vDec S.hat (Pr.ec.out e φ.lead) + ℓ₁) ∧
      tApplied j e φ = tCorr j a ∧
      vDec S.hat (tOut j e φ) + cliffordAction L (tApplied j e φ) ℓ₂ ∈ S.hat ∧
      ∀ ψ : (lam → F2) → ℂ,
        ((tApplied j e φ : Matrix.unitaryGroup (lam → F2) ℂ) :
            Matrix (lam → F2) (lam → F2) ℂ) *ᵥ
          HierarchyTeleportation.bellProj
            (HierarchyTeleportation.bellVec (Pauli.toMatrix (GenPauli.ofSymp a : Pauli lam)))
            (HierarchyTeleportation.joint ψ
              (((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Clifford.tGate j) *ᵥ
                HierarchyTeleportation.bellPair)) =
          Clifford.tGate j *ᵥ ψ := by
  obtain ⟨ℓ₁, ℓ₂, h₁, h₁₂, happ, hout⟩ := tExRec_correct hd j e φ hgood
  refine ⟨ℓ₁, ℓ₂, _, h₁, h₁₂, rfl, happ, hout, fun ψ => ?_⟩
  rw [happ]
  exact tCorr_teleport j _ ψ

end FTProtocol

end PauliFrame
