/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.RealThreshold

/-!
# Sources of patch states, and one-patch Hadamard gadgets

The resets to `|T⟩` and `|Y⟩` of Section 17.3.5 consume a state delivered by a factory: the
patch of the logical qubit is read out destructively, and replaced by the delivered patch. This
file isolates what a factory must deliver.

* `patchState m v`: the encoded state `v₀ |0̄⟩ + v₁ |1̄⟩` of one patch of `surfaceCode m`.
* `PatchSource m v p β`: fault slots and records; for every set of faulty slots a family of
  code states of total squared norm one (a complete instrument with no input); outside a
  failure event witnessed with weight `β` the delivered state is a multiple of `patchState m v`.
* `PatchSource.toGadget`: the reset of the logical qubit `x` to `s.vec` from a source of
  `s.vec`: the destructive `Z` readout of the patch of `x` (with flips of the readout bits and
  the minimum-weight decoder of `readProblem`), then the delivered state on that patch. It is a
  `Gadget` of the register with weight the readout bound plus `β`.
* `PatchHad m p β`: a complete one-patch instrument acting on code states, outside a witnessed
  failure event, as a multiple of the logical Hadamard; `PatchHad.toGadget` lifts it to the
  gadget of `had x` on the register.

Nothing here constructs a source: a source with no slot and an exact delivered state satisfies
the definition, so the content of the later files is in the specific sources they define
(growth in `SrcLeaf`, distillation in `SrcNode` and `SrcFactory`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.4 (Hadamard) and 17.3.5 (magic states for the surface code).
-/

open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam SurfaceUniversal

/-- The encoded state `v₀ |0̄⟩ + v₁ |1̄⟩` of one patch of `surfaceCode m`. -/
noncomputable def patchState (m : ℕ) (v : F2 → ℂ) : (SurfaceQubit m → F2) → ℂ :=
  ∑ a, v a • (surfaceLogicalBlock m).ket a

/-- Encoded states of a patch are code states. -/
theorem patchState_mem (m : ℕ) (v : F2 → ℂ) :
    patchState m v ∈ (surfaceCode m).toStabCode.codeSpace :=
  Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ ((surfaceLogicalBlock m).ket_mem_codeSpace a)

/-- The one-qubit Hadamard matrix `(1/√2) (-1)^{ab}`. -/
noncomputable def hadamard1 : Matrix F2 F2 ℂ :=
  Matrix.of fun a b => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (a.val * b.val)

/-- **A source of the patch state `v̄`** of `surfaceCode m` under faults of strength `p`, with
failure weight `β`: for every set `F` of faulty slots the delivered code states over the
records have total squared norm one; outside the failure event the delivered state is a multiple
of `patchState m v`. -/
structure PatchSource (m : ℕ) (v : F2 → ℂ) (p β : ℝ) where
  /-- The fault slots of the source. -/
  Slot : Type
  /-- The records of the source. -/
  Rec : Type
  /-- The slots are finitely many. -/
  [fintypeSlot : Fintype Slot]
  /-- Equality of slots is decidable. -/
  [decEqSlot : DecidableEq Slot]
  /-- The records are finitely many. -/
  [fintypeRec : Fintype Rec]
  /-- Equality of records is decidable. -/
  [decEqRec : DecidableEq Rec]
  /-- The state delivered when the slots of `F` are faulty and the record is `r`. -/
  out : Finset Slot → Rec → (SurfaceQubit m → F2) → ℂ
  /-- For every fault set the delivered states have total squared norm one. -/
  complete : ∀ F : Finset Slot, ∑ r, vecNormSq (out F r) = 1
  /-- The delivered states are code states. -/
  mem : ∀ F r, out F r ∈ (surfaceCode m).toStabCode.codeSpace
  /-- The failure event. -/
  fails : Finset Slot × Rec → Prop
  /-- The failure event is witnessed by sets of faulty slots of weight at most `β`. -/
  witnessed : Witnessed (fun θ : Finset Slot × Rec => θ.1) (fun _ => p) Finset.univ fails β
  /-- Unless the source fails, it delivers a multiple of the encoded `v`. -/
  law : ∀ F r, ¬ fails (F, r) → ∃ c : ℂ, out F r = c • patchState m v

attribute [instance] PatchSource.fintypeSlot PatchSource.decEqSlot PatchSource.fintypeRec
  PatchSource.decEqRec

namespace PatchSource

variable {m : ℕ} {v : F2 → ℂ} {p β : ℝ}

/-- A source with a larger failure weight. -/
def weaken (S : PatchSource m v p β) {β' : ℝ} (h : β ≤ β') : PatchSource m v p β' where
  Slot := S.Slot
  Rec := S.Rec
  out := S.out
  complete := S.complete
  mem := S.mem
  fails := S.fails
  witnessed := S.witnessed.mono subset_rfl (fun _ hω => hω) h
  law := S.law

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The slots of the reset from a source: flips of the readout bits of the patch, and the
slots of the source. -/
abbrev ResetSlot (S : PatchSource m v p β) : Type := SurfaceQubit m ⊕ S.Slot

/-- The records of the reset from a source: the readout word of the patch and a record of the
source. -/
abbrev ResetRec (S : PatchSource m v p β) : Type := (SurfaceQubit m → F2) × S.Rec

/-- The readout flips among a set of faulty slots of the reset. -/
def readFlips (S : PatchSource m v p β) (F : Finset S.ResetSlot) : Finset (SurfaceQubit m) :=
  univ.filter fun q => Sum.inl q ∈ F

/-- The faulty slots of the source among a set of faulty slots of the reset. -/
def srcSlots (S : PatchSource m v p β) (F : Finset S.ResetSlot) : Finset S.Slot :=
  univ.filter fun s => Sum.inr s ∈ F

/-- **The operator of the reset of `x` from a source**: on the patch of `x`, the readout
flips `X^e`, the projection on the readout word `y`, and the delivered state. -/
noncomputable def resetOp (S : PatchSource m v p β) (x : κ) (F : Finset S.ResetSlot)
    (r : S.ResetRec) : Matrix (SurfReg (nPatch κ) m) (SurfReg (nPatch κ) m) ℂ :=
  onPatch (dataPatch x) (vecMulVec (S.out (S.srcSlots F) r.2) (Pi.single r.1 1) *
    Pauli.toMatrix (Pauli.ofX (F2.indicator (S.readFlips F))))

/-- The recorded bit of the reset: the logical outcome decoded from the readout word. -/
noncomputable def resetBit (S : PatchSource m v p β) (r : S.ResetRec) : F2 :=
  readOutcome (readProblem m).minWeightDecoder r.1

/-- The failure event of the reset: the readout decoder fails on the flips, or the source
fails. -/
def resetFails (S : PatchSource m v p β) (θ : Finset S.ResetSlot × S.ResetRec) : Prop :=
  (readProblem m).L *ᵥ (F2.indicator (S.readFlips θ.1) +
      (readProblem m).minWeightDecoder.decode
        ((readProblem m).H *ᵥ F2.indicator (S.readFlips θ.1))) ≠ 0 ∨
    S.fails (S.srcSlots θ.1, θ.2.2)

-- SKEL unit=g17.src_source size=M route=slice at the patch; readout words sum; S.complete
omit [DecidableEq κ] in
/-- **The reset from a source is complete**: for every fault set its operators over the
records form a complete Kraus family on the register. -/
theorem resetOp_complete (S : PatchSource m v p β) (x : κ) (F : Finset S.ResetSlot)
    (Ψ : SurfReg (nPatch κ) m → ℂ) :
    ∑ r, vecNormSq (S.resetOp x F r *ᵥ Ψ) = vecNormSq Ψ := by
  sorry

-- SKEL unit=g17.src_source size=M route=read_apply on the patch, then onPatch_mul_regMat
/-- **The law of the reset from a source**: unless the reset fails, it acts on encoded states as
a multiple of the encoded reset of `x` to `s.vec` with the decoded outcome. -/
theorem resetOp_law (s : PrepState) (S : PatchSource m s.vec p β) (x : κ)
    (F : Finset S.ResetSlot) (r : S.ResetRec) (h : ¬ S.resetFails (F, r)) :
    ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ, S.resetOp x F r *ᵥ regEnc m φ =
      c • regEnc m ((LInstr.prep x s).kraus (S.resetBit r) *ᵥ φ) := by
  sorry

-- SKEL unit=g17.src_source size=S route=witnessed_decoder (inl), S.witnessed (inr), or
/-- **The failure of the reset from a source is witnessed** with the readout bound plus the
weight of the source. -/
theorem resetFails_witnessed (S : PatchSource m v p β) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 6 * Real.sqrt p < 1) :
    Witnessed (fun θ : Finset S.ResetSlot × S.ResetRec => θ.1) (fun _ => p) Finset.univ
      S.resetFails (clusterBound (Fintype.card (SurfaceQubit m)) 6 (m + 1) p + β) := by
  sorry

/-- **The gadget of the reset of `x` to `s.vec` from a source of `s.vec`**: the destructive
readout of the patch of `x`, then the delivered state. -/
noncomputable def toGadget (s : PrepState) (S : PatchSource m s.vec p β) (x : κ) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 6 * Real.sqrt p < 1) :
    Gadget (regEnc m) (LInstr.prep x s).kraus p
      (clusterBound (Fintype.card (SurfaceQubit m)) 6 (m + 1) p + β) where
  Slot := S.ResetSlot
  Rec := S.ResetRec
  bit := S.resetBit
  op := S.resetOp x
  complete := S.resetOp_complete x
  fails := S.resetFails
  witnessed := S.resetFails_witnessed hp hr
  law F r h := S.resetOp_law s x F r h

end PatchSource

/-- **A one-patch Hadamard gadget** of `surfaceCode m` under faults of strength `p` with failure
weight `β`: for every fault set a complete Kraus family on the patch, acting on code states,
unless it fails, as a multiple of the logical Hadamard. Section 17.3.4 builds it as the
transversal Hadamard followed by the rotation of the patch. -/
structure PatchHad (m : ℕ) (p β : ℝ) where
  /-- The fault slots. -/
  Slot : Type
  /-- The records. -/
  Rec : Type
  /-- The slots are finitely many. -/
  [fintypeSlot : Fintype Slot]
  /-- Equality of slots is decidable. -/
  [decEqSlot : DecidableEq Slot]
  /-- The records are finitely many. -/
  [fintypeRec : Fintype Rec]
  /-- Equality of records is decidable. -/
  [decEqRec : DecidableEq Rec]
  /-- The operator on the patch for the faulty slots `F` and the record `r`. -/
  op : Finset Slot → Rec → Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ
  /-- For every fault set the operators are a complete Kraus family on the patch. -/
  complete : ∀ (F : Finset Slot) (ψ : (SurfaceQubit m → F2) → ℂ),
    ∑ r, vecNormSq (op F r *ᵥ ψ) = vecNormSq ψ
  /-- The failure event. -/
  fails : Finset Slot × Rec → Prop
  /-- The failure event is witnessed by sets of faulty slots of weight at most `β`. -/
  witnessed : Witnessed (fun θ : Finset Slot × Rec => θ.1) (fun _ => p) Finset.univ fails β
  /-- Unless it fails, the gadget acts on encoded states as a multiple of the logical
  Hadamard. -/
  law : ∀ F r, ¬ fails (F, r) →
    ∃ c : ℂ, ∀ w : F2 → ℂ, op F r *ᵥ patchState m w = c • patchState m (hadamard1 *ᵥ w)

attribute [instance] PatchHad.fintypeSlot PatchHad.decEqSlot PatchHad.fintypeRec
  PatchHad.decEqRec

namespace PatchHad

variable {m : ℕ} {p β : ℝ} {κ : Type} [Fintype κ] [DecidableEq κ]

-- SKEL unit=g17.src_source size=S route=slice at the patch, as PatchGadget.lift_complete
omit [DecidableEq κ] in
/-- The operators of a one-patch gadget placed on the patch of `x` are complete on the
register. -/
theorem onPatch_complete (H : PatchHad m p β) (x : κ) (F : Finset H.Slot)
    (Ψ : SurfReg (nPatch κ) m → ℂ) :
    ∑ r, vecNormSq (onPatch (dataPatch x) (H.op F r) *ᵥ Ψ) = vecNormSq Ψ := by
  sorry

-- SKEL unit=g17.src_source size=M route=onPatch on the factor x of regBasis; hadamard1 at x
/-- Unless it fails, a one-patch Hadamard gadget placed on the patch of `x` acts on encoded
states as a multiple of the encoded `had x`. -/
theorem onPatch_law (H : PatchHad m p β) (x : κ) (F : Finset H.Slot) (r : H.Rec)
    (h : ¬ H.fails (F, r)) :
    ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ, onPatch (dataPatch x) (H.op F r) *ᵥ regEnc m φ =
      c • regEnc m ((LInstr.had x).kraus 0 *ᵥ φ) := by
  sorry

/-- **The gadget of `had x` from a one-patch Hadamard gadget**, placed on the patch of `x`;
its records all carry the bit `0`. -/
noncomputable def toGadget (H : PatchHad m p β) (x : κ) :
    Gadget (regEnc m) (LInstr.had x).kraus p β where
  Slot := H.Slot
  Rec := H.Rec
  bit _ := 0
  op F r := onPatch (dataPatch x) (H.op F r)
  complete := H.onPatch_complete x
  fails := H.fails
  witnessed := H.witnessed
  law F r h := H.onPatch_law x F r h

end PatchHad

end SurfaceComputation
