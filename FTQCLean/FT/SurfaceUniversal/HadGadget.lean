/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.HadAncilla
import FTQCLean.FT.SurfaceUniversal.HadLogic

/-!
# The gadget of the logical Hadamard from the run of its program

Given gadgets `G t` for the steps of `hadProg x` on the register read through `ancEnc` (the spare
`|0̄⟩` patch as the ancilla), the run of the program followed by the Pauli frame `hadFrame` on
the patch of `x` is a gadget of the logical Hadamard on `x` for the encoding `regEnc`:

* its slots are those of the run, its records the records of the eight steps, its bit `0`;
* `HadRun.op_complete`: it is a complete Kraus family (the frame is unitary on one patch);
* it fails when some step fails, with weight `16 β` (`Run.witnessed_exists_not_good`);
* `HadRun.op_law`: unless it fails, it acts on `regEnc m φ` as a multiple of
  `regEnc m (H_x φ)` (`ancEnc_tens`, `Run.A_law`, `hadFrame_spec`).

The Pauli frame is applied as a noiseless Pauli operator on the patch, as the frames of the
library are (the restriction of `HadThreshold`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.4.
-/

open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery LogicalCompile

section HadRun

variable {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ} {p β : ℝ} (x : κ)
  (G : ∀ y : Fin (hadProg x).length × Bool,
    Gadget (ancEnc m) (stepInstr (hadProg x) y).kraus p β)

/-- The records of the run of the Hadamard program: a record of every step. -/
abbrev HadRun.Rec : Type := Fin (hadProg x).length → RunRec G

/-- The coordinates of the run for the faulty locations `F` and a record. -/
def HadRun.coords (F : Finset (RunLoc G)) (r : HadRun.Rec x G) :
    Fin (hadProg x).length → RunCoord G :=
  fun t => (F, r t)

/-- The word of recorded bits of the run. -/
noncomputable def HadRun.bits (F : Finset (RunLoc G)) (r : HadRun.Rec x G) :
    Fin (hadProg x).length → F2 :=
  fun t => Run.bit G (HadRun.coords x G F r t)

/-- **The operator of the Hadamard gadget**: the run of the program, then the logical Pauli
frame `hadFrame` of the recorded bits on the patch of `x`. -/
noncomputable def HadRun.op (F : Finset (RunLoc G)) (r : HadRun.Rec x G) :
    Matrix (SurfReg (nPatch κ) m) (SurfReg (nPatch κ) m) ℂ :=
  onPatch (dataPatch x) (LogicalRound.patchPauli m (hadFrame x (HadRun.bits x G F r)).1
      (hadFrame x (HadRun.bits x G F r)).2) *
    runProd (hadProg x).length (Run.A G) (HadRun.coords x G F r)

/-- The failure event of the Hadamard gadget: some executed step fails. -/
def HadRun.fails (θ : Finset (RunLoc G) × HadRun.Rec x G) : Prop :=
  ∃ t, ¬ Run.Good G t (HadRun.coords x G θ.1 θ.2)

/-- **The Hadamard gadget is complete.** -/
theorem HadRun.op_complete (F : Finset (RunLoc G)) (Ψ : SurfReg (nPatch κ) m → ℂ) :
    ∑ r, vecNormSq (HadRun.op x G F r *ᵥ Ψ) = vecNormSq Ψ := by
  simp only [HadRun.op, ← mulVec_mulVec, vecNormSq_onPatch_mulVec _ _
    (LogicalRound.vecNormSq_patchPauli_mulVec _ _)]
  exact Run.sum_vecNormSq_runProd G F Ψ

/-- **The law of the Hadamard gadget**: unless some step fails, the gadget acts on encoded
states as a multiple of the encoded Hadamard on `x`. -/
theorem HadRun.op_law (F : Finset (RunLoc G)) (r : HadRun.Rec x G)
    (h : ¬ HadRun.fails x G (F, r)) :
    ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
      HadRun.op x G F r *ᵥ regEnc m φ = c • regEnc m ((LInstr.had x).kraus 0 *ᵥ φ) := by
  obtain ⟨c, hc⟩ := hadFrame_spec x (HadRun.bits x G F r)
  refine ⟨(∏ t, Run.c G t (HadRun.coords x G F r)) * c *
    sgn ((hadFrame x (HadRun.bits x G F r)).1 * (hadFrame x (HadRun.bits x G F r)).2),
    fun φ => ?_⟩
  have hrun : runProd (hadProg x).length (Run.A G) (HadRun.coords x G F r) *ᵥ
      ancEnc m (LogicalCompile.tens φ (Pi.single 0 1)) =
      (∏ t, Run.c G t (HadRun.coords x G F r)) •
        ancEnc m (progProd (hadProg x) (HadRun.bits x G F r) *ᵥ
          LogicalCompile.tens φ (Pi.single 0 1)) :=
    ofFn_reverse_prod_mulVec_enc (ancEnc m) _ _ _ _
      (fun t φ => Run.A_law G t _ (by_contra fun ht => h ⟨t, ht⟩) φ) _
  rw [HadRun.op, ← mulVec_mulVec, ← ancEnc_tens, hrun, hc, map_smul, ancEnc_tens, mulVec_smul,
    mulVec_smul, LogicalRound.onPatch_patchPauli_regEnc, pauliAt_mulVec_pauliAt, map_smul,
    smul_smul, smul_smul]
  simp [LInstr.kraus]

/-- **The gadget of the logical Hadamard on `x`** from gadgets of the steps of `hadProg x` on
the register with the ancilla: weight `2 |hadProg x| β = 16 β`. -/
noncomputable def hadGadget :
    Gadget (regEnc m) (LInstr.had x).kraus p ((hadProg x).length * (2 * β)) where
  Slot := RunLoc G
  Rec := HadRun.Rec x G
  decEqRec := Classical.decEq _
  bit _ := 0
  op := HadRun.op x G
  complete := HadRun.op_complete x G
  fails := HadRun.fails x G
  witnessed := Run.witnessed_exists_not_good G _ Prod.snd
  law F r h := HadRun.op_law x G F r h

end HadRun

end SurfaceComputation
