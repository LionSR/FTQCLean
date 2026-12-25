/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.HadAncilla
import FTQCLean.FT.SurfaceUniversal.HadLogic
import FTQCLean.Quantum.Channel.PhysicalNoise

/-!
# The gadget of a gate from the run of a program with an ancilla patch

Gates of the surface code that are not transversal are run as short programs of lattice-surgery
instructions on the data and one ancilla patch `none` that starts and ends in `|0̄⟩`
(Section 17.3.4). Given such a program `P`, gadgets `G y` of its steps on the register read
through `ancEnc` (the spare `|0̄⟩` patch as the ancilla), and a Pauli frame `fr` on the patch of
`x`, a function of the recorded bits, `progGadget` is the gadget for the encoding `regEnc`:

* its slots are those of the run, its records the records of the steps, its bit `0`;
* `ProgRun.op_complete`: it is a complete Kraus family (the frame is unitary on one patch);
* it fails when some step fails, with weight `2 |P| β` (`Run.witnessed_exists_not_good`);
* `ProgRun.op_law`: if for every word of records the program sends `φ ⊗ |0⟩` to a multiple of
  `(X^a Z^b U φ) ⊗ |0⟩` with `(a, b)` the frame, then unless it fails the gadget acts on
  `regEnc m φ` as a multiple of `regEnc m (U φ)`.

The instances are the Hadamard `hadGadget` (the program `√X S √X`) and the phase gate of
Protocol 17.7 (`phaseGadget`).

The Pauli frame is applied as a noiseless Pauli operator on the patch, as the frames of the
library are (the restriction of `HadThreshold`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.4.
-/

open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery LogicalCompile

section ProgRun

variable {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ} {p β : ℝ} {P : List (GInstr (Option κ))}
  (G : ∀ y : Fin P.length × Bool, Gadget (ancEnc m) (stepInstr P y).kraus p β)
  (x : κ) (fr : (Fin P.length → F2) → F2 × F2)

/-- The records of the run of the program: a record of every step. -/
abbrev ProgRun.Rec : Type := Fin P.length → RunRec G

/-- The coordinates of the run for the faulty locations `F` and a record. -/
def ProgRun.coords (F : Finset (RunLoc G)) (r : ProgRun.Rec G) :
    Fin P.length → RunCoord G :=
  fun t => (F, r t)

/-- The word of recorded bits of the run. -/
noncomputable def ProgRun.bits (F : Finset (RunLoc G)) (r : ProgRun.Rec G) :
    Fin P.length → F2 :=
  fun t => Run.bit G (ProgRun.coords G F r t)

/-- **The operator of the gadget**: the run of the program, then the logical Pauli
frame `fr` of the recorded bits on the patch of `x`. -/
noncomputable def ProgRun.op (F : Finset (RunLoc G)) (r : ProgRun.Rec G) :
    Matrix (SurfReg (nPatch κ) m) (SurfReg (nPatch κ) m) ℂ :=
  onPatch (dataPatch x) (LogicalRound.patchPauli m (fr (ProgRun.bits G F r)).1
      (fr (ProgRun.bits G F r)).2) *
    runProd P.length (Run.A G) (ProgRun.coords G F r)

/-- The failure event of the gadget: some executed step fails. -/
def ProgRun.fails (θ : Finset (RunLoc G) × ProgRun.Rec G) : Prop :=
  ∃ t, ¬ Run.Good G t (ProgRun.coords G θ.1 θ.2)

/-- **The gadget is complete.** -/
theorem ProgRun.op_complete (F : Finset (RunLoc G)) (Ψ : SurfReg (nPatch κ) m → ℂ) :
    ∑ r, vecNormSq (ProgRun.op G x fr F r *ᵥ Ψ) = vecNormSq Ψ := by
  simp only [ProgRun.op, ← mulVec_mulVec, vecNormSq_onPatch_mulVec _ _
    (LogicalRound.vecNormSq_patchPauli_mulVec _ _)]
  exact Run.sum_vecNormSq_runProd G F Ψ

/-- **The law of the gadget**: unless some step fails, the gadget acts on encoded
states as a multiple of the encoded operator `U` that the program implements up to its frame. -/
theorem ProgRun.op_law {U : Matrix (κ → F2) (κ → F2) ℂ}
    (hfr : ∀ l, ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ, progProd P l *ᵥ tens φ (Pi.single 0 1) =
      c • tens (pauliAt x (fr l).1 (fr l).2 *ᵥ (U *ᵥ φ)) (Pi.single 0 1))
    (F : Finset (RunLoc G)) (r : ProgRun.Rec G)
    (h : ¬ ProgRun.fails G (F, r)) :
    ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
      ProgRun.op G x fr F r *ᵥ regEnc m φ = c • regEnc m (U *ᵥ φ) := by
  obtain ⟨c, hc⟩ := hfr (ProgRun.bits G F r)
  refine ⟨(∏ t, Run.c G t (ProgRun.coords G F r)) * c *
    zSign ((fr (ProgRun.bits G F r)).1 * (fr (ProgRun.bits G F r)).2),
    fun φ => ?_⟩
  have hrun : runProd P.length (Run.A G) (ProgRun.coords G F r) *ᵥ
      ancEnc m (LogicalCompile.tens φ (Pi.single 0 1)) =
      (∏ t, Run.c G t (ProgRun.coords G F r)) •
        ancEnc m (progProd P (ProgRun.bits G F r) *ᵥ
          LogicalCompile.tens φ (Pi.single 0 1)) :=
    ofFn_reverse_prod_mulVec_enc (ancEnc m) _ _ _ _
      (fun t φ => Run.A_law G t _ (by_contra fun ht => h ⟨t, ht⟩) φ) _
  rw [ProgRun.op, ← mulVec_mulVec, ← ancEnc_tens, hrun, hc, map_smul, ancEnc_tens, mulVec_smul,
    mulVec_smul, LogicalRound.onPatch_patchPauli_regEnc, pauliAt_mulVec_pauliAt, map_smul,
    smul_smul, smul_smul]

/-- **The gadget of a gate from the run of its program**, for a Kraus family `K` whose operator
of the bit `0` is implemented by the program up to the frame `fr`: weight `2 |P| β`. -/
noncomputable def progGadget {K : F2 → Matrix (κ → F2) (κ → F2) ℂ}
    (hfr : ∀ l, ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ, progProd P l *ᵥ tens φ (Pi.single 0 1) =
      c • tens (pauliAt x (fr l).1 (fr l).2 *ᵥ (K 0 *ᵥ φ)) (Pi.single 0 1)) :
    Gadget (regEnc m) K p (P.length * (2 * β)) where
  Slot := RunLoc G
  Rec := ProgRun.Rec G
  decEqRec := Classical.decEq _
  bit _ := 0
  op := ProgRun.op G x fr
  complete := ProgRun.op_complete G x fr
  fails := ProgRun.fails G
  witnessed := Run.witnessed_exists_not_good G _ Prod.snd
  law F r h := ProgRun.op_law G x fr hfr F r h

end ProgRun

end SurfaceComputation
