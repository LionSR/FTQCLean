/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.KitUniversal
/-!
# The gadgets of the 7-qubit code are a kit (Section 15.3.1)

The measurement-free gadgets of the 7-qubit code with bits in 7-fold repetition codes
(`HilbertMB.MFGad.mfGadT`; Gottesman, Section 15.3.1, Figures 15.4, 15.5) are a kit of
measurement-free gadgets tolerating one fault. So the threshold theorem for general kits
(`HilbertMB.MFKit.threshold_gateSet`) gives a threshold for the 7-qubit code with noisy
measurements at the end of the computation.

## Main definitions

* `WCode.toBCode`: two codes read from the bits only.
* `steaneTable`, `steaneKit`: the kit of the 7-qubit code.

## Main statements

* `threshold_gateSet_steane`: the threshold theorem without measurement for the 7-qubit code,
  the final measurements being noisy locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291, Figures 15.4, 15.5), Section 13.5.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad MagicRealize CRec MemTower.FProg

section Convert

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb]

/-- **The codes of the wires of a level, read from the bits only**: two codes that can both be
decoded from a readout in the computational basis, the readout of a qubit forgotten. -/
def WCode.toBCode (Wc : WCode X Rb) : BCode X Rb where
  code := Wc.code
  rd := Wc.rd true
  reads := Wc.reads true

/-- Gadgets correct for two codes that can both be read are correct for these codes read from
the bits only. -/
theorem WGad.CorrectDF.toB {G : WGad W X} {Wc : WCode X Rb} {bit : W → Bool}
    {dom fr : Set (WLoc W)} {t : ℕ} (h : G.CorrectDF Wc bit dom fr t) :
    G.CorrectDFB Wc.toBCode bit dom fr t :=
  ⟨h.ec, h.gad, h.gad0⟩

end Convert

/-- **The table of the gadgets of the 7-qubit code** (Gottesman, Section 15.3.1, Figures 15.4,
15.5): the measurement-free gadgets of the 7-qubit code, the bits in 7-fold repetition codes, and
the encoder of a magic state. -/
noncomputable def steaneTable : MFTable where
  X := ECQ2
  Rb := MRb
  code := mfCode.toBCode
  N := mfN
  M := mfM
  xbit := (mfGadT Unit).xbit
  ec := (mfGadT Unit).ec
  gad := fun {W} _ _ => (mfGadT W).gad

/-- The gadgets of the table are those of the measurement-free tower of the 7-qubit code. -/
theorem steaneTable_gadget (W : Type) [Fintype W] [DecidableEq W] :
    steaneTable.gadget W = mfGadT W :=
  rfl

/-- The gadgets of the table are correct with at most one fault, the encoder of a magic state
without faults. -/
theorem steaneTable_correct {W : Type} [Fintype W] [DecidableEq W] (bit : W → Bool) :
    (steaneTable.gadget W).CorrectDFB steaneTable.code bit (mfDomT bit) tFr 1 :=
  (mfGadT_correctDF bit).toB

/-- **The kit of the 7-qubit code** (Gottesman, Section 15.3.1, Figures 15.4, 15.5): the gadgets
of `steaneTable` tolerate one fault. -/
noncomputable def steaneKit : MFKit 1 where
  toMFTable := steaneTable
  m₀ := 15
  wf bit := mfGadT_wf bit
  correct bit := steaneTable_correct bit
  gad_mem hk l := mfGadT_gad_mem_dom hk l
  ec_mem bit w l := mfGadT_ec_mem_dom bit w l
  gad_notMem hk hf l h := hf ((mfGadT_gad_mem_tFr_iff hk l).1 h).1
  gad_unique {W _ _ k} hk l l' h h' := by
    obtain ⟨a, rfl⟩ := hk
    have ha : prepT a ∈ mfDomT (fun _ : W => false) := prepT_mem_mfDomT rfl
    exact ((mfGadT_gad_mem_tFr_iff ha l).1 h).2.trans ((mfGadT_gad_mem_tFr_iff ha l').1 h').2.symm
  ec_notMem b w l := mfGadT_ec_notMem_tFr b w l
  card_supp_gad hk l := card_supp_gadT_le hk l
  card_supp_ec b l := card_supp_ec_le (W := Unit) b l

universe u

/-- **The threshold theorem for universal computation without measurement with the 7-qubit code,
the final measurements being noisy** (Gottesman, Section 15.3.1, pp. 286–291, with
Section 15.1.1 and Theorem 15.1): `MFKit.threshold_gateSet` for the kit `steaneKit`. Every
qubit of the computation is copied onto a bit at the end, and the outcome is decoded classically
from the bits. **Scope restriction:** the 7-qubit code, one fault per extended rectangle. -/
theorem threshold_gateSet_steane {G : Type} [Finite G]
    {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ steaneKit.threshold 2 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, κ g ↪ ι))
        (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
          (gl.length : ℝ) ≤ polyBound Ks 4 c.length (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise (steaneKit.tower (distN (wordMF gl).comp k) l).Ws.noisy I,
              (∀ x, ν.rate x ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε :=
  steaneKit.threshold_gateSet le_rfl U

end HilbertMB
