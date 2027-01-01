/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.TransQ
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.TransB
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.ECQ
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.ECB
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Prep
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Copy
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.PhaseTrans
import FTQCLean.FT.MeasurementFree.Universal.TwoCode.LevelReduction
/-!
# The measurement-free gadgets are correct (Section 15.3.1)

The gadgets `MFGad.mfGad` are correct for the 7-qubit code and the repetition code of seven
bits with at most one fault (`WGad.CorrectD`), so that the level reduction with two codes
applies with no hypothesis on the gadgets.

## Main statements

* `MFGad.mfGad_correctD`: the gadgets are correct with at most one fault.
* `MFGad.statDist_le_mfFT`: the accuracy of one level of the measurement-free protocol.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Theorem 10.4.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **Every location with a gadget has a correct gadget.** -/
theorem gadOK_of_mem_dom {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) : GadOK bit k := by
  obtain ⟨hok, hp⟩ := hk
  cases k with
  | idle S => exact gadOK_idle S hok
  | hold S => exact gadOK_hold S hok
  | cnot a b => exact gadOK_cnot a b hok
  | had a => exact gadOK_had a hok
  | prep S ζ =>
    obtain ⟨q, rfl, hζ⟩ := hp S ζ rfl
    have h : ζ = fun s => if s.val q = 0 then 1 else 0 := funext hζ
    subst h
    exact @gadOK_prep0 W _ _ bit q hok
  | reset c => exact gadOK_reset c hok
  | copy q c => exact gadOK_copy q c hok
  | bgate S g => exact gadOK_bgate S g hok
  | cpauli S q a b => exact gadOK_cpauli S q a b hok
  | cphase c q j => exact gadOK_cphase c q j hok

set_option maxRecDepth 8000 in
/-- **The measurement-free gadgets are correct with at most one fault** (Gottesman,
Section 15.3.1, Figures 15.4, 15.5), the EC gadget of the bits up to operators diagonal in the
encoded bit. -/
theorem mfGad_correctD (bit : W → Bool) : (mfGad W).CorrectD mfCode bit (mfDom bit) 1 where
  ec b _ _ _ e₀ f a0 F h1 h2 p := by
    cases b with
    | false => exact ⟨(isECb_ecQ W e₀ f a0 F h1 h2 p).isECd, fun _ => isECb_ecQ W e₀ f a0 F h1 h2 p⟩
    | true => exact ⟨isECd_ecB W e₀ f a0 F h1 h2 p, fun h => by cases h⟩
  gad _ hk _ _ _ e f a0 F h1 h2 p := gadOK_of_mem_dom hk e f a0 F h1 h2 p

/-- **The accuracy of one level of the measurement-free protocol** (Gottesman, Section 15.3.1
with Theorem 10.4, one level, restricted to distance 3): for every circuit with classical
wires whose preparations are those of single qubits in `|0⟩`, acting on at most `m` wires at a
time, and every adversarial noise of rate at most `q` on the compiled circuit (block-local
faults on the listed locations, the other locations ideal up to operators diagonal in the data
they read), the outcome distribution is within `(n + 2) C(2 m N + M + 1, 2) q ^ 2` of the
ideal one. -/
theorem statDist_le_mfFT {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out]
    (Ws : WSpec W n Out)
    (hdom : ∀ j, Ws.kind j ∈ mfDom Ws.bit) {m : ℕ} (hm : ∀ j, (Ws.supp j).card ≤ m)
    {I : Type*} [Fintype I]
    (ν : AdvNoise (Ws.ft (mfGad W) mfCode (mfGad_wf Ws.bit) hdom).noisy I) {q : ℝ}
    (hq : 0 ≤ q) (hν : ∀ L, ν.rate L ≤ q) :
    statDist ν.out Ws.circuit.ideal ≤
      (n + 2) * ((2 * m * (mfGad W).N + ((mfGad W).M + 1)).choose (1 + 1) * q ^ (1 + 1)) :=
  Ws.statDist_le_ftD (mfGad W) mfCode (mfGad_wf Ws.bit) hdom (mfGad_correctD Ws.bit) hm ν hq hν

end MFGad

end HilbertMB
