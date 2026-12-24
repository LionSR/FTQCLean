/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.ChannelView
import FTQCLean.FT.MFUniversal.WireLevel

/-!
# Coherently ideal locations as a class of realizations with noiseless classical memory

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1: a location
simulated by a good rectangle on classical data is ideal up to a coherent sum over its labels
(`HilbertStrip.KFam.CohIdealOn`). The realizations with such locations,
`ChCircuit.CohRealization`, are the realizations `CMCircuit.ViewRealization` of the circuit
`ChCircuit.toCM` in which every location may be faulty and the locations outside the fault path
satisfy the condition `CMCircuit.cohCond`; the block-local ones satisfy `CMCircuit.blockCond` too.

## Main definitions

* `CMCircuit.cohCond`: the coherently ideal location of the selected instrument.
* `ChCircuit.CohRealization.toView`, `ChCircuit.CohRealization.ofView`: the transport, both ways.
* `ChCircuit.cohClass`: the class of block-local realizations with coherently ideal locations.

## Main statements

* `CMCircuit.cohCond_of_idealCond`: an ideal location is coherently ideal.
* `ChCircuit.CohRealization.out_toView`, `ChCircuit.CohRealization.out_ofView`,
  `ChCircuit.forall_cohRealization_iff`.
* `ChCircuit.out_eq_ideal_of_meets_cohCond`: for a circuit with a classical record the class has
  the ideal outcome distribution without faults.
* `ChCircuit.noisyCoh_realizedIn`, `ChCircuit.cohClass_realizedIn`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.2, 10.3.
-/

open Finset Matrix

namespace HilbertStrip

/-- **The coherently ideal location**: every Kraus operator is a sum over the labels of the
selected instrument of the Kraus operator of the label times an operator on the environment. -/
def CMCircuit.cohCond {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L]
    (C : CMCircuit n L M Out) (R : Type) : C.LocCond R :=
  fun j m K _ => KFam.CohIdealOn (C.gateK j m) K

/-- **An ideal location is coherently ideal.** -/
theorem CMCircuit.cohCond_of_idealCond {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L]
    {C : CMCircuit n L M Out} {R : Type} [Fintype R] [DecidableEq R] {j : Fin (n + 2)} {m : M}
    {K : KFam (L × R)} {cl : K.idx → C.O j} (h : C.idealCond R j m K cl) :
    C.cohCond R j m K cl :=
  (IdealCM.idealOn h).cohIdealOn

namespace ChCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : ChCircuit n L Out}
  {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **A realization with coherently ideal locations as a realization of the circuit with
memory**, every location possibly faulty. -/
noncomputable def CohRealization.toView (r : C.CohRealization R F) :
    C.toCM.ViewRealization R univ :=
  C.viewOfShadow r.toShadow fun j _ => (C.nonempty_idx j).some

/-- **Its locations outside `F` are coherently ideal.** -/
theorem CohRealization.meets_toView (r : C.CohRealization R F) :
    r.toView.Meets F (C.toCM.cohCond R) (C.toCM.anyCond R) :=
  ⟨fun j hj _ => r.loc_ideal j hj, fun _ _ => trivial⟩

theorem CohRealization.out_toView [DecidableEq Out] (r : C.CohRealization R F) :
    r.toView.out = r.out :=
  C.out_eq_readout r.toView

/-- **A realization of the circuit with memory with coherently ideal locations outside `F`** as
a realization with coherently ideal locations. -/
noncomputable def CohRealization.ofView (r : C.toCM.ViewRealization R univ)
    {Q : C.toCM.LocCond R} (h : r.Meets F (C.toCM.cohCond R) Q) : C.CohRealization R F where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  loc j := (r.loc j).fam ()
  loc_tp j := r.tp j ()
  loc_ideal j hj := h.1 j hj ()

theorem CohRealization.out_ofView [DecidableEq Out] (r : C.toCM.ViewRealization R univ)
    {Q : C.toCM.LocCond R} (h : r.Meets F (C.toCM.cohCond R) Q) :
    (CohRealization.ofView r h).out = r.out :=
  (C.out_eq_readout r).symm

/-- **A statement about the outcome distributions of the realizations with coherently ideal
locations is the statement about the class of `CMCircuit.cohCond`.** -/
theorem forall_cohRealization_iff [DecidableEq Out] {p : (Out → ℝ) → Prop} :
    (∀ r : C.CohRealization R F, p r.out) ↔ ∀ r : C.toCM.ViewRealization R univ,
      r.Meets F (C.toCM.cohCond R) (C.toCM.anyCond R) → p r.out :=
  ⟨fun h r hr => CohRealization.out_ofView r hr ▸ h (CohRealization.ofView r hr),
    fun h r => r.out_toView ▸ h r.toView r.meets_toView⟩

/-- **Without faults the class of `CMCircuit.cohCond` has the ideal outcome distribution**, for a
circuit with a classical record (Section 15.3.1: phase errors on the classical data do not
matter). -/
theorem out_eq_ideal_of_meets_cohCond [DecidableEq Out] {S : Type} {cfg : L → S}
    {inv : ℕ → S → Prop} (hC : C.IsClassical cfg inv) (r : C.toCM.ViewRealization R univ)
    {Q : C.toCM.LocCond R} (h : r.Meets ∅ (C.toCM.cohCond R) Q) : r.out = C.toCM.ideal := by
  rw [← CohRealization.out_ofView r h, CohRealization.out_eq_ideal hC, C.toCM_ideal]

section Local

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : ChCircuit n (B → Lb) Out) (blk : Fin (n + 2) → Finset B) [Fintype Out]
  [DecidableEq Out] {S : Type} {cfg : (B → Lb) → S} {inv : ℕ → S → Prop}
  (hC : C.IsClassical cfg inv)

/-- **The class of the block-local noise with coherently ideal locations** of a circuit with a
classical record. -/
noncomputable def cohClass : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out :=
  C.toCM.noisyMeets (fun i => B → i.1) (fun _ => C.toCM.cohCond _)
    (fun i => C.toCM.blockCond blk i.1) fun _ r h => out_eq_ideal_of_meets_cohCond hC r h

variable {C blk hC}

/-- A block-local realization with coherently ideal locations as a realization of the class. -/
noncomputable def AnyCohRealization.toClass (r : C.AnyCohRealization blk F) :
    (C.cohClass blk hC).Real F :=
  ⟨⟨r.Eb, r.instFintype, r.instDecEq⟩, r.real.toCohRealization.toView,
    r.real.toCohRealization.meets_toView.1, fun j _ k => r.real.loc_local j k⟩

theorem AnyCohRealization.out_toClass (r : C.AnyCohRealization blk F) :
    (C.cohClass blk hC).out r.toClass = r.real.toCohRealization.out :=
  r.real.toCohRealization.out_toView

/-- A realization of the class as a block-local realization with coherently ideal locations. -/
noncomputable def AnyCohRealization.ofClass (r : (C.cohClass blk hC).Real F) :
    C.AnyCohRealization blk F :=
  ⟨r.1.1, { CohRealization.ofView r.2.val r.2.property with
    loc_local := fun j k => r.2.property.2 j () k }⟩

variable (C blk hC)

/-- **The noisy circuit with coherently ideal locations is realized in the class.** -/
theorem noisyCoh_realizedIn : (C.noisyCoh blk hC).RealizedIn (C.cohClass blk hC) :=
  fun _ r => ⟨AnyCohRealization.toClass r, AnyCohRealization.out_toClass r⟩

/-- **The class is realized in the noisy circuit with coherently ideal locations.** -/
theorem cohClass_realizedIn : (C.cohClass blk hC).RealizedIn (C.noisyCoh blk hC) :=
  fun _ r => ⟨AnyCohRealization.ofClass r, CohRealization.out_ofView r.2.val r.2.property⟩

/-- **The block-local noise of the circuit with memory is realized in the class**: an ideal
location is coherently ideal. -/
theorem noisyViewAny_realizedIn_cohClass :
    (C.toCM.noisyViewAny blk).RealizedIn (C.cohClass blk hC) :=
  (C.toCM.noisyViewAny_realizedIn blk).trans (CMCircuit.noisyMeets_mono
    (fun _ _ _ _ _ h => CMCircuit.cohCond_of_idealCond h) fun _ _ _ _ _ h => h)

end Local

end ChCircuit

end HilbertStrip
