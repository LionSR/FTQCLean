/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.Duality
import FTQCLean.Codes.Quantum.Toric.Circuit.DetectorMatching

/-!
# Minimum physical X-fault cost from plaquette detector matching

Relabel all charged hardware locations before applying the star-graph matching
theorem. Each edge retains its original physical location charge, including
parallel edges. The observed word uses the actual plaquette records.
-/

namespace Toric.Extraction.CircuitDual

open DetectorCover DetectorGraph Finset

variable {L T : ℕ}

def Relabelling.slot (r : Relabelling L) : Slot L → Slot L
  | .prep w => .prep (r.wire w)
  | .cnot d a => .cnot d (r.anc a)
  | .read a => .read (r.anc a)
  | .readIdle e => .readIdle (r.edge e)
  | .finalIdle e => .finalIdle (r.edge e)

private def Relabelling.inverse (r : Relabelling L) : Relabelling L := ⟨r.anc.symm,r.edge.symm⟩

private theorem inverse_slot (r : Relabelling L) (s : Slot L) : r.inverse.slot (r.slot s) = s := by
  cases s <;> simp only [Relabelling.inverse, Relabelling.slot, Relabelling.wire,
    ← Equiv.sumCongr_symm, Equiv.symm_apply_apply]

private theorem inverse_fault (r : Relabelling L) (f : Fault L) :
    r.inverse.fault (r.fault f) = f := by
  cases f <;> simp only [Relabelling.inverse, Relabelling.fault, Relabelling.wire,
    ← Equiv.sumCongr_symm, Equiv.symm_apply_apply, exchange]

private theorem available_slot (r : Relabelling L) (s : Slot L) (t : Fin T) :
    (r.slot s).available t ↔ s.available t := by cases s <;> rfl

/-- A bijection on precisely the slots charged by the memory experiment. -/
def location (r : Relabelling L) : Equiv.Perm (ChargedLocation L T) where
  toFun i := ⟨(i.val.1,r.slot i.val.2),(available_slot ..).mpr i.property⟩
  invFun i := ⟨(i.val.1,r.inverse.slot i.val.2),(available_slot ..).mpr i.property⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (inverse_slot ..))
  right_inv _ := Subtype.ext (Prod.ext rfl (inverse_slot r.inverse _))

private theorem slot_fault (r : Relabelling L) (f : Fault L) :
    (r.fault f).slot = r.slot f.slot := by
  cases f <;> rfl

def label (r : Relabelling L) (i : ChargedLocation L T) :
    LocationLabel i ≃ LocationLabel (location r i) where
  toFun f := ⟨r.fault f.val,(slot_fault r _).trans (congrArg r.slot f.property)⟩
  invFun f := ⟨r.inverse.fault f.val,(slot_fault r.inverse _).trans
    ((congrArg r.inverse.slot f.property).trans (inverse_slot ..))⟩
  left_inv _ := Subtype.ext (inverse_fault ..)
  right_inv _ := Subtype.ext (inverse_fault r.inverse _)

def history (r : Relabelling L) : Equiv.Perm (FaultAssignment L T) :=
  (location r).piCongr fun i => (label r i).optionCongr

private theorem history_at (r : Relabelling L) (A : FaultAssignment L T) (i : ChargedLocation L T) :
    history r A (location r i) = (A i).map (label r i) :=
  Equiv.piCongr_apply_apply ..

/-- Charge of the corresponding original hardware location in dual coordinates. -/
def dualCost (w : ChargedLocation L T → ℝ) : ChargedLocation L T → ℝ :=
  w ∘ (location (physical L)).symm

theorem historyCost_dual (w : ChargedLocation L T → ℝ) (A : FaultAssignment L T) :
    historyCost (dualCost w) (history (physical L) A) = historyCost w A := by
  symm
  apply Fintype.sum_equiv (location (physical L))
  intro i
  simp [history_at, dualCost]

/-- The plaquette part of the actual encoded-input record, with perfect terminal readout. -/
noncomputable def faceWord (hL : 2 ≤ L) (A : FaultAssignment L T) (v : Detector L T) : F2 :=
  (detectorDifferences 0 (records hL (assignedRounds A) 1)).getD v.1 0 (.inr v.2)

theorem historyWord_dual (hL : 2 ≤ L) (A : FaultAssignment L T) :
    historyWord hL (history (physical L) A) = faceWord hL A := by
  funext v
  have hd := detectorDifferences_records hL (assignedRounds A) 1 0
  rw [Pauli.syndrome_one, zero_add] at hd
  rw [faceWord, hd, assigned_detector, historyWord, Finset.sum_apply]
  symm
  apply Fintype.sum_equiv (location (physical L))
  intro i
  rw [history_at]
  cases A i with
  | none => rfl
  | some f => exact (column_dual hL i.val.1 v.1 f.val v.2).symm

/-- A hop of the transported graph is realized by an X detector column at
the named physical slot; the bijection does not identify parallel slots. -/
theorem atEdge_iff_face (hL : 2 ≤ L) (i : ChargedLocation L T) (u v : Detector L T) :
    AtEdge hL (location (physical L) i) u v ↔ u ≠ v ∧ ∃ f : LocationLabel i,
      (fun k : Detector L T => detectorColumn hL i.val.1 f.val k.1 (.inr k.2)) = incidence u v := by
  have col (f : LocationLabel i) :
      zSignature hL (location (physical L) i).val.1 ((label (physical L) i) f).val =
        fun k => detectorColumn hL i.val.1 f.val k.1 (.inr k.2) :=
    funext fun k => column_dual hL i.val.1 k.1 f.val k.2
  constructor
  · rintro ⟨ne,g,hg⟩
    obtain ⟨f,rfl⟩ := (label (physical L) i).surjective g
    exact ⟨ne,f,(col f).symm.trans hg⟩
  · rintro ⟨ne,f,hf⟩
    exact ⟨ne,label (physical L) i f,(col f).trans hf⟩

/-- A pure X representative has no Z pulse or extraneous star read flip. -/
def PureX (A : FaultAssignment L T) : Prop :=
  ∀ i (f : LocationLabel i), A i = some f → f.val.project .x = f.val

private theorem project_fault (f : Fault L) :
    (physical L).fault (f.project .x) = ((physical L).fault f).project .z := by
  cases f with
  | read a b => cases a <;> rfl
  | _ => rfl

/-- Pull a projected star history back to a purely X-sector physical history. -/
theorem pure_of_dual (A : FaultAssignment L T)
    (pure : ∀ i, projectLabel (history (physical L) A i) = history (physical L) A i) : PureX A := by
  intro i f occ
  have h := pure (location (physical L) i)
  rw [history_at, occ] at h
  have eq := congrArg Subtype.val (Option.some.inj h)
  apply (Function.LeftInverse.injective (inverse_fault (physical L)))
  exact (project_fault f.val).trans eq

/-- Any routed plaquette matching can be realized by a physical X-only
assignment within its cost. Its hops are characterized by `atEdge_iff_face`. -/
theorem realize_face_pairing (hL : 2 ≤ L) (w : ChargedLocation L T → ℝ) (hw : ∀ i, 0 ≤ w i)
    {ps : List (RoutedPair hL (dualCost w))} {D : Word L T} (fit : Perfect ps D) :
    ∃ A : FaultAssignment L T, PureX A ∧ faceWord hL A = D ∧
      historyCost w A ≤ EndpointPairing.cost RoutedPair.charge ps := by
  obtain ⟨B,hz,hb,hc⟩ := realize_pairing (fun j => hw ((location (physical L)).symm j)) fit
  obtain ⟨A,rfl⟩ := (history (physical L)).surjective B
  exact ⟨A,pure_of_dual A hz,(historyWord_dual hL A).symm.trans hb, historyCost_dual w A ▸ hc⟩

/-- For positive per-location costs, an actual X-only history and a perfect
matching by shortest labelled walks attain the same optimum for every
attainable plaquette record. Arbitrary alternative mixed Pauli histories
producing this sector's record are included in the physical minimum. -/
theorem shortest_face_matching (hL : 2 ≤ L) (w : ChargedLocation L T → ℝ) (hw : ∀ i, 0 < w i)
    (D : Word L T) (attainable : ∃ A, faceWord hL A = D) :
    ∃ (A : FaultAssignment L T) (ps : List (RoutedPair hL (dualCost w))),
      PureX A ∧ faceWord hL A = D ∧ Perfect ps D ∧
      historyCost w A = EndpointPairing.cost RoutedPair.charge ps ∧
      (∀ B, faceWord hL B = D → historyCost w A ≤ historyCost w B) ∧
      (∀ qs : List (RoutedPair hL (dualCost w)), Perfect qs D →
        historyCost w A ≤ EndpointPairing.cost RoutedPair.charge qs) ∧
      ∀ p ∈ ps, ∀ b, Walk hL (dualCost w) p.ends.1 p.ends.2 b → p.charge ≤ b := by
  obtain ⟨A,ha⟩ := attainable
  obtain ⟨C,ps,hz,hc,hp,eq,minimum,matchMin,short⟩ := shortest_matching_optimum hL (dualCost w)
    (fun j => hw ((location (physical L)).symm j)) D ⟨_,(historyWord_dual hL A).trans ha⟩
  obtain ⟨B,rfl⟩ := (history (physical L)).surjective C
  rw [historyWord_dual] at hc
  rw [historyCost_dual] at eq minimum matchMin
  refine ⟨B,ps,pure_of_dual B hz,hc,hp,eq,?_,matchMin,short⟩
  intro F hf
  simpa only [historyCost_dual] using minimum _ ((historyWord_dual hL F).trans hf)

end Toric.Extraction.CircuitDual
