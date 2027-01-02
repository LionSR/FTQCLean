import FTQCLean.Binary.LabelledCycles
import FTQCLean.Codes.Quantum.Toric.Circuit.PlaquetteMatching
/-! # Physical plaquette-detector and labelled-cycle regressions -/

open Toric Toric.Extraction DetectorCover DetectorGraph Direction

private def endpoints {L T : ℕ} (t : Fin T) (f : Fault L) : Finset (Detector L T) :=
  match faultEndpoints t ((CircuitDual.physical L).fault f) with
  | none => ∅
  | some (u,v) => {u,v}

/- The face is a CNOT target. Both physical outputs realize the three
different sides of its X-error triangle with one fault each. -/
#guard
  let a : Anc 2 := .inr (0,0)
  let sig (P : Pauli Bool) := endpoints (0 : Fin 1) (.cnot east a P)
  let u : Detector 2 1 := (0,0,0)
  let v : Detector 2 1 := (0,1,0)
  let w : Detector 2 1 := (1,0,0)
  decide (sig (Pauli.X false) = {u,w} ∧ sig (Pauli.X true) = {v,w} ∧
    sig (Pauli.X false * Pauli.X true) = {u,v} ∧ sig (Pauli.Z false) = ∅)

/- The two parallel vertical wires have the same terminal plaquette pair.
An early measurement flip instead crosses a temporal edge. -/
#guard
  let g (i : Fin 2) : Fault 2 := .finalIdle (.inr (i,0)) (Pauli.X ())
  let t : Fin 2 := 1
  let S : Finset (Detector 2 2) := {(2,0,0),(2,1,0)}
  decide ((g 0).slot ≠ (g 1).slot ∧ endpoints t (g 0) = S ∧ endpoints t (g 1) = S ∧
    endpoints t (Fault.read (L := 2) (.inr (1,0)) 1) = {(1,1,0),(2,1,0)} ∧
    endpoints t (Fault.read (L := 2) (.inl (1,0)) 1) = ∅)

private def pauliBits (m : Fin 15) : Pauli Bool :=
  let b (k : ℕ) : F2 := if (m.val + 1).testBit k then 1 else 0
  ⟨fun q => b (if q then 2 else 0),fun q => b (if q then 3 else 1),0⟩

/- Independently evaluate the dense physical face column on both sides of
the seam and at both detector times for every two-output Pauli and layer. -/
#guard
  let t : Fin 1 := 0
  [east,north,south,west].all fun d =>
    ([.inl (0,1),.inr (1,0)] : List (Anc 2)).all fun a => (List.finRange 15).all fun m =>
      let f := Fault.cnot d a (pauliBits m)
      decide (∀ v : Detector 2 1, v ∈ endpoints t f ↔
        detectorColumn (by decide) t f v.1 (.inr v.2) ≠ 0)

/- Decode along one specified parallel hardware location. Its original
charge is recovered after inverse relabelling even when the other cost differs. -/
example (w : ChargedLocation 2 1 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let i : ChargedLocation 2 1 := ⟨(0,.finalIdle (.inr (0,0))),rfl⟩
    let u : Detector 2 1 := (1,0,0)
    let v : Detector 2 1 := (1,1,0)
    ∃ A, CircuitDual.PureX A ∧ CircuitDual.faceWord (by decide) A = incidence u v ∧
      historyCost w A ≤ w i := by
  intro i u v
  let f : Fault 2 := .finalIdle (.inr (0,0)) (Pauli.X ())
  have hf : faultEndpoints i.val.1 ((CircuitDual.physical 2).fault f) = some (u,v) := by decide
  have spec := CircuitDual.faultEndpoints_spec (by decide : 2 ≤ 2) i.val.1 f
  rw [hf] at spec
  let j := CircuitDual.location (CircuitDual.physical 2) i
  have edge : AtEdge (by decide) j u v :=
    (CircuitDual.atEdge_iff_face _ i u v).mpr ⟨spec.1,⟨f,rfl⟩,spec.2⟩
  let p : RoutedPair (by decide) (CircuitDual.dualCost w) :=
    ⟨(u,v),CircuitDual.dualCost w j,.edge j edge⟩
  have fit : Perfect [p] (incidence u v) :=
    ⟨by simpa [p,EndpointPairing.points] using spec.1,
      by simp [p,EndpointPairing.syndrome,EndpointPairing.mark,incidence]⟩
  simpa [p,j,EndpointPairing.cost,CircuitDual.dualCost] using
    CircuitDual.realize_face_pairing (by decide) w hw fit

/- A two-edge circuit is valid even though the underlying simple graph has
only one adjacency. No one-edge cycle can cover a proper subset. -/
example : LabelledCycles.IsSimpleCycle (fun _ : Bool => (false,true)) Finset.univ := by
  let edge := fun _ : Bool => (false,true)
  have even : ∑ j : Bool, LabelledCycles.edgeMark edge j = 0 := by
    rw [Fintype.sum_bool, F2.vec_add_self]
  obtain ⟨C,_,ne,cyc,closed⟩ := LabelledCycles.exists_cycle edge Finset.univ
    (by decide) (by decide) even
  have eq : C = Finset.univ := by
    have h : ∀ S : Finset Bool, S.Nonempty → (∑ j ∈ S, LabelledCycles.edgeMark edge j) = 0 →
        S = Finset.univ := by decide
    exact h C ne closed
  exact eq ▸ cyc
