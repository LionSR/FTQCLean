import FTQCLean.Codes.Quantum.Toric.Circuit.DetectorMatching
/-! # Regressions for circuit detector endpoints and weighted matching -/

open Toric Toric.Extraction DetectorCover DetectorGraph Direction

private def unordered {V : Type} [DecidableEq V] (p : Option (V × V)) : Finset V :=
  match p with | none => ∅ | some (a,b) => {a,b}

/- All three edges of the triangle at one star CNOT are attainable. Combining
the ancilla and data labels pays for one CNOT and cancels their common vertex. -/
#guard
  let a : Anc 2 := .inl (0,0)
  let t : Fin 1 := 0
  let u : Detector 2 1 := (0,0,0)
  let v : Detector 2 1 := (0,1,0)
  let w : Detector 2 1 := (1,0,0)
  let column (Q : Pauli Bool) := unordered (faultEndpoints t (.cnot east a Q))
  decide (column (Pauli.Z false) = {u,w} ∧ column (Pauli.Z true) = {v,w} ∧
    column (Pauli.Z false * Pauli.Z true) = {u,v})

/- Two labels at an east face CNOT can have identical detectors. Their
product is invisible and the associated spatial residual is a stabilizer. -/
#guard
  let a : Anc 3 := .inr (0,0)
  let sig (P : Pauli Bool) := unordered (faultEndpoints (0 : Fin 1) (.cnot east a P))
  decide (sig (Pauli.Z false) ≠ ∅ ∧ sig (Pauli.Z false) = sig (Pauli.Z true) ∧
    sig (Pauli.Z false * Pauli.Z true) = ∅)

/- The two parallel data edges have distinct final idle locations and the
same pair of perfect terminal detectors at L=2. -/
#guard
  let f : Fault 2 := .finalIdle (.inl (0,0)) (Pauli.Z ())
  let g : Fault 2 := .finalIdle (.inl (1,0)) (Pauli.Z ())
  let U : Finset (Detector 2 2) := {(2,0,0),(2,1,0)}
  decide (f.slot ≠ g.slot ∧ unordered (faultEndpoints (1 : Fin 2) f) = U ∧
    unordered (faultEndpoints (1 : Fin 2) g) = U)

/- Preparation, ancilla read flips, both data idles and spectator X faults
exercise distinct clock conventions. The horizontal edge crosses the seam. -/
#guard
  let e : Edge 3 := .inl (0,0)
  let a : Anc 3 := .inl (2,0)
  let ep (f : Fault 3) := unordered (faultEndpoints (1 : Fin 2) f)
  decide (ep (.prep (.inr e) (Pauli.Z ())) = {(1,2,0),(1,0,0)} ∧
    ep (.read a 1) = {(1,2,0),(2,2,0)} ∧ ep (.read (.inr (2,0)) 1) = ∅ ∧
    ep (.readIdle e (Pauli.Z ())) = {(2,2,0),(2,0,0)} ∧
    ep (.finalIdle e (Pauli.X ())) = ∅)

private def twoOutputs (m : Fin 15) : Pauli Bool :=
  let b (k : ℕ) : F2 := if (m.val + 1).testBit k then 1 else 0
  ⟨fun q => b (if q then 2 else 0), fun q => b (if q then 3 else 1), 0⟩

/- Compare the public sparse extractor against both dense physical detector
slices on translated anchors, for every nonidentity two-output label. -/
#guard
  let hL : 2 ≤ 2 := by decide
  let t : Fin 1 := 0
  [east,north,south,west].all fun d =>
    ([.inl (0,1),.inr (1,0)] : List (Anc 2)).all fun a => (List.finRange 15).all fun m =>
      let f := Fault.cnot d a (twoOutputs m)
      let S := unordered (faultEndpoints t f)
      decide (∀ v : Detector 2 1, v ∈ S ↔ zSignature hL t f v ≠ 0)

/- The empty experiment has a feasible empty matching, including when the
graph has isolated vertices. -/
example (w : ChargedLocation 2 0 → ℝ) :
    Perfect ([] : List (RoutedPair (by decide) w)) (0 : Word 2 0) := by
  exact ⟨List.nodup_nil, rfl⟩

/- Route and lift a nonzero terminal pair through a specified parallel edge.
An arbitrary charge on its other parallel representative is irrelevant. -/
example (w : ChargedLocation 2 1 → ℝ) (hw : ∀ j, 0 ≤ w j) :
    let e : Edge 2 := .inl (0,0)
    let i : ChargedLocation 2 1 := ⟨(0,.finalIdle e),rfl⟩
    let u : Detector 2 1 := (1,1,0)
    let v : Detector 2 1 := (1,0,0)
    ∃ A, (∀ j, projectLabel (A j) = A j) ∧ historyWord (by decide) A = incidence u v ∧
      historyCost w A ≤ w i := by
  intro e i u v
  let f := Fault.finalIdle e (Pauli.Z ())
  have hf : faultEndpoints i.val.1 f = some (u,v) := by decide
  have spec := faultEndpoints_spec (by decide : 2 ≤ 2) i.val.1 f
  rw [hf] at spec
  have edge : AtEdge (by decide) i u v := ⟨spec.1,⟨f,rfl⟩,spec.2⟩
  let p : RoutedPair (by decide) w := ⟨(u,v),w i,.edge i edge⟩
  have matching : Perfect [p] (incidence u v) := by
    constructor
    · simpa [EndpointPairing.points,p] using spec.1
    · simp [EndpointPairing.syndrome,EndpointPairing.mark,p,incidence]
  simpa [EndpointPairing.cost,p] using realize_pairing hw matching
