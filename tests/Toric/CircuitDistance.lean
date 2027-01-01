import FTQCLean.Codes.Quantum.Toric.Circuit.Distance
open Toric Toric.Extraction Direction Matrix

private def bits (m : ℕ) (i : ℕ) : F2 := if m.testBit i then 1 else 0

private def outputPair (m : ℕ) : Pauli Bool :=
  ⟨fun b => bits m (if b then 2 else 0), fun b => bits m (if b then 3 else 1), 0⟩

private def short {L : ℕ} (u : Edge L → F2) : Bool :=
  decide (hammingNorm (u ∘ Sum.inl) ≤ 1 ∧ hammingNorm (u ∘ Sum.inr) ≤ 1)

/- Test every nonidentity Pauli on every labelled CNOT on the size-two torus.
Reduce the propagated output by the actual HGP check matrix at the struck ancilla. -/
#guard
  let hL : 2 ≤ 2 := by decide
  [east, north, south, west].all fun d =>
    decide (∀ a : Anc 2, ∀ i : Fin 15,
      let F := (Fault.cnot d a (outputPair (i.val + 1))).insert.output
      let S := checks hL a
      (short F.x || short (F.x + S.x)) && (short F.z || short (F.z + S.z)))

/- At the east star CNOT, a fresh ancilla X toggles the three remaining data legs.
Adding X on the current data output completes the full star. -/
#guard
  let a : Anc 3 := .inl (0,0)
  let P := (Fault.cnot east a (outputPair 1)).insert.output
  let Q := (Fault.cnot east a (outputPair 5)).insert.output
  let S := checks (by decide : 2 ≤ 3) a
  decide (hammingNorm P.x = 3 ∧ P.x + S.x = Pi.single (partner east a) 1 ∧ Q.x = S.x)

/- The dual fault is a Z on a face ancilla. A classical flip of its Z-basis readout
leaves the final data untouched. -/
#guard
  let a : Anc 3 := .inr (0,0)
  let hook := (Fault.cnot north a (outputPair 2)).insert.output
  let read := (Fault.read a 1).insert
  decide (hook.z = Pi.single (partner south a) 1 + Pi.single (partner west a) 1 ∧
    read.output = 1 ∧ read.flip = Pi.single a 1)

/- A single final idle Z is first seen by the perfect terminal syndrome.
A full horizontal loop changes the logical sector with the same two zero records. -/
#guard
  let hL : 2 ≤ 3 := by decide
  let e : Edge 3 := .inl (1,0)
  let single := [[Fault.finalIdle e (Pauli.Z ())]]
  let loop := [finalLoop (0 : Fin 3)]
  decide (records hL single 1 = [0, Pauli.syndrome (checks hL) (Pauli.Z e)] ∧
    Pauli.syndrome (checks hL) (Pauli.Z e) ≠ 0 ∧ records hL loop 1 = records hL [[]] 1 ∧
    cost loop = 3 ∧ winding (0,0) (evolved loop 1).z = (1,0))

/- The exact branch statement applies to a data superposition, including lists with
a corrupt readout and with distinct data errors in two different rounds. -/
example (x : Fault 3) (e : Edge 3) (r : Anc 3) (rs : List (Anc 3 → F2))
    {ψ : (Edge 3 → F2) → ℂ} (hψ : ψ ∈ (toricCode 3 (by decide)).toStabCode.codeSpace) :
    let A := [[x, Fault.read r 1], [Fault.finalIdle e (Pauli.Y ())]]
    ∃ c : ℂ, ‖c‖ = 1 ∧ memoryOperator A rs *ᵥ ψ =
      if rs = records (by decide) A 1 then c • (Pauli.toMatrix (evolved A 1) *ᵥ ψ) else 0 := by
  dsimp only
  simpa using memoryOperator_on_encoded (by decide : 2 ≤ 3) _ 1 rs hψ
