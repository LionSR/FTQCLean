import FTQCLean.Codes.Quantum.Toric.Circuit.Instrument
open Toric Toric.Extraction Toric.Extraction.Direction Matrix

private def runFour {L : ℕ} (w : Bits L) : Bits L := step west (step south (step north (step east w)))

/- On a size-two torus opposite legs of a star reach the same neighboring vertex,
but are different labelled qubits. Use the actual parallel circuit's partner maps. -/
#guard
  let v : Site 2 := (0, 0)
  let a : Anc 2 := .inl v
  let b : Anc 2 := .inr (1, 0)
  [east, north, south, west].map (fun d => partner d a) ==
    [.inl (1, 0), .inr (0, 0), .inr (0, 1), .inl (0, 0)] &&
  [east, north, south, west].map (fun d => partner d b) ==
    [.inr (1, 0), .inl (1, 1), .inl (1, 0), .inr (0, 0)]

/- Compare each one-wire excitation on sizes 2, 3, 4 and 5 to both HGP matrices,
including face-input offsets. This checks wraparound, cancellation and both data labels. -/
private def agreesOnBasis (L : ℕ) (hL : 2 ≤ L) : Bool :=
  let H := ringRepCheck L hL
  decide (∀ w : Wire L,
    let k : Bits L := Pi.single w 1
    let s := fun v => k (.inl (.inl v))
    let f := fun u => k (.inl (.inr u))
    let x := fun e => k (.inr e)
    runFour k = pack s (f + (hgpHZ H H *ᵥ x)) (x + (s ᵥ* hgpHX H H)))

#guard agreesOnBasis 2 (by decide) && agreesOnBasis 3 (by decide) &&
  agreesOnBasis 4 (by decide) && agreesOnBasis 5 (by decide)

/- The 16 star activation masks at L=2 give precisely two copies of the identity
translation. The two contributions to any odd one-star record have opposite signs. -/
#guard
  let table := (List.finRange 16).filter fun m =>
    let a : Site 2 → F2 := fun (i,j) => if m.val.testBit (2 * i.val + j.val) then 1 else 0
    decide (starShift a = 0)
  table.map Fin.val == [0, 15] && table.countP (fun m => m.val.testBit 0) == 1

/- Instantiate the exact branch specified by the expected joint outcome. -/
example (E : Pauli (Edge 2)) {ψ : (Edge 2 → F2) → ℂ}
    (hψ : ψ ∈ (toricCode 2 (by decide)).toStabCode.codeSpace) :
    dataOperator ((recordEquiv 2).symm (Pauli.syndrome (checks (by decide)) E)) *ᵥ
      (Pauli.toMatrix E *ᵥ ψ) = Pauli.toMatrix E *ᵥ ψ := by
  rw [dataOperator_on_input_error (by decide) _ E hψ]
  exact ite_eq_left ((recordEquiv 2).apply_symm_apply _)
