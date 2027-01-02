import FTQCLean.Codes.Quantum.Toric.Circuit.ReadoutDecoder
/-! # Regressions for physical toric Z and X readout -/

open Toric Toric.Extraction Direction

/- Z and X are genuinely different instruments even for the same binary word. -/
example (e : Edge 3) : terminalBra .x (Pi.single e 1) () (0 : Edge 3 → F2) = 0 := by
  have h : (0 : Edge 3 → F2) ≠ Pi.single e 1 := by
    intro he
    simpa using congrFun he e
  simp [h]

example (v : Edge 2 → F2) :
    terminalBra .z v () 0 = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 8) := by
  rw [terminalBra_x_apply]
  simp [F2.sign, show Fintype.card (Edge 2) = 8 by decide]

/- Enumerate the clean case and every single flipped terminal data read.
The executable radius-one search uses just the observed boundary. -/
private def readMasks : List (Edge 3 → F2) :=
  0 :: (List.finRange 3).flatMap fun i => (List.finRange 3).flatMap fun j =>
    [Pi.single (.inl (i,j)) 1, Pi.single (.inr (i,j)) 1]

private def radiusOneRead (s : Sector) (v : Edge 3 → F2) : Option (F2 × F2) := do
  let c ← readMasks.find? fun e => decide (s.checkBoundary e = s.checkBoundary v)
  return s.logicalLabel (0,0) (v+c)

#guard
  [.x,.z].all fun (s : Sector) => [(0,0),(1,0),(0,1),(1,1)].all fun label =>
    let w : Edge 3 → F2 := match s with
      | .x => dualLoops (1,2) label
      | .z => loops (1,2) label
    readMasks.all fun e => radiusOneRead s (w+e) == some label

/- The sharp size-two ambiguity: two different charged read failures have
the same measured checks and opposite parity on a logical cut. -/
#guard
  let a : Edge 2 := .inl (0,0)
  let b : Edge 2 := .inl (0,1)
  let c : Edge 2 := .inl (1,0)
  let m (e : Edge 2) := flipMask {e}
  [.x,.z].all fun (s : Sector) =>
    let d := match s with | .x => b | .z => c
    decide (s.checkBoundary (m a) = s.checkBoundary (m d) ∧
      s.logicalLabel (0,0) (m a) ≠ s.logicalLabel (0,0) (m d))

/- Separate the recorded ancilla flip, a two-output CNOT error, and a final
data measurement flip. The noisy record stops after the second round. -/
#guard
  let hL : 2 ≤ 3 := by decide
  let a : Anc 3 := .inl (0,0)
  let e : Edge 3 := .inl (1,2)
  let H : ReadoutHistory 3 :=
    ⟨[[.cnot north a (Pauli.X false * Pauli.Z true)], [.read (.inr (1,2)) 1]], {e}⟩
  let R := extractionRecords hL H.rounds 1
  decide (H.weight = 3 ∧ R.length = 2 ∧ checkRows .x R ≠ [0,0] ∧
    ∀ s ∈ [Sector.x,.z], checkRows s R = checkRows s
      (extractionRecords hL (H.project s).rounds 1) ∧
      H.effective s = s.component (evolved H.rounds 1) + Pi.single e 1)

/- Exercise the public minimum-location reference decoder on a noisy final
read in the absence of extraction rounds, in an arbitrary toric sector. -/
example (s : Sector) (e : Edge 3) (v : Edge 3 → F2)
    (h : s.checkBoundary (v + Pi.single e 1) = 0) :
    correctedReadout s (by decide) (0,0) [] v = s.logicalLabel (0,0) (v + Pi.single e 1) := by
  let H : ReadoutHistory 3 := ⟨[], {e}⟩
  have he : H.effective s = Pi.single e 1 := by
    have hi : s.component (1 : Pauli (Edge 3)) = 0 := by cases s <;> rfl
    simp [H, ReadoutHistory.effective, evolved, hi, flipMask]
  have ok := correctedReadout_of_fit s (by decide) (0,0) H (by simp [H, Admissible])
    (by simp [H, ReadoutHistory.weight, cost]) v (he ▸ h)
  simpa [he, H, checkRows, extractionRecords] using ok
