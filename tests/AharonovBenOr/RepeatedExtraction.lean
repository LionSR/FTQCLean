import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.RepeatedExtraction

open FTQCLean.AharonovBenOr
open scoped Matrix Kronecker
open FTQCLean.AharonovBenOr.FeedbackGate
open FTQCLean.AharonovBenOr.RepeatedExtraction

namespace AharonovBenOrRepeatedExtractionTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def prefix2 : List (Fin 2 × Fin 2) := [(0, 0), (0, 1)]
private def suffix2 : List (Fin 2 × Fin 2) := [(1, 0), (1, 1)]

/- A single copy-SUM fault can combine a data and a target shift. The
later report sees the data shift, while the earlier report has the
separate target shift. Neither report changes its other coordinate. -/
private def shifted : Basis (Fin 2) (Fin 2) 5 :=
  schedulePerm (shiftAtCut prefix2 suffix2 0 0 1 2) 0

example : shifted (none, 0) = 1 ∧ shifted (some 0, 0) = 2 ∧
    shifted (some 1, 0) = 1 ∧ shifted (some 0, 1) = 0 ∧ shifted (some 1, 1) = 0 := by
  decide

private abbrev W2 := DitWord (Fin 2) 5
private def observed : Fin 2 → W2 := fun j => Pi.single 0 (if j = 0 then 2 else 1)

private noncomputable def amp (z : Bool × (W2 × (Fin 2 → W2))) : ℂ :=
  if z.1 = true ∧ z.2.1 = 0 ∧ z.2.2 = 0 then Complex.I else 0

private noncomputable def noisyMatrix :
    Matrix (Bool × Basis (Fin 2) (Fin 2) 5) (Bool × Basis (Fin 2) (Fin 2) 5) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ FTQCLean.AddressedFaultSupport.eval
    ((shiftAtCut (p := 5) prefix2 suffix2 0 0 1 2).map addressed)

/- A fixed noisy raw record retains the nonzero complex amplitude for
one reference label and the zero amplitude for the other. -/
example :
    noisyMatrix.mulVec (fun z => amp (z.1, wordBasis z.2))
      (true, wordBasis.symm ((Pi.single 0 1 : W2), observed)) = Complex.I ∧
    noisyMatrix.mulVec (fun z => amp (z.1, wordBasis z.2))
      (false, wordBasis.symm ((Pi.single 0 1 : W2), observed)) = 0 := by
  have h (r : Bool) := shiftAtCut_raw_branch (p := 5) prefix2 suffix2 0 0 1 2
    (by decide) (by decide) amp r (Pi.single 0 1) observed
  have hshift (j : Fin 2) :
      observed j = (Pi.single 0 (reportShift (p := 5) suffix2 0 0 1 2 j) : W2) := by
    fin_cases j <;> decide
  constructor
  · rw [noisyMatrix, h]
    simp [hshift, amp, show (fun _ : Fin 2 => (0 : W2)) = 0 from rfl]
  · rw [noisyMatrix, h]
    simp [amp]

private abbrev Global := CoordinateRecovery.Site (Option (Fin 4))

private def sharedWait (a : ZMod 5) : List (FeedbackGate Global 5) :=
  [.shift (none, .reject) a] ++
    (List.finRange 4).map (fun i => .sum (none, .reject) (some i, .reject) (by simp)) ++
    CoordinateRecovery.recoverySchedule ((List.finRange 4).map some)

private def globalInput : Global → ZMod 5
  | (some _, .data) => 1
  | _ => 0

/- A fault replaces the one shared rejection wait before the broadcast.
The constant-one data word is in the degree-at-most-one code. The
resident replacement word is zero. The same fault swaps all four
kept coordinates in the actual local exchange circuit. -/
set_option maxRecDepth 4096 in
example : ∀ i : Fin 4,
    schedulePerm (sharedWait 0) globalInput (some i, .data) = 1 ∧
    schedulePerm (sharedWait 1) globalInput (some i, .data) = 0 := by decide

private def localWaits (a : ZMod 5) : List (FeedbackGate Global 5) :=
  [.shift (some 0, .reject) a, .shift (some 1, .reject) 0,
    .shift (some 2, .reject) 0, .shift (some 3, .reject) 0] ++
    CoordinateRecovery.recoverySchedule ((List.finRange 4).map some)

/- With a separately supplied rejection dit on every lane, a local
shift on the first report can make only that lane exchange. -/
set_option maxRecDepth 4096 in
example : ∀ i : Fin 4, schedulePerm (localWaits 1) globalInput (some i, .data) =
    (if i = 0 then 0 else 1) := by decide

end AharonovBenOrRepeatedExtractionTests
