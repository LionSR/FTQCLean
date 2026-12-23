import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.StitchedTailHistories

open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.JointExtractionFault
open FTQCLean.AharonovBenOr.RecoveryFaultLocations
open FTQCLean.AharonovBenOr.RecoveryFaultSets
open FTQCLean.AharonovBenOr.RecoveryLaneFault
open FTQCLean.AddressedFaultSupport
open Matrix

namespace AharonovBenOrStitchedTailHistoriesTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev I := Fin 3
private abbrev S := PrivateReports.Site I 5
private abbrev G := Gate (fun _ : S => ZMod 5)
private abbrev Step5 := Step (fun _ : S => ZMod 5)
private abbrev W := Word I 5

private def raw0 : S := PrivateReports.rawSite 0 0
private def raw1 : S := PrivateReports.rawSite 1 0
private def raw2 : S := PrivateReports.rawSite 2 0

private def shiftGate (s : S) (a : ZMod 5) : FeedbackGate S 5 := .shift s a

private noncomputable def waitFault (s : S) (a : ZMod 5) : Step5 :=
  .replaced (waitGate s) (FeedbackGate.addressed (shiftGate s a)).op
    (FeedbackGate.addressed (shiftGate s a)).supported

private def C : LinearCode (ZMod 5) I := ⊥
private def order : List I := [0, 1, 2]

private noncomputable def firstWaits : List Step5 :=
  [waitFault raw0 1, waitFault raw0 (-1), waitFault raw1 2]

private noncomputable def firstHistory : TailHistory C 1 order [raw0, raw0, raw1] :=
  ⟨(tailGates C 1 order).map Step.ideal ++ firstWaits, by
    simp only [tailWithWaits, List.map_append, List.map_map, Function.comp_def, Step.gate,
      firstWaits, waitFault, List.map_cons, List.map_nil, List.map_id_fun', id_eq]⟩

private noncomputable def secondHistory : TailHistory C 1 order [raw1, raw2] :=
  ⟨(tailGates C 1 order).map Step.ideal ++ [waitFault raw1 1, waitFault raw2 1], by
    simp only [tailWithWaits, List.map_append, List.map_map, Function.comp_def, Step.gate,
      waitFault, List.map_cons, List.map_nil, List.map_id_fun', id_eq]⟩

/- Three marked waits in the first actual tail charge only two
coordinates. The two tails together have one overlapping lane. -/
example : firstHistory.coordinates = {0, 1} ∧ secondHistory.coordinates = {1, 2} ∧
    firstHistory.coordinates ∪ secondHistory.coordinates = {0, 1, 2} := by
  have hX : firstHistory.coordinates = {0, 1} := by
    simp only [TailHistory.coordinates, firstHistory, faultPorts_ideal_prefix, firstWaits,
      waitFault, faultPorts, waitGate]
    decide
  have hZ : secondHistory.coordinates = {1, 2} := by
    simp only [TailHistory.coordinates, secondHistory, faultPorts_ideal_prefix,
      waitFault, faultPorts, waitGate]
    decide
  exact ⟨hX, hZ, by rw [hX, hZ]; decide⟩

/- An incoming phase already inside the first set costs no further
coordinate. A nonzero outside coordinate really increases the budget. -/
example : phaseBudget ({0, 1} : Finset I) (Pi.single 1 1 : W) = 2 ∧
    phaseBudget ({0, 1} : Finset I) (Pi.single 2 1 : W) = 3 := by decide

private def shiftList : List (FeedbackGate S 5) :=
  [shiftGate raw0 1, shiftGate raw0 (-1), shiftGate raw1 2]

private def outputWord : Output I 5 := FeedbackGate.schedulePerm shiftList 0

/- The two marked faults on the same report wire cancel, while the
other lane's nonzero raw outcome survives. All three gates still
occupy their original positions. -/
example : PrivateReports.readRaw outputWord 0 0 = 0 ∧
    PrivateReports.readRaw outputWord 1 0 = 2 := by decide

set_option maxRecDepth 4096 in
/- The simultaneous replacement product carries the same arbitrary
complex reference coefficient to that changed physical output. -/
example (ψ : Bool × Output I 5 → ℂ) (r : Bool) :
    outputAction (evalHistory firstWaits) ψ (r, outputWord) = ψ (r, 0) := by
  classical
  have heval : evalHistory firstWaits = eval (shiftList.map FeedbackGate.addressed) := rfl
  have hact (A : Matrix (Output I 5) (Output I 5) ℂ) :
      outputAction A ψ (r, outputWord) = A.mulVec (fun y => ψ (r, y)) outputWord := rfl
  rw [heval, FeedbackGate.eval_addressed, hact]
  have h (x : Output I 5) :
      outputWord = FeedbackGate.schedulePerm shiftList x ↔ x = 0 := by
    rw [show outputWord = FeedbackGate.schedulePerm shiftList 0 from rfl]
    exact (FeedbackGate.schedulePerm shiftList).injective.eq_iff.trans eq_comm
  simp only [Matrix.mulVec, dotProduct, Qudit.permMatrix_apply, h, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end AharonovBenOrStitchedTailHistoriesTests
