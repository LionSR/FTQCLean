import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ExtractionColumnRecovery

open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.RecoveryFaultLocations
open FTQCLean.AharonovBenOr.RecoveryFaultSets
open FTQCLean.AddressedFaultSupport
open Matrix

namespace AharonovBenOrExtractionFaultSetsTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev I := Fin 2
private abbrev W := JointExtractionFault.Word I 5
private abbrev Wire := RepeatedExtraction.Site I I
private abbrev Basis := RepeatedExtraction.Basis I I 5
private abbrev Step5 := Step (fun _ : Wire => ZMod 5)

private def plan : Schedule I where
  visits := [(0, 0), (0, 1), (1, 0), (1, 1)]
  visits_nodup := by decide
  all_visits := by rintro ⟨j, i⟩; fin_cases j <;> fin_cases i <;> decide
  order := [0, 1]
  order_nodup := by decide
  all_lanes := by intro i; fin_cases i <;> decide

private def sumGate (v : I × I) : FeedbackGate Wire 5 := RepeatedExtraction.extractionGate v
private def shiftGate (s : Wire) (a : ZMod 5) : FeedbackGate Wire 5 := .shift s a

private theorem after_supported {S : Type} [Fintype S] [DecidableEq S]
    (D : S → Type) [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]
    {i : S} {A : Finset S} {M N : Matrix (∀ s, D s) (∀ s, D s) ℂ}
    (hi : i ∈ A) (hM : M ∈ ManyBody.supportedOperators D {i})
    (hN : N ∈ ManyBody.supportedOperators D A) :
    M * N ∈ ManyBody.supportedOperators D A :=
  mul_mem (ManyBody.supportedOperators_mono (Finset.singleton_subset_iff.mpr hi) hM) hN

private noncomputable def shiftedSUM (v : I × I) (wire : Wire) (a : ZMod 5)
    (hw : wire ∈ (FeedbackGate.addressed (sumGate v)).ports) : Step5 :=
  let g := FeedbackGate.addressed (sumGate v)
  let G := FeedbackGate.addressed (shiftGate wire a)
  .replaced g (G.op * g.op)
    (after_supported (fun _ : Wire => ZMod 5) hw G.supported g.supported)

private noncomputable def history : ExtractionHistory plan 5 :=
  ⟨[shiftedSUM (0, 0) (none, 0) 1 (by decide),
    .ideal (FeedbackGate.addressed (sumGate (0, 1))),
    .ideal (FeedbackGate.addressed (sumGate (1, 0))),
    shiftedSUM (1, 1) (some 1, 1) 2 (by decide)], rfl⟩

private theorem charged : history.coordinates = {0, 1} := by
  simp only [ExtractionHistory.coordinates, history, faultPorts, shiftedSUM,
    FeedbackGate.addressed, sumGate, RepeatedExtraction.extractionGate, FeedbackGate.ports]
  decide

private def chronological : List (FeedbackGate Wire 5) :=
  [sumGate (0, 0), shiftGate (none, 0) 1, sumGate (0, 1), sumGate (1, 0), sumGate (1, 1),
    shiftGate (some 1, 1) 2]

/- The first post-SUM data shift reaches the later report on the same
coordinate. The later target shift changes the other coordinate and
leaves the data there untouched. -/
example :
    let y := FeedbackGate.schedulePerm chronological 0
    y (some 0, 0) = 0 ∧ y (some 1, 0) = 1 ∧
      y (some 1, 1) = 2 ∧ y (none, 0) = 1 ∧ y (none, 1) = 0 := by decide

/- The interleaved circuit above is the actual evaluation of both
marked replacements, including their chronological order. -/
example : evalHistory history.steps = eval (chronological.map FeedbackGate.addressed) := by
  simp only [history, chronological, evalHistory, shiftedSUM, Step.op, List.map_cons, List.map_nil,
    eval, Matrix.one_mul, Matrix.mul_assoc]

/- With one pre-existing error inside the same charged columns, the
two distinct coordinates are the entire worst-case budget. -/
example : phaseBudget history.coordinates (Pi.single 0 1 : W) = 2 := by
  simp only [ExtractionHistory.coordinates, history, faultPorts, shiftedSUM,
    FeedbackGate.addressed, sumGate, RepeatedExtraction.extractionGate, FeedbackGate.ports]
  decide

private def C : LinearCode (ZMod 5) I := ⊥
private def finalRaw : PrivateReports.Site I 5 := PrivateReports.rawSite 1 0

private noncomputable def finalShift : FeedbackGate (PrivateReports.Site I 5) 5 :=
  .shift finalRaw 1

private noncomputable def tail : TailHistory C 2 plan.order [finalRaw] :=
  ⟨(tailGates C 2 plan.order).map Step.ideal ++
    [.replaced (waitGate finalRaw) (FeedbackGate.addressed finalShift).op
      (FeedbackGate.addressed finalShift).supported], by
    simp only [tailWithWaits, List.map_append, List.map_map, Function.comp_def, Step.gate,
      List.map_cons, List.map_nil, List.map_id_fun', id_eq]⟩

/- A third addressed replacement in the actual output tail can change
the observed raw word. The two extraction faults and the tail fault
still occupy only two data coordinates. -/
example (ψ : Bool × C → ℂ) (raw : JointExtractionFault.Raw I 5) :
    JointExtractionFault.selectRaw raw
      (runHalf C (Pi.single 0 1) 0 ψ (evalHistory history.steps) (evalHistory tail.steps)) ∈
        weylSetSpan ({0, 1} : Finset I) (JointPhaseExtractionFault.extendCode C ψ) := by
  have htail : tail.coordinates = {1} := by
    simp only [TailHistory.coordinates, tail, faultPorts_ideal_prefix, faultPorts, waitGate]
    decide
  have h := extraction_tail_recovered history tail (Pi.single 0 1) 0
    (by rw [charged]; decide)
    (by rw [show ClassicalCode.minDist (C : Set W) = ⊤ from LinearCode.minDist_bot]; exact le_top)
    ψ raw
  rw [charged, htail, show ({0, 1} : Finset I) ∪ {1} = {0, 1} by decide] at h
  exact h

end AharonovBenOrExtractionFaultSetsTests
