import FTQCLean.FT.AharonovBenOr.CoherentTwoHalfRecords

/-! Regressions for two physical recovery bases with marked extraction and report faults. -/

open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.JointExtractionFault
open FTQCLean.AharonovBenOr.JointPhaseExtractionFault
open FTQCLean.AharonovBenOr.RecoveryFaultLocations
open FTQCLean.AharonovBenOr.RecoveryFaultSets
open FTQCLean.AddressedFaultSupport
open Matrix

namespace AharonovBenOrDualExtractionFaultSetsTests

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev I := Fin 7
private abbrev W := Word I 11
private abbrev Wire := RepeatedExtraction.Site I I
private abbrev Port := PrivateReports.Site I 11

private def nodes : W := fun i => ((i.val + 1 : ℕ) : ZMod 11)
private theorem nodes_injective : Function.Injective nodes := by decide
private theorem nodes_nonzero : ∀ i, nodes i ≠ 0 := by decide

private def plan : Schedule I where
  visits := (List.finRange 7).product (List.finRange 7)
  visits_nodup := by decide
  all_visits := by decide
  order := List.finRange 7
  order_nodup := by decide
  all_lanes := by decide

private def sumGate (v : I × I) : Gate (fun _ : Wire => ZMod 11) :=
  FeedbackGate.addressed (RepeatedExtraction.extractionGate v)

private noncomputable def extractionStep (cut v : I × I) (a : ZMod 11) :
    Step (fun _ : Wire => ZMod 11) :=
  if cut = v then
    let G := FeedbackGate.addressed (FeedbackGate.shift ((none, v.2) : Wire) a)
    let h : G.ports ⊆ (sumGate v).ports := by
      change ({(none, v.2)} : Finset Wire) ⊆ {(none, v.2), (some v.1, v.2)}
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    .replaced (sumGate v) G.op
      (ManyBody.supportedOperators_mono (X := fun _ : Wire => ZMod 11) h G.supported)
  else .ideal (sumGate v)

private noncomputable def extraction (cut : I × I) (a : ZMod 11) : ExtractionHistory plan 11 :=
  ⟨plan.visits.map (fun v => extractionStep cut v a), by
    rw [RepeatedExtraction.addressedExtraction, RepeatedExtraction.extractionSchedule,
      List.map_map, List.map_map]
    apply List.map_congr_left
    intro v _
    dsimp [Function.comp_def, extractionStep, sumGate]
    split <;> rfl⟩

private noncomputable def tail (C : LinearCode (ZMod 11) I) (q : ℕ) (s : Port) :
    TailHistory C q plan.order [s] :=
  let G := FeedbackGate.addressed (FeedbackGate.shift s 1)
  ⟨(tailGates C q plan.order).map Step.ideal ++ [.replaced (waitGate s) G.op G.supported], by
    simp only [tailWithWaits, List.map_append, List.map_map, Function.comp_def, Step.gate,
      List.map_cons, List.map_nil, List.map_id_fun', id_eq]⟩

private theorem tail_coords (C : LinearCode (ZMod 11) I) (q : ℕ) (j i : I) :
    (tail C q (PrivateReports.rawSite j i)).coordinates = {j} := by
  simp [TailHistory.coordinates, tail, faultPorts_ideal_prefix, faultPorts, waitGate,
    PrivateReports.rawSite]

private noncomputable def HX := extraction (0, 0) 1
private noncomputable def HZ := extraction (1, 0) 2
private noncomputable def TX := tail (reedSolomon nodes 3) 2 (PrivateReports.rawSite 0 2)
private noncomputable def TZ := tail (reedSolomon nodes 5) 1 (PrivateReports.rawSite 1 3)

private theorem hx : HX.coordinates = {0} := by
  simp only [HX, ExtractionHistory.coordinates, extraction, plan]
  decide

private theorem hz : HZ.coordinates = {0} := by
  simp only [HZ, ExtractionHistory.coordinates, extraction, plan]
  decide

private theorem tx : TX.coordinates = {0} := tail_coords _ _ _ _
private theorem tz : TZ.coordinates = {1} := tail_coords _ _ _ _

private def e : W := Pi.single 2 1
private def z : W := Pi.single 0 1

/- The incoming phase and both extraction errors overlap. An extra
second-tail wait at coordinate 1 changes the bound only at the output. -/
example (ψ : Bool × ZMod 11 → ℂ) (rawX rawZ : Raw I 11) :
    let c := polynomialFourierWeights 11 nodes nodes_injective nodes_nonzero
    let v := polynomialJointKet nodes nodes_nonzero 2 ψ
    let ψ' : Bool × reedSolomon nodes 3 → ℂ := fun y => dataWeyl 0 z v (y.1, y.2.val)
    let w := selectRaw rawX (runHalf (reedSolomon nodes 3) e 0 ψ'
      (evalHistory HX.steps) (evalHistory TX.steps))
    selectRaw rawZ (dualHalfRun HZ TZ c 0 (keepEarlierPorts w)) ∈
      stitchedWeylSpan ({0, 1} : Finset I) v := by
  intro c v ψ' w
  have h := stitched_polynomial_extraction_tails nodes nodes_injective nodes_nonzero
    (d := 2) (by decide) HX TX HZ TZ e z 0 0
    (by rw [hx]; decide) (by rw [hx, tx, hz]; decide) ψ rawX rawZ
  rw [hx, tx, hz, tz] at h
  exact h

/- If the second extraction faults at a different coordinate, the
published phase radius one no longer covers this support combination. -/
example : ¬ phaseBudget ((HX.coordinates ∪ TX.coordinates) ∪ {1}) z ≤ 2 / 2 := by
  rw [hx, tx]
  decide

/- Check the sign and inverse weight of the forward phase-to-shift map
over an odd prime with a weight different from one. -/
example : weightedFourierPhaseShift 11 (fun _ : I => Units.mk0 3 (by decide)) z 0 = 7 := by
  change (-(1 : ZMod 11) / 3) = 7
  apply (div_eq_iff (show (3 : ZMod 11) ≠ 0 by decide)).mpr
  decide

/- Moving the first final selector to the end is exact, with both
native extraction schedules and both faulty report tails present. -/
example (ψ : Bool × ZMod 11 → ℂ) (rX rZ : Raw I 11) :
    let c := polynomialFourierWeights 11 nodes nodes_injective nodes_nonzero
    let v := polynomialJointKet nodes nodes_nonzero 2 ψ
    let w := runHalf (reedSolomon nodes 3) e 0
      (fun y => dataWeyl 0 z v (y.1, y.2.val)) (evalHistory HX.steps) (evalHistory TX.steps)
    selectBothFinal rX rZ (dualHalfRun HZ TZ c 0 (keepEarlierPorts w)) =
      selectRaw rZ (dualHalfRun HZ TZ c 0 (keepEarlierPorts (selectRaw rX w))) := by
  intro c v w
  exact selectBothFinal_dualHalfRun HZ TZ c 0 rX rZ w

open Classical in
/- Test the actual second fiber on arbitrary quantum amplitudes that
need not be vectors of the rotated code or have a product reference. -/
example (w : (Bool × OtherPorts I 11) × W → ℂ) (rZ : Raw I 11) :
    let c := polynomialFourierWeights 11 nodes nodes_injective nodes_nonzero
    ∃ E : Matrix (Output I 11) (Output I 11) ℂ,
      selectRaw rZ (dualHalfRun HZ TZ c 0 w) =
        ∑ v : TZ.coordinates → W, phaseFiberTerm c E rZ (plugRecord TZ.coordinates rZ v)
          (dualPrefix (reedSolomon nodes 5) 1 HZ c 0 w) := by
  intro c
  obtain ⟨E, _, h⟩ := dualHalfRun_recordFiber HZ TZ c 0
  exact ⟨E, h w rZ⟩

/- The two histories in a retained cross operator can have unrelated
quantum data and reference labels. Discarding the old workspace can
remove distinct final-readout labels without dephasing predecessors. -/
example (rX rZ rZ' : Raw I 11)
    (w v : (Bool × OtherPorts I 11) × Output I 11 → ℂ)
    (u : OtherPorts I 11) (x y : Output I 11) (h : rX ≠ 0) :
    selectBothFinal rX rZ w ((true, u), x) * star (selectBothFinal 0 rZ' v ((false, u), y)) = 0 :=
  selectBothFinal_cross_eq_zero rX 0 rZ rZ' h w v true false u x y

open Classical in
example (rZ rZ' : Raw I 11) (w v : (Bool × OtherPorts I 11) × Output I 11 → ℂ)
    (x y : Output I 11) :
    (∑ u : OtherPorts I 11, selectRaw rZ w ((true, u), x) *
      star (selectRaw rZ' v ((false, u), y))) =
      ∑ rX : Raw I 11, ∑ u : OtherPorts I 11,
        selectBothFinal rX rZ w ((true, u), x) *
        star (selectBothFinal rX rZ' v ((false, u), y)) :=
  traceEarlier_selectRaw_cross rZ rZ' w v true false x y

end AharonovBenOrDualExtractionFaultSetsTests
