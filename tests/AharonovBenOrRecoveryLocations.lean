import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FourierFaults

open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.RecoveryFaultLocations
open FTQCLean.AharonovBenOr.JointPhaseExtractionFault
open FTQCLean.AharonovBenOr.RecoveryLaneFault
open FTQCLean.AharonovBenOr.JointExtractionFault
open Matrix

namespace AharonovBenOrRecoveryLocationsTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev I := Fin 1
private def C : LinearCode (ZMod 5) I := ⊥
private def clockOrder : List I := [0]

private def exchangeGate : FeedbackGate (CoordinateRecovery.Site I) 5 :=
  (CoordinateRecovery.laneSchedule (p := 5) (0 : I))[5]'(by decide)

/- The first conditional-difference gate in the actual exchange code
touches the rejection, data and work ports of its resident lane. -/
example : exchangeGate.ports = {(0, .reject), (0, .data), (0, .work)} := by decide

private def rawWait : TailLocation C 0 clockOrder :=
  .finalWait (PrivateReports.rawSite (p := 5) 0 0)

/- A wait on a raw dit has its own address, including after every
compiler and exchange gate has executed. -/
example : rawWait.stage = .wait ∧ rawWait.gate.ports = {PrivateReports.rawSite 0 0} :=
  ⟨rfl, rfl⟩

private def otherRaw : Raw I 5 := fun _ _ => 1

/- The intact zero report has zero amplitude in a different raw
branch, with arbitrary complex data/reference amplitudes. -/
example (ψ : Bool × DitWord I 5 → ℂ) :
    selectRaw otherRaw (dataSpectator ψ (intactSpectator C 0 0 0)) = 0 := by
  rw [← atRaw_dataSpectator]
  funext ⟨r, y⟩
  classical
  have hraw (x : DitWord I 5) :
      PrivateReports.readRaw (PrivateReports.reported C 0 ((x, 0), 0)) = 0 := rfl
  have hn : (0 : Raw I 5) ≠ otherRaw := by decide
  change (if PrivateReports.readRaw y = otherRaw then
    (atRaw C 0 0 0) ψ (r, y) else 0) = 0
  by_cases hy : PrivateReports.readRaw y = otherRaw
  · rw [ite_eq_left hy]
    change (if y = PrivateReports.reported C 0 ((readData y, 0), 0) then
      ψ (r, readData y) else 0) = 0
    apply ite_eq_right
    intro hy'
    rw [hy', hraw] at hy
    exact hn hy
  · exact ite_eq_right hy

private def shiftRaw : QuditPauli 5 (PrivateReports.Site I 5) :=
  ⟨Pi.single (PrivateReports.rawSite 0 0) 1, 0, 0⟩

private noncomputable def zeroOutput : Output I 5 :=
  PrivateReports.reported C 0 ((0, 0), 0)

private theorem shiftRaw_supported : QuditPauli.toMatrix shiftRaw ∈
    ManyBody.supportedOperators (fun _ : PrivateReports.Site I 5 => ZMod 5) rawWait.gate.ports := by
  have h : shiftRaw.support ⊆ rawWait.gate.ports := by
    intro s hs
    change s ∈ {PrivateReports.rawSite (p := 5) (0 : I) 0}
    by_contra hn
    have hne : s ≠ PrivateReports.rawSite (p := 5) (0 : I) 0 := fun he =>
      hn (Finset.mem_singleton.mpr he)
    simp only [GenPauli.mem_support, shiftRaw, Pi.single_eq_of_ne hne, Pi.zero_apply, ne_eq,
      not_true_eq_false, or_self] at hs
  exact (GenPauli.isSupportedOn_toMatrix (QuditPauli.phaseChar 5) shiftRaw).mono h

/- The one-port final wait fault changes the actual raw record. Its
new branch retains the exact complex input amplitude at either
reference label. -/
example (ψ : Bool × DitWord I 5 → ℂ) (r : Bool) :
    selectRaw otherRaw (outputAction (QuditPauli.toMatrix shiftRaw)
      (dataSpectator ψ (intactSpectator C 0 0 0))) (r, zeroOutput + shiftRaw.x) =
      ψ (r, 0) := by
  classical
  have h : PrivateReports.readRaw (zeroOutput + shiftRaw.x) = otherRaw := by
    funext j i
    fin_cases j
    fin_cases i
    change zeroOutput (PrivateReports.rawSite 0 0) +
      (Pi.single (PrivateReports.rawSite (p := 5) (0 : I) 0) 1 : Output I 5)
        (PrivateReports.rawSite (0 : I) 0) = 1
    rw [Pi.single_eq_same]
    rfl
  change (if PrivateReports.readRaw (zeroOutput + shiftRaw.x) = otherRaw then
    (QuditPauli.toMatrix shiftRaw).mulVec
      (fun y => dataSpectator ψ (intactSpectator C 0 0 0) (r, y)) (zeroOutput + shiftRaw.x)
    else 0) = _
  rw [ite_eq_left h, pauli_mulVec, add_sub_cancel_right]
  change (QuditPauli.phaseChar 5 0 * QuditPauli.phaseChar 5 (0 ⬝ᵥ zeroOutput)) *
    dataSpectator ψ (intactSpectator C 0 0 0) (r, zeroOutput) = ψ (r, 0)
  rw [zero_dotProduct, AddChar.map_zero_eq_one, one_mul, one_mul]
  change ψ (r, 0) * (if (outputSplit zeroOutput).2 = (outputSplit zeroOutput).2 then 1 else 0) = _
  rw [ite_eq_left rfl, mul_one]

private def weights : I → (ZMod 5)ˣ := fun _ => Units.mk0 2 (by decide)

/- A zero local Kraus term on either actual native onsite factor gives
a zero coherent branch, including with an arbitrary reference. -/
example (d : FourierDirection) (ψ : Bool × DitWord I 5 → ℂ) :
    wordAction (fourierReplacement d weights 0 0) ψ = 0 := by
  have hm : fourierReplacement d weights 0 0 = 0 := by
    ext y x
    rw [fourierReplacement, Matrix.piKronecker_apply]
    rw [show (Finset.univ : Finset I) = {0} by decide, Finset.prod_singleton,
      Function.update_self]
    exact (Matrix.zero_apply y x).symm
  rw [hm]
  funext ⟨r, x⟩
  change (0 : Matrix (DitWord I 5) (DitWord I 5) ℂ).mulVec (fun y => ψ (r, y)) x = 0
  rw [Matrix.zero_mulVec, Pi.zero_apply]

end AharonovBenOrRecoveryLocationsTests
