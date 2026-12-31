import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.JointExtractionFault

open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.JointExtractionFault
open FTQCLean.AharonovBenOr.FeedbackGate
open Matrix
open scoped Matrix

namespace AharonovBenOrJointExtractionFaultTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev I := Fin 2

private def cut : Cut I := ⟨[], 0, 0, [(0, 1), (1, 0), (1, 1)]⟩

private def portLabels : RepeatedExtraction.Site I I → ZMod 5
  | (none, 0) => 1
  | (some 0, 0) => 2
  | _ => 0

private def P : QuditPauli 5 (RepeatedExtraction.Site I I) := ⟨portLabels, portLabels, 0⟩

private theorem hP : P.support ⊆ cut.ports := by decide

private def input : Input I 5 := fun s => if s.1 = none then 1 else 2

/- At the cut the data dit is 1 and the just-coupled report dit is 3.
The two nonzero Z labels therefore give 1 + 2 * 3 = 2 in F_5.
The shift on the data port is also visible in the later report. -/
example : afterFault cut (QuditPauli.toMatrix P) (shiftedExtraction cut 1 2 input) input =
    QuditPauli.phaseChar 5 2 := by
  have ha : P.x (none, cut.wire) = 1 := by decide
  have hb : P.x (some cut.report, cut.wire) = 2 := by decide
  have hd : P.z ⬝ᵥ schedulePerm (RepeatedExtraction.extractionSchedule cut.through) input =
      (2 : ZMod 5) := by decide
  rw [weyl_extraction_entry cut P hP, ha, hb, ite_eq_left rfl, hd]
  have hp : P.phase = 0 := rfl
  rw [hp, AddChar.map_zero_eq_one, one_mul]

example : shiftedExtraction cut 1 2 input (none, 0) = 2 ∧
    shiftedExtraction cut 1 2 input (some 0, 0) = 0 ∧
    shiftedExtraction cut 1 2 input (some 1, 0) = 4 := by decide

private def otherRaw : Raw I 5 := fun _ _ => 1

/- Two contributions to the same fixed record cancel coherently for
an arbitrary joint ket. The distinct raw record is excluded. -/
example (C : LinearCode (ZMod 5) I) (ψ : Bool × C → ℂ) :
    let v := rawContribution C 1 0 0 ψ 0 1 1
    let w := rawContribution C 1 0 0 ψ otherRaw 1 1
    selectRaw 0 (v + w - v) = 0 := by
  dsimp only
  have h : otherRaw ≠ 0 := by decide
  simp [selectRaw_contribution, h]

private abbrev J := Fin 3
private def nodes (i : J) : ZMod 5 := i.val + 1
private theorem nodes_injective : Function.Injective nodes := by decide
private def cut3 : Cut J :=
  ⟨[], 0, 0, [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]⟩
private theorem cut3_nodup : cut3.visits.Nodup := by decide
private theorem cut3_all (v : J × J) : v ∈ cut3.visits := by
  obtain ⟨j, i⟩ := v
  fin_cases j <;> fin_cases i <;> decide

private def order : List J := [0, 1, 2]
private theorem order_nodup : order.Nodup := by decide
private theorem order_all (i : J) : i ∈ order := by fin_cases i <;> decide

/- In the full composed basis action the fault's data shift is 1, but
the decoder for its own lane sees the directly faulted target shift 2.
Every other coordinate is restored by the compiled terminal gates. -/
example (c : reedSolomon nodes 1) (t : J → reedSolomon nodes 1) :
    terminal (reedSolomon nodes 1) 1 order 0
      (shiftedExtraction cut3 1 2 (inputBasis 0 c (t - fun _ => c))) =
    PrivateReports.reported (reedSolomon nodes 1) 1
      (((c.val + Pi.single 0 (-1)), 0), observedReports cut3 1 2 0 t) := by
  have he : hammingNorm (0 : DitWord J 5) + 1 ≤ 1 := by simp
  have hres : dataResidue cut3 (1 : ZMod 5) 2 = -1 := by decide
  rw [recovered_basis cut3 1 2 cut3_nodup cut3_all nodes nodes_injective
    (by decide : 1 ≤ 1) (by decide) (by decide) 0 0 he order order_nodup order_all c t, hres]
  rfl

end AharonovBenOrJointExtractionFaultTests
