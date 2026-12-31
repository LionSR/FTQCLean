import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.PrivateLanes

open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.JointExtractionFault
open FTQCLean.AharonovBenOr.JointPhaseExtractionFault
open Matrix
open scoped Matrix

namespace AharonovBenOrJointPhaseExtractionFaultTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def weights : Fin 1 → (ZMod 5)ˣ := fun _ => Units.mk0 2 (by decide)
private def a : DitWord (Fin 1) 5 := fun _ => 1
private def z : DitWord (Fin 1) 5 := fun _ => 3

/- A nontrivial weight and both nonzero Weyl labels test the two signs
and the scalar phase. The equality holds with a live reference. -/
example (ψ : Bool × DitWord (Fin 1) 5 → ℂ) :
    wordAction (weightedFourierCircuit 5 weights).adjoint.op (dataWeyl a z ψ) =
      QuditPauli.phaseChar 5 2 • dataWeyl (fun _ => 4) (fun _ => 3)
        (wordAction (weightedFourierCircuit 5 weights).adjoint.op ψ) := by
  rw [inverseFourier_dataWeyl]
  have hx : inverseShift weights z = (fun _ => 4) := by
    funext i
    change (3 : ZMod 5) / 2 = 4
    exact (div_eq_iff (by decide : (2 : ZMod 5) ≠ 0)).2 (by decide)
  have hp : inversePhase weights a = (fun _ => 3) := by decide
  have hc : -(z ⬝ᵥ a) = 2 := by decide
  rw [hx, hp, hc]

/- A fault on a disjoint coordinate can use the full unit of phase
headroom. Neither weighted rotation nor the record changes this weight. -/
example : hammingNorm ((Pi.single 0 1 : DitWord (Fin 2) 5) + Pi.single 1 1) = 2 := by decide

private def nodes (i : Fin 3) : ZMod 5 := i.val + 1
private theorem nodes_injective : Function.Injective nodes := by decide
private noncomputable def C := reedSolomon nodes 1
private def impossible : DitWord (Fin 3) 5 := Pi.single 0 1

private theorem impossible_not_code : impossible ∉ C := by
  intro h
  have hw : hammingNorm impossible = 1 := hammingNorm_single 0 one_ne_zero
  have h0 : impossible ≠ 0 := by decide
  have hdist := card_lt_hammingNorm_add_of_mem_reedSolomon nodes_injective
    (show impossible ∈ reedSolomon nodes 1 from h) h0
  rw [hw] at hdist
  simp at hdist

/- An impossible first report has exactly zero amplitude for every
logical/reference component, with no conditioning or division. -/
example (ψ : Bool × DitWord (Fin 3) 5 → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C) :
    idealDitBranch C impossible (dataWeyl 0 (Pi.single 1 2) ψ) = 0 := by
  have hr : ((2 * hammingNorm (0 : DitWord (Fin 3) 5) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (C : Set (DitWord (Fin 3) 5)) := by
    exact reedSolomon_correctable_radius nodes nodes_injective
      (by decide : 1 ≤ 1) (by decide) (by decide)
  rw [idealDitBranch_dataWeyl C impossible 0 _ ψ hψ hr]
  have hzero : syndromeTarget C.toAddSubgroup (impossible - 0) = 0 := by
    have h : impossible - 0 ∉ C.toAddSubgroup := by
      rw [sub_zero]
      exact impossible_not_code
    exact ite_eq_right h
  rw [hzero, zero_smul]

end AharonovBenOrJointPhaseExtractionFaultTests
