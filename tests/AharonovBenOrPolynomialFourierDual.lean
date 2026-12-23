import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialFourierDual

open scoped Polynomial Matrix
open FTQCLean.AharonovBenOr Matrix Polynomial

namespace AharonovBenOrPolynomialFourierDualTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def nodes (i : Fin 4) : ZMod 5 := i.val + 1

private theorem nodes_inj : Function.Injective nodes := by
  decide

private theorem nodes_ne_zero : ∀ i, nodes i ≠ 0 := by
  decide

private noncomputable def W : Matrix (Fin 4 → ZMod 5) (Fin 4 → ZMod 5) ℂ :=
  (weightedFourierCircuit 5 (polynomialFourierWeights 5 nodes nodes_inj nodes_ne_zero)).op

private def offSupport : Fin 4 → ZMod 5 := Pi.single 0 1

private theorem offSupport_not_mem : offSupport ∉ reedSolomon nodes 3 := by
  intro h
  have hn : offSupport ≠ 0 := by
    intro he
    have := congrFun he 0
    simp [offSupport] at this
  have hh := card_lt_hammingNorm_add_of_mem_reedSolomon nodes_inj h hn
  rw [show hammingNorm offSupport = 1 by exact hammingNorm_single 0 one_ne_zero,
    Fintype.card_fin] at hh
  omega

/- Degree one on four sites rotates to degree two. The word of weight one
lies outside that support and has exactly zero amplitude. -/
example : (W.mulVec (polynomialLabelKet nodes nodes_ne_zero 1 1)) offSupport = 0 := by
  unfold W
  rw [polynomialFourier_labelKet_apply nodes nodes_inj nodes_ne_zero (by decide)]
  exact ite_eq_right offSupport_not_mem

private noncomputable def constFiber :
    PolyFiber (ZMod 5) (Fintype.card (Fin 4) - 1 - 1) 2 :=
  ⟨⟨Polynomial.C 2, Polynomial.mem_degreeLT.mpr
    (Polynomial.degree_C_le.trans_lt (by rw [Fintype.card_fin]; decide))⟩, by simp⟩

/- A nonzero logical label gives the positive character. In characteristic
five that character can be distinguished from the negative exponent. -/
example :
    (W.mulVec (polynomialLabelKet nodes nodes_ne_zero 1 1))
        (fun i => constFiber.poly.eval (nodes i)) =
      (((Real.sqrt 5 : ℝ) : ℂ)⁻¹ * QuditPauli.phaseChar 5 2) *
        polynomialLabelKet nodes nodes_ne_zero (Fintype.card (Fin 4) - 1 - 1) 2
          (fun i => constFiber.poly.eval (nodes i)) := by
  have h := polynomialFourier_labelKet_eval nodes nodes_inj nodes_ne_zero
    (d := 1) (by rw [Fintype.card_fin]; decide) 1 constFiber
  change _ = (Qudit.fourier 5) 2 1 * _
  exact h

example : QuditPauli.phaseChar 5 (2 : ZMod 5) ≠ QuditPauli.phaseChar 5 (-2 : ZMod 5) := by
  intro h
  exact (by decide : (2 : ZMod 5) ≠ -2) (QuditPauli.phaseChar_injective 5 h)

/- The complementary zero-label ancillas supply the two distinct SUM
target codes used at the paper's block length m = 3d + 1. -/
example :
    W.mulVec (polynomialLabelKet nodes nodes_ne_zero 2 0) =
      syndromeTarget (reedSolomon nodes 2).toAddSubgroup :=
  polynomialFourier_zeroLabel_twiceDegree_eq_target nodes nodes_inj nodes_ne_zero (d := 1)
    (by decide)

example :
    W.mulVec (polynomialLabelKet nodes nodes_ne_zero 1 0) =
      syndromeTarget (reedSolomon nodes 3).toAddSubgroup :=
  polynomialFourier_zeroLabel_eq_twiceDegree_target nodes nodes_inj nodes_ne_zero (d := 1)
    (by decide)

/- The rotated target contains the nonzero constant word. The original
zero-label C₂ excludes it. These two codes give different raw cosets even
for one of the ideal data basis words. -/
example :
    (fun _ : Fin 4 => (1 : ZMod 5)) ∈ reedSolomon nodes 3 ∧
      (fun _ : Fin 4 => (1 : ZMod 5)) ∉ zeroLabelCode nodes nodes_ne_zero 1 := by
  constructor
  · exact mem_reedSolomon.mpr ⟨Polynomial.C 1, by simp, fun _ => by simp⟩
  · intro h
    obtain ⟨g, hg, hg0, he⟩ := (mem_zeroLabelCode nodes nodes_ne_zero).mp h
    have hgdeg : g.degree < Fintype.card (Fin 4) :=
      (Polynomial.degree_le_of_natDegree_le hg).trans_lt (by decide)
    have hconst : (Polynomial.C (1 : ZMod 5)).degree < Fintype.card (Fin 4) := by simp
    have hh := sum_zeroWeight_eval nodes nodes_inj g hgdeg
    have hc := sum_zeroWeight_eval nodes nodes_inj (Polynomial.C 1) hconst
    rw [hg0] at hh
    simp only [he, Polynomial.eval_C, mul_one] at hh hc
    exact zero_ne_one (hh.symm.trans hc)


end AharonovBenOrPolynomialFourierDualTests
