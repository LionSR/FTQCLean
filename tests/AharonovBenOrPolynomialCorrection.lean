import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialCorrection

open scoped Matrix
open Matrix FTQCLean.ReversibleArithmetic FTQCLean.AharonovBenOr

namespace AharonovBenOrPolynomialCorrectionTests

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev Word := Fin 7 → ZMod 11
private abbrev Joint := Bool × Word

private def nodes (i : Fin 7) : ZMod 11 := i.val + 1
private theorem nodes_inj : Function.Injective nodes := by decide
private theorem nodes_ne_zero : ∀ i, nodes i ≠ 0 := by decide

private noncomputable def weights : Fin 7 → (ZMod 11)ˣ :=
  polynomialFourierWeights 11 nodes nodes_inj nodes_ne_zero

private def error : Word := Pi.single 0 1
private theorem error_weight : hammingNorm error = 1 := hammingNorm_single _ one_ne_zero

private noncomputable def bellWeight : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private def label (r : Bool) : ZMod 11 := if r then 1 else 0

private noncomputable def bellLogical (s : Bool × ZMod 11) : ℂ :=
  if s.2 = label s.1 then bellWeight else 0

private noncomputable def bellEncoded : Joint → ℂ :=
  polynomialJointKet nodes nodes_ne_zero 2 bellLogical

private noncomputable def corrected : (Joint × Word) × Word → ℂ :=
  (coherentPolynomialCorrection weights (reedSolomon nodes 3) (reedSolomon nodes 5)).mulVec
    ((forwardMatrix (dataTranslation error)).mulVec ((referencePhaseError error).mulVec bellEncoded))

private theorem hdit : 2 * hammingNorm error ≤ 2 * 2 := by rw [error_weight]; decide
private theorem hphase : 2 * hammingNorm error ≤ 2 := by rw [error_weight]

private theorem bellEncoded_atLabel (r : Bool) :
    bellEncoded (r, fun _ => label r) =
      bellWeight * syndromeAmplitude (zeroLabelCode nodes nodes_ne_zero 2).toAddSubgroup := by
  simp only [bellEncoded, polynomialJointKet, bellLogical, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, polynomialLabelKet]
  rw [show ((fun _ : Fin 7 => label r) - (fun _ => label r)) = 0 from sub_self _]
  rw [syndromeTarget, ite_eq_left ((zeroLabelCode nodes nodes_ne_zero 2).toAddSubgroup.zero_mem)]

/- The two halves preserve the off-diagonal entry between reference/data
labels 0 and 1 after both raw registers are discarded. -/
example :
    (Matrix.partialTraceRight (Matrix.partialTraceRight
      (Matrix.vecMulVec corrected (star corrected)))) (false, fun _ => 0) (true, fun _ => 1) ≠ 0 := by
  have htrace :
      Matrix.partialTraceRight (Matrix.partialTraceRight (Matrix.vecMulVec corrected (star corrected))) =
        Matrix.vecMulVec bellEncoded (star bellEncoded) :=
    coherentPolynomialCorrection_encoded_trace nodes nodes_inj nodes_ne_zero
      (d := 2) (by decide) error error bellLogical hdit hphase
  rw [htrace, Matrix.vecMulVec_apply, Pi.star_apply]
  change bellEncoded (false, fun _ => label false) *
    star (bellEncoded (true, fun _ => label true)) ≠ 0
  rw [bellEncoded_atLabel, bellEncoded_atLabel]
  let C := (zeroLabelCode nodes nodes_ne_zero 2).toAddSubgroup
  have hbell : bellWeight ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have htarget : syndromeAmplitude C ≠ 0 := by
    have hC : 0 < Nat.card C := Nat.card_pos
    unfold syndromeAmplitude
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hC)))
  exact mul_ne_zero (mul_ne_zero hbell htarget) (star_ne_zero.mpr (mul_ne_zero hbell htarget))

/- Zero in the dit record is incompatible with the injected shift,
so this raw branch vanishes regardless of the phase record. -/
example (a : Joint) (rz : Word) : corrected ((a, rz), 0) = 0 := by
  have hcoh :
      corrected =
        fun out => (bellEncoded out.1.1 * syndromeTarget (reedSolomon nodes 5).toAddSubgroup
          (out.1.2 - weightedFourierPhaseShift 11 weights error)) *
          syndromeTarget (reedSolomon nodes 3).toAddSubgroup (out.2 - error) :=
    coherentPolynomialCorrection_encoded nodes nodes_inj nodes_ne_zero
      (d := 2) (by decide) error error bellLogical hdit hphase
  have hnot : 0 - error ∉ (reedSolomon nodes 3).toAddSubgroup := by
    intro h
    have hn : (0 - error : Word) ≠ 0 := by
      intro hh
      have h0 := congrFun hh 0
      simp [error] at h0
    have hdist := card_lt_hammingNorm_add_of_mem_reedSolomon nodes_inj h hn
    rw [zero_sub, hammingNorm_neg, error_weight, Fintype.card_fin] at hdist
    omega
  rw [hcoh]
  change _ * syndromeTarget (reedSolomon nodes 3).toAddSubgroup (0 - error) = 0
  have hzero : syndromeTarget (reedSolomon nodes 3).toAddSubgroup (0 - error) = 0 :=
    ite_eq_right hnot
  rw [hzero, mul_zero]

end AharonovBenOrPolynomialCorrectionTests
