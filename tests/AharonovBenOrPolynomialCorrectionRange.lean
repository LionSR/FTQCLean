import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialCorrectionRange

open scoped Matrix ComplexOrder
open Matrix FTQCLean.AharonovBenOr

namespace AharonovBenOrPolynomialCorrectionRangeTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev Word := Fin 4 → ZMod 5
private abbrev Joint := Bool × Word

private def nodes (i : Fin 4) : ZMod 5 := i.val + 1
private theorem nodes_inj : Function.Injective nodes := by decide
private theorem nodes_ne_zero : ∀ i, nodes i ≠ 0 := by decide

private noncomputable def c := polynomialFourierWeights 5 nodes nodes_inj nodes_ne_zero
private noncomputable def C := reedSolomon nodes 2
private noncomputable def D := reedSolomon nodes 3
private def raw : Word := Pi.single 0 1

private theorem raw_ne_zero : raw ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [raw] at this

private theorem raw_not_mem : raw ∉ D := by
  intro h
  have hdist := card_lt_hammingNorm_add_of_mem_reedSolomon nodes_inj h raw_ne_zero
  rw [show hammingNorm raw = 1 from hammingNorm_single 0 one_ne_zero, Fintype.card_fin] at hdist
  omega

/- The phase check has guaranteed radius zero at this block length.
Its table selects a nonzero leader on a raw word of a nontrivial coset. -/
example : correctionLeader D raw ≠ 0 := by
  intro h
  have hs := correctionLeader_same_coset D raw
  rw [h, sub_zero] at hs
  exact raw_not_mem hs

/- A uniformly supported input to the rotated SUM has a nonzero branch
for that same raw word. The table need not reject it. -/
example : (coherentDitCorrection D).mulVec (fun _ : Joint => 1) ((false, 0), raw) ≠ 0 := by
  rw [coherentDitCorrection_slice, ite_eq_left D.zero_mem, mul_one]
  have hn : 0 < Nat.card D.toAddSubgroup := Nat.card_pos
  exact Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn)))

private noncomputable def input : Joint → ℂ :=
  fun s => if s = (false, 0) ∨ s = (true, raw) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

/- The data and reference of this input cannot be written as a product
ket. Both diagonal entries are nonzero and the cross entries vanish. -/
example : ¬ ∃ v : Bool → ℂ, ∃ w : Word → ℂ, ∀ r x, input (r, x) = v r * w x := by
  rintro ⟨v, w, h⟩
  have h00 : v false * w 0 ≠ 0 := by rw [← h]; simp [input]
  have h11 : v true * w raw ≠ 0 := by rw [← h]; simp [input]
  have h01 : v false * w raw = 0 := by rw [← h]; simp [input, raw_ne_zero]
  exact (mul_ne_zero (left_ne_zero_of_mul h00) (right_ne_zero_of_mul h11)) h01

/- The unconditional output for the entangled positive input factors
through the joint encoder, with a positive logical witness. -/
example :
    ∃ σ : Matrix (Bool × ZMod 5) (Bool × ZMod 5) ℂ, σ.PosSemidef ∧
      unconditionalPolynomialRecovery c C D (vecMulVec input (star input)) =
        polynomialJointEncoderMatrix nodes nodes_ne_zero 1 * σ *
          (polynomialJointEncoderMatrix nodes nodes_ne_zero 1)ᴴ := by
  obtain ⟨σ, hσ, hp⟩ := unconditionalPolynomialRecovery_encoded_range
    nodes nodes_inj nodes_ne_zero (d := 1) (by decide) (vecMulVec input (star input))
  exact ⟨σ, hp (Matrix.posSemidef_vecMulVec_self_star input), hσ⟩

end AharonovBenOrPolynomialCorrectionRangeTests
