/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.CutRepair
import FTQCLean.Stabilizer.LogicalBarrier

/-!
# Output scores limited by Schmidt rank

The scores below are conditional probabilities, with value zero on the
zero vector. They are invariant under rescaling a nonzero trajectory.
A uniform rank inequality at every cut is the only property of the
chosen test needed by the spatial converse.
-/

open Real Finset Matrix Pauli ManyBody

namespace AtomArray.Transport

variable {δ I : Type} [Fintype δ] [DecidableEq δ] {C : StabCode δ}
  {G : I → Pauli δ} {w : ℕ}

/-- Probability of the orthogonal projector test on a ray. -/
noncomputable def projectionScore (Q : QCode (δ → F2)) (z : (δ → F2) → ℂ) : ℝ :=
  let φ : EuclideanSpace ℂ (δ → F2) := WithLp.toLp 2 z
  ‖toEuclideanLin Q.projMatrix φ‖ ^ 2 / ‖φ‖ ^ 2

/-- A nonnegative score that loses a factor `exp η` for every required
ebit, with the actual Schmidt rank available as a multiplier. -/
structure RankScore (C : StabCode δ) (z : (δ → F2) → ℂ) (η Y : ℝ) : Prop where
  nonneg : 0 ≤ Y
  cut (D : Finset δ) : exp (C.cutEbits D * η) * Y ≤ cutRank D z

namespace RankScore

private theorem normalize {K : ℕ} {y p m : ℝ} (hm : 0 ≤ m)
    (h : p * y ≤ K * m) : p * (y / m) ≤ K := by
  rcases hm.eq_or_lt with he | hm
  · rw [← he, div_zero, mul_zero]
    positivity
  rw [← mul_div_assoc]
  exact (div_le_iff₀ hm).mpr h

/-- Exact code projection, with arbitrary logical amplitudes. -/
theorem code (C : StabCode δ) (z : (δ → F2) → ℂ) :
    RankScore C z (log 2) (projectionScore C.codeSpace z) := by
  refine ⟨by unfold projectionScore; positivity, fun D => ?_⟩
  rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  let φ : EuclideanSpace ℂ (δ → F2) := WithLp.toLp 2 z
  have h := C.mul_normSq_projector_le_cutRank D φ
  rw [C.projector_eq_projMatrix] at h
  exact normalize (by positivity) h

/-- Discount the score by `x` per allowed error. The number of qubits
and the degree of a qubit never occur in the discount. -/
theorem repair (hG : C.IsGeneratedBy G) (hw : ∀ i, (G i).support.card ≤ w)
    (z : (δ → F2) → ℂ) (a : ℕ) {x η : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hη : η + 6 * w * x ≤ log 2) :
    RankScore C z η (x ^ a * projectionScore (C.errorSpace a) z) := by
  refine ⟨by unfold projectionScore; positivity, fun D => ?_⟩
  have he : exp η * (1 + 3 * x) ^ (2 * w) ≤ 2 := by
    have hl : 1 + 3 * x ≤ exp (3 * x) := by linarith only [add_one_le_exp (3 * x)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _)
      (exp_pos η).le).trans ?_
    rw [← exp_natCast_mul, ← exp_add, ← le_log_iff_exp_le (by norm_num)]
    push_cast
    linarith only [hη]
  let φ : EuclideanSpace ℂ (δ → F2) := WithLp.toLp 2 z
  have h := hG.weighted_repair_le hw D φ a hx hx' (exp_pos η).le he
  dsimp only [projectionScore]
  rw [exp_natCast_mul, ← mul_div_assoc]
  exact normalize (by positivity) h

/-- Tolerance of `b` violated checks, even around an arbitrary
classically chosen target pattern. No sparsity assumption is needed. -/
theorem energy [Fintype I] [DecidableEq I] (hG : C.IsGeneratedBy G)
    (z : (δ → F2) → ℂ) (s : I → F2) (b : ℕ) {x η : ℝ}
    (hx : 0 ≤ x) (hp : 0 ≤ η) (hη : η + 2 * x ≤ log 2) :
    RankScore C z η (x ^ b * projectionScore (syndromeBand G (energyWindow s b)) z) := by
  refine ⟨by unfold projectionScore; positivity, fun D => ?_⟩
  have he : exp η * (1 + x) ^ 2 ≤ 2 := by
    have hl : 1 + x ≤ exp x := by linarith only [add_one_le_exp x]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _)
      (exp_pos η).le).trans ?_
    rw [sq, ← exp_add, ← exp_add, ← le_log_iff_exp_le (by norm_num)]
    linarith only [hη]
  let φ : EuclideanSpace ℂ (δ → F2) := WithLp.toLp 2 z
  have h := hG.weighted_syndromeBallMass_le D φ s b hx (one_le_exp_iff.mpr hp) he
  dsimp only [projectionScore]
  rw [exp_natCast_mul, ← mul_div_assoc, ← sum_syndromeMass_eq hG.isHermitian]
  exact normalize (by positivity) h

end RankScore

end AtomArray.Transport
