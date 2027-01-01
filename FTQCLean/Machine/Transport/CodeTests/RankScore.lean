/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import FTQCLean.Stabilizer.Hilbert.Recovery.CutRepair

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

/-- Both error mechanisms may occur in the same coherent branch.
The discount factors are free parameters, so a bias towards one
type of damage can be used without weakening the other endpoint. -/
theorem faults [Fintype I] [DecidableEq I]
    (hG : C.IsGeneratedBy G) (hw : ∀ i, (G i).support.card ≤ w)
    (z : (δ → F2) → ℂ) (s : I → F2) (a b : ℕ) {x y η : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hη : η + 6 * w * x + 2 * y ≤ log 2) :
    RankScore C z η (x ^ a * y ^ b *
      projectionScore (syndromeBand G (faultWindow G s a b)) z) := by
  refine ⟨by unfold projectionScore; positivity, fun D => ?_⟩
  have he : exp η * (1 + 3 * x) ^ (2 * w) * (1 + y) ^ 2 ≤ 2 := by
    have hl : 1 + 3 * x ≤ exp (3 * x) := by linarith only [add_one_le_exp (3 * x)]
    have hr : 1 + y ≤ exp y := by linarith only [add_one_le_exp y]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _)
      (exp_pos η).le) (pow_le_pow_left₀ (by positivity) hr _) (by positivity)
        (by positivity)).trans ?_
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add,
      ← le_log_iff_exp_le (by norm_num)]
    push_cast
    linarith only [hη]
  let φ : EuclideanSpace ℂ (δ → F2) := WithLp.toLp 2 z
  have h := hG.weighted_faultBand_le hw D φ s a b hx hx' hy hy' (exp_pos η).le he
  dsimp only [projectionScore]
  rw [exp_natCast_mul, ← mul_div_assoc]
  exact normalize (by positivity) h

/-- Discount the score by `x` per allowed error. The number of qubits
and the degree of a qubit never occur in the discount. -/
theorem repair (hG : C.IsGeneratedBy G) (hw : ∀ i, (G i).support.card ≤ w)
    (z : (δ → F2) → ℂ) (a : ℕ) {x η : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hη : η + 6 * w * x ≤ log 2) :
    RankScore C z η (x ^ a * projectionScore (C.errorSpace a) z) := by
  classical
  obtain ⟨J, hJ⟩ := hG.exists_basis_subset
  let M (j : J) := G j
  have hm : C.IsGeneratedBy M := hJ.isGeneratedBy
  rw [hm.errorSpace_eq_band, ← faultWindow_no_checks]
  simpa only [pow_zero, mul_one] using faults hm (w := w) (fun _ => hw _) z 0 a 0
    hx hx' le_rfl zero_le_one (by simpa using hη : η + 6 * w * x + 2 * 0 ≤ log 2)

/-- Tolerance of `b` violated checks, even around an arbitrary
classically chosen target pattern. No sparsity assumption is needed. -/
theorem energy [Fintype I] [DecidableEq I] (hG : C.IsGeneratedBy G)
    (z : (δ → F2) → ℂ) (s : I → F2) (b : ℕ) {x η : ℝ}
    (hx : 0 ≤ x) (hp : 0 ≤ η) (hη : η + 2 * x ≤ log 2) :
    RankScore C z η (x ^ b * projectionScore (syndromeBand G (energyWindow s b)) z) := by
  have hx' : x ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  simpa only [pow_zero, one_mul, faultWindow_no_data] using faults hG
    (w := Fintype.card δ) (fun _ => card_le_univ _) z s 0 b le_rfl zero_le_one hx hx'
    (by simpa using hη : η + 6 * Fintype.card δ * 0 + 2 * x ≤ log 2)

/-- Any list of at most `b` syndromes pays at most `b` in the
undiscounted bound. The test is one coherent projection. -/
theorem list [Finite I] (hG : C.IsGeneratedBy G) (z : (δ → F2) → ℂ)
    (L : Finset (I → F2)) {b : ℕ} (hb : 0 < b) (hl : L.card ≤ b) :
    RankScore C z (log 2) ((b : ℝ)⁻¹ * projectionScore (syndromeBand G L) z) := by
  classical
  refine ⟨by unfold projectionScore; positivity, fun D => ?_⟩
  let φ : EuclideanSpace ℂ (δ → F2) := WithLp.toLp 2 z
  obtain ⟨J, _, hJ⟩ := hG.exists_syndromeMass_cut_bound D
  have h := hJ φ L
  rw [sum_syndromeMass_eq hG.isHermitian] at h
  rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  dsimp only [projectionScore]
  rw [← mul_div_assoc]
  refine normalize (by positivity) ?_
  rw [mul_left_comm, inv_mul_le_iff₀ (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_image_le.trans hl)) (by positivity))

/-- The global four-letter ball is useful even for dense checks.
It preserves the full extraction exponent. -/
theorem volume (hG : C.IsGeneratedBy G) (z : (δ → F2) → ℂ) (a : ℕ) :
    RankScore C z (log 2) ((hammingBallCard 4 (Fintype.card δ) a : ℝ)⁻¹ *
      projectionScore (C.errorSpace a) z) := by
  classical
  obtain ⟨J, hJ⟩ := hG.exists_basis_subset
  let M (j : J) := G j
  have hm : C.IsGeneratedBy M := hJ.isGeneratedBy
  rw [hm.errorSpace_eq_band]
  refine list hm _ _ (hammingBallCard_pos ..) ?_
  exact (card_errorSyndromes_le_of_weight (G := M)
    (fun i => card_le_univ (M i).support) a).trans
      (hammingBallCard_mono_length _ _ (min_le_left ..))

/-- A uniform price per physical error. Only the weight enters it. -/
theorem sparse (hG : C.IsGeneratedBy G) (hw : ∀ i, (G i).support.card ≤ w) (hw' : 0 < w)
    (z : (δ → F2) → ℂ) (a : ℕ) :
    RankScore C z (log 2 / 2) (((24 * (w : ℝ)) ^ a)⁻¹ * projectionScore (C.errorSpace a) z) := by
  rw [← inv_pow]
  have ht : 1 ≤ (24 : ℝ) * w := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw'
    linarith
  apply repair hG hw z a (by positivity) (inv_le_one_of_one_le₀ ht)
  have he : (6 : ℝ) * w * (24 * (w : ℝ))⁻¹ = 1 / 4 := by field_simp; ring
  rw [he]
  linarith [log_two_gt_d9]

/-- A uniform price per wrong check, independent of the number or
weight of the checks. -/
theorem checks [Fintype I] [DecidableEq I] (hG : C.IsGeneratedBy G)
    (z : (δ → F2) → ℂ) (s : I → F2) (a : ℕ) :
    RankScore C z (log 2 / 2) (((8 : ℝ) ^ a)⁻¹ *
      projectionScore (syndromeBand G (energyWindow s a)) z) := by
  rw [← inv_pow]
  have hl := log_two_gt_d9
  exact energy hG z s a (by norm_num) (by linarith) (by linarith)

end RankScore

end AtomArray.Transport
