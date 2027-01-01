/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.ErasureMoment
import FTQCLean.FT.Erasure.Capacity.OptimalDecoder

/-!
# Random stabilizer fidelity for arbitrary erasure laws

The number of logical Pauli classes on a region is a power of two.
Linearly interpolating the reciprocal on these powers gives a sharper
bound than Jensen's inequality. The slope may depend on the region.
Putting these slopes into the weights of the random-code moment picks
one stabilizer code for all the erasure patterns. A single decoder reads
the physical flags, without access to the underlying random outcome.
-/

open Finset Real

namespace PatternLoss

private noncomputable def base (x : ℝ) : ℝ := 2 ^ Nat.log 2 ⌊1 + x⌋₊

private theorem base_pos (x : ℝ) : 0 < base x := by unfold base; positivity

private theorem base_bounds {x : ℝ} (hx : 0 ≤ x) : base x ≤ 1 + x ∧ 1 + x ≤ 2 * base x := by
  have h : 1 ≤ ⌊1 + x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hp : 0 ≤ 1 + x := by positivity
  have hl := (Nat.le_floor_iff hp).1 (Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.1 h))
  have hu := (Nat.floor_lt hp).1 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊1 + x⌋₊)
  push_cast at hl hu
  rw [pow_succ, mul_comm] at hu
  exact ⟨hl, hu.le⟩

/-- The reciprocal at 1 + x, linearly interpolated between consecutive
powers of two. For 0 ≤ x ≤ 1 this is 1 − x / 2. -/
noncomputable def dyadicFidelity (x : ℝ) : ℝ :=
  (3 * base x - (1 + x)) / (2 * base x ^ 2)

/-- Interpolation improves the continuous reciprocal bound. -/
theorem inv_le_dyadicFidelity {x : ℝ} (hx : 0 ≤ x) :
    (1 + x)⁻¹ ≤ dyadicFidelity x := by
  obtain ⟨hl, hu⟩ := base_bounds hx
  have hp := base_pos x
  unfold dyadicFidelity
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hu)]

private noncomputable def slope (x : ℝ) : ℝ := (2 * base x ^ 2)⁻¹

private theorem slope_nonneg (x : ℝ) : 0 ≤ slope x := by unfold slope; positivity

/-- No power of two lies strictly between the endpoints of a secant. -/
private theorem dyadic_le (x : ℝ) (g : ℕ) :
    dyadicFidelity x + slope x * x ≤
      ((2 : ℝ) ^ g)⁻¹ + slope x * (2 ^ g - 1) := by
  have h : 0 ≤ ((2 : ℝ) ^ g - base x) * (2 ^ g - 2 * base x) := by
    rcases le_or_gt g (Nat.log 2 ⌊1 + x⌋₊) with hg | hg
    · have hle : (2 : ℝ) ^ g ≤ base x := pow_le_pow_right₀ (by norm_num) hg
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle)
        (sub_nonpos.2 (by linarith [base_pos x]))
    · have hge : 2 * base x ≤ (2 : ℝ) ^ g := by
        unfold base
        rw [mul_comm, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) hg
      exact mul_nonneg (sub_nonneg.2 (by linarith [base_pos x])) (sub_nonneg.2 hge)
  have hp := base_pos x
  unfold dyadicFidelity slope
  field_simp
  linarith only [h]

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] (loss : Ω → Finset ι)

open StabCode in
/-- A single refinement realizes the interpolated first-moment bound, with
arbitrary nonnegative weights on erasure patterns. -/
theorem exists_refinement_inverseClasses_ge (T : StabCode ι) {k : ℕ} (hk : k ≤ T.numLogical)
    {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∃ S : StabCode ι, T ≤ S ∧ S.numLogical = k ∧
      ∑ a, w a * dyadicFidelity (T.restrictionMoment k (loss a)) ≤
        inverseClasses loss S w := by
  let x (a : Ω) := T.restrictionMoment k (loss a)
  have hu (a) : 0 ≤ w a * slope (x a) := mul_nonneg (hw _) (slope_nonneg _)
  obtain ⟨S, hT, hkS, hs⟩ := T.exists_restriction_moment_le hk loss hu
  refine ⟨S, hT, hkS, ?_⟩
  have hb : (∑ a, w a * dyadicFidelity (x a)) + ∑ a, w a * slope (x a) * x a ≤
      inverseClasses loss S w +
        ∑ a, w a * slope (x a) * ((2 : ℝ) ^ S.logicalCount (loss a) - 1) := by
    unfold inverseClasses
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [mul_assoc, mul_assoc, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (dyadic_le _ _) (hw _)
  exact le_of_add_le_add_right (hb.trans (add_le_add (le_refl _) hs))

open StabCode in
/-- A single code realizes the interpolated first-moment bound, with
arbitrary nonnegative weights on erasure patterns. -/
theorem exists_inverseClasses_ge {k : ℕ} (hk : k ≤ Fintype.card ι)
    {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∑ a, w a * dyadicFidelity (erasureMoment (Fintype.card ι) k (loss a).card) ≤
        inverseClasses loss S w := by
  obtain ⟨S, _, hkS, hs⟩ := exists_refinement_inverseClasses_ge loss (⊥ : StabCode ι)
    (k := k) (by simpa [numLogical]) hw
  exact ⟨S, hkS, by simpa only [restrictionMoment_bot] using hs⟩

private theorem error_le_exp_aux {x y t : ℝ} (hx : 0 ≤ x)
    (h : x ≤ exp (log 2 * y)) (ht : 0 ≤ t) (ht' : t ≤ log 2) :
    1 - dyadicFidelity x ≤ exp (t * y) := by
  refine (sub_le_sub_left (inv_le_dyadicFidelity hx) 1).trans ?_
  rcases le_total y 0 with hy | hy
  · have he : 1 - (1 + x)⁻¹ ≤ x := by
      rw [sub_le_comm, inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 1 + x)]
      nlinarith [sq_nonneg x]
    exact he.trans (h.trans (exp_le_exp.2 (mul_le_mul_of_nonpos_right ht' hy)))
  exact le_trans (sub_le_self _ (by positivity))
    (one_le_exp_iff.2 (mul_nonneg ht hy))

open StabCode in
/-- Exponential estimate in terms of the initial logical dimension
on the erased region. -/
theorem refinement_error_le_exp (S : StabCode ι) {k : ℕ} (hk : k ≤ S.numLogical)
    (E : Finset ι) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ log 2) :
    1 - dyadicFidelity (S.restrictionMoment k E) ≤
      exp (t * (S.logicalCount E + k - (S.numLogical : ℝ))) := by
  refine error_le_exp_aux (S.restrictionMoment_nonneg _ _) ?_ ht ht'
  rw [mul_sub, mul_add, exp_sub, exp_add, mul_comm _ (S.logicalCount E : ℝ),
    mul_comm _ (k : ℝ), mul_comm _ (S.numLogical : ℝ), exp_natCast_mul, exp_natCast_mul,
    exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2), mul_div_assoc]
  exact mul_le_mul (sub_le_self _ zero_le_one) (logicalFraction_le hk)
    (logicalFraction_nonneg _ _) (by positivity)

open StabCode in
/-- Smooth exponential upper bound on the error term. The same code can
use any t between zero and log 2. -/
theorem error_le_exp {n k : ℕ} (hk : k ≤ n) (e : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ log 2) :
    1 - dyadicFidelity (erasureMoment n k e) ≤ exp (t * (2 * e + k - n)) := by
  refine error_le_exp_aux (erasureMoment_nonneg _ _ _) ?_ ht ht'
  have he : exp (log 2 * 2) = 4 := by
    rw [mul_two, exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [mul_sub, mul_add, exp_sub, exp_add, ← mul_assoc, mul_comm _ (e : ℝ),
    mul_comm _ (k : ℝ), mul_comm _ (n : ℝ), exp_natCast_mul, exp_natCast_mul,
    exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2), he]
  exact erasureMoment_le hk e

section Coding

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (loss : Ω → Finset ι)

open StabCode in
/-- **Finite erasure coding theorem with a prescribed initial stabilizer.**
The code can be chosen to be a
stabilizer isometry, with a decoder using only the physical flags. -/
theorem exists_refinement_fidelity_ge (T : StabCode ι) {k : ℕ} (hk : k ≤ T.numLogical)
    {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∃ (S : StabCode ι) (_ : T ≤ S) (_ : S.numLogical = k)
      (U : Encoder S.codeSpace (Fin (2 ^ k))) (D : KrausFamily (ι → Option F2) (Fin (2 ^ k))),
      D.IsTP ∧ ∑ a, w a * dyadicFidelity (T.restrictionMoment k (loss a)) ≤
        fidelity loss w (KrausFamily.single U.toMatrix) D := by
  obtain ⟨S, hT, hkS, hs⟩ := exists_refinement_inverseClasses_ge loss T hk hw
  have hM : Module.finrank ℂ S.codeSpace = 2 ^ k := by rw [S.finrank_codeSpace, hkS]
  obtain ⟨U⟩ := QCode.nonempty_encoder S.codeSpace
  rw [hM] at U
  obtain ⟨D, hd, hf⟩ := (optimal_fidelity loss hw U).1
  exact ⟨S, hT, hkS, U, D, hd, hf.symm ▸ hs⟩

open StabCode in
/-- **Finite erasure coding theorem.** The code can be chosen to be a
stabilizer isometry, with a decoder using only the physical flags. -/
theorem exists_fidelity_ge {k : ℕ} (hk : k ≤ Fintype.card ι)
    {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∃ (S : StabCode ι) (_ : S.numLogical = k)
      (U : Encoder S.codeSpace (Fin (2 ^ k))) (D : KrausFamily (ι → Option F2) (Fin (2 ^ k))),
      D.IsTP ∧ ∑ a, w a * dyadicFidelity (erasureMoment (Fintype.card ι) k (loss a).card) ≤
        fidelity loss w (KrausFamily.single U.toMatrix) D := by
  obtain ⟨S, _, hkS, U, D, hd, hf⟩ := exists_refinement_fidelity_ge loss (⊥ : StabCode ι)
    (k := k) (by simpa [numLogical]) hw
  exact ⟨S, hkS, U, D, hd, by simpa only [restrictionMoment_bot] using hf⟩

end Coding

end PatternLoss
