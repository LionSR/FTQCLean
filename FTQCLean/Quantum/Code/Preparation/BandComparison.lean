/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.CompatibleTests

/-!
# A positive-operator bound for coherent acceptance of check outcomes

On any compatible family of input tests, compare the product rewarding
each failed test by `1+a/2` after band projection with a product rewarding
it by `2` before projection. Each failed check can increase the bound by
at most `(1-a)⁻²`. Only the number of disturbed groups containing a
failure matters, so the estimate remains valid for large correlated
sets of failed checks within one group.
-/

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QCode.CheckBand

variable {n ι κ Ω : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] {Q : QCode n} {P : JointTests κ n} {I : JointTests ι n}
    {A : Finset Ω} {V : Ω → QCode n} {F : Ω → Finset κ} {y : Ω}
    {a r c : ℝ} {S : Finset ι} {b : ℕ}

private theorem pinched_scale (h : Q.CheckBand P A V F) (hy : y ∈ A) (i : ι) :
    P.pinched I a (r * c) i * (V y).projMatrix =
      (if Disjoint (P.affected I i) (F y) then 1 else r) •
        (P.pinched I a c i * (V y).projMatrix) := by
  simp only [JointTests.pinched, pinchedFactor, Matrix.add_mul, Matrix.smul_mul,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.joint_sector hy]
  split <;> simp [mul_smul]

private theorem product_scale (h : Q.CheckBand P A V F) (hy : y ∈ A)
    (hs : P.Separated I S) (ha : 0 ≤ a) (hc : 0 ≤ c) (r : ℝ) :
    S.noncommProd (P.pinched I a (r * c)) (hs.pinched_commute _ _) * (V y).projMatrix =
      r ^ (P.hits I S (F y)).card •
        (S.noncommProd (P.pinched I a c) (hs.pinched_commute _ _) * (V y).projMatrix) := by
  induction S using Finset.induction_on with
  | empty => simp [JointTests.hits]
  | insert i S hi ih =>
    have hs' : P.Separated I S :=
      Set.Pairwise.mono (coe_subset.2 (subset_insert _ _)) hs
    have hm := h.commute_sector hy
      (noncommProd_nonneg (hs'.pinched_commute a c) (fun j _ => P.pinched_nonneg I j ha hc))
      (fun k => (noncommProd_commute S _ _ _ (fun j _ => P.commute_pinched I a c j k)).symm)
    rw [noncommProd_insert_of_notMem _ _ _ _ hi, noncommProd_insert_of_notMem _ _ _ _ hi,
      Matrix.mul_assoc, Matrix.mul_assoc, ih hs', Matrix.mul_smul, hm.eq, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h.pinched_scale hy, Matrix.smul_mul, smul_smul]
    by_cases hd : Disjoint (P.affected I i) (F y)
    · simp [JointTests.hits, filter_insert, hd]
    · have hn : i ∉ P.hits I S (F y) := fun hi' => hi (mem_filter.1 hi').1
      rw [show P.hits I (insert i S) (F y) = insert i (P.hits I S (F y)) by
        simp [JointTests.hits, filter_insert, hd], card_insert_of_notMem hn, pow_succ,
        ite_eq_right hd]

/-- **Moment comparison on any coherent band.** The sufficient budget
is the number of groups hit by the failed checks in each accepted sector.
In particular one can take the maximum number of failures. -/
theorem compare_rewards (h : Q.CheckBand P A V F) (hs : P.Separated I S)
    (ha : 0 < a) (ha' : a < 1) (hb : ∀ y ∈ A, (P.hits I S (F y)).card ≤ b) :
    Q.projMatrix * S.noncommProd (I.reward (a / 2)) (I.reward_commute _ _) * Q.projMatrix ≤
      ((1 - a)⁻¹ ^ b) ^ 2 • S.noncommProd (I.reward 1) (I.reward_commute _ _) := by
  let T (c : ℝ) := S.noncommProd (P.pinched I a c) (hs.pinched_commute _ _)
  have h₀ {c : ℝ} (hc : 0 ≤ c) : 0 ≤ T c :=
    noncommProd_nonneg _ fun i _ => P.pinched_nonneg I i ha.le hc
  have hcomm (c : ℝ) (k : κ) : Commute (T c) (P.joint {k}) :=
    (noncommProd_commute _ _ _ _ fun i _ => P.commute_pinched I a c i k).symm
  have h1 : 0 < 1 - a := by linarith
  have hle : S.noncommProd (I.reward (a / 2)) (I.reward_commute _ _) ≤ T (1 - a)⁻¹ :=
    noncommProd_le_noncommProd _ _ (fun _ hi _ hj => hs.reward_commute_pinched hi hj)
      (fun i _ => I.reward_nonneg i (by positivity))
      (fun i _ => (P.pinched_bounds I i ha ha').2)
  have hge : T (1 - a) ≤ S.noncommProd (I.reward 1) (I.reward_commute _ _) :=
    noncommProd_le_noncommProd _ _
      (fun _ hi _ hj hn => (hs.reward_commute_pinched hj hi hn.symm).symm)
      (fun i _ => P.pinched_nonneg I i ha.le h1.le)
      (fun i _ => (P.pinched_bounds I i ha ha').1)
  have hp := (le_iff.mp hle).mul_mul_conjTranspose_same Q.projMatrix
  rw [Submodule.conjTranspose_projMatrix, Matrix.mul_sub, Matrix.sub_mul] at hp
  refine (le_iff.mpr hp).trans ((h.compare (sq_nonneg _) (h₀ (inv_nonneg.2 h1.le)) (h₀ h1.le)
    (hcomm _) (hcomm _) ?_).trans (smul_le_smul_of_nonneg_left hge (sq_nonneg _)))
  intro y hy
  refine ⟨((1 - a)⁻¹ ^ 2) ^ (P.hits I S (F y)).card, ?_, ?_⟩
  · rw [pow_right_comm (1 - a)⁻¹ 2]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ ((one_le_inv₀ h1).2 (by linarith)) (hb y hy)) _
  · have hh := h.product_scale hy hs ha.le h1.le ((1 - a)⁻¹ ^ 2)
    rwa [show (1 - a)⁻¹ ^ 2 * (1 - a) = (1 - a)⁻¹ by
      rw [sq, mul_assoc, inv_mul_cancel₀ h1.ne', mul_one]] at hh

end QCode.CheckBand
