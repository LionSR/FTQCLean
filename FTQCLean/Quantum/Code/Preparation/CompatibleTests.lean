/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.CheckBand
import FTQCLean.ForMathlib.Matrix.PinchedComparison

/-!
# Check-preserving factors for compatible tests

A test has to be compressed only against those checks which it can
disturb. On a compatible set, these groups of checks are disjoint.
One failed check can therefore change the factor at only one test.
-/

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QCode.JointTests

variable {ι κ n : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {P : JointTests κ n} {I : JointTests ι n} {S : Finset ι} {i j : ι}

/-- Checks failing to commute with the test at `i`. -/
noncomputable def affected (P : JointTests κ n) (I : JointTests ι n) (i : ι) : Finset κ := by
  classical
  exact univ.filter fun k => ¬ Commute (P.joint {k}) (I.joint {i})

theorem mem_affected {k : κ} :
    k ∈ P.affected I i ↔ ¬ Commute (P.joint {k}) (I.joint {i}) := by
  classical
  simp [affected]

/-- No two chosen tests disturb a common check. -/
def Separated (P : JointTests κ n) (I : JointTests ι n) (S : Finset ι) : Prop :=
  (S : Set ι).Pairwise fun i j => ∀ k,
    Commute (P.joint {k}) (I.joint {i}) ∨ Commute (P.joint {k}) (I.joint {j})

/-- The chosen tests whose group of checks includes a failure. -/
noncomputable def hits (P : JointTests κ n) (I : JointTests ι n) (S : Finset ι)
    (F : Finset κ) : Finset ι :=
  S.filter fun i => ¬Disjoint (P.affected I i) F

theorem Separated.card_hits_le (h : P.Separated I S) (F : Finset κ) :
    (P.hits I S F).card ≤ F.card := by
  classical
  have hh (i : P.hits I S F) : ∃ k : F, k.val ∈ P.affected I i.val := by
    obtain ⟨k, hk, hk'⟩ := not_disjoint_iff.1 (mem_filter.1 i.property).2
    exact ⟨⟨k, hk'⟩, hk⟩
  choose f hf using hh
  refine card_le_card_of_injective (f := f) fun i j he => Subtype.ext ?_
  by_contra hn
  have hi := hf i
  rw [he] at hi
  exact (h (mem_filter.1 i.property).1 (mem_filter.1 j.property).1 hn (f j)).elim
    (mem_affected.1 hi) (mem_affected.1 (hf j))

/-- Reward disagreement at a single test by a factor `1+u`. -/
noncomputable def reward (I : JointTests ι n) (u : ℝ) (i : ι) : Matrix n n ℂ :=
  1 + u • (1 - I.joint {i})

/-- On all passing checks, compress the local disagreement.
On failure of the group use a scalar. -/
noncomputable def pinched (P : JointTests κ n) (I : JointTests ι n) (a c : ℝ)
    (i : ι) : Matrix n n ℂ :=
  pinchedFactor (P.joint (P.affected I i)) (1 - I.joint {i}) a c

variable {u a c : ℝ}

theorem reward_nonneg (I : JointTests ι n) (i : ι) (hu : 0 ≤ u) :
    0 ≤ I.reward u i :=
  add_nonneg zero_le_one (smul_nonneg hu (I.isStarProjection _).one_sub_nonneg)

theorem reward_commute (I : JointTests ι n) (u : ℝ) (S : Finset ι) :
    (S : Set ι).Pairwise (Function.onFun Commute (I.reward u)) := by
  intro i _ j _ _
  have h := I.commute {i} {j}
  exact (Commute.one_left _).add_left (((Commute.one_right _).add_right
    (((Commute.one_left _).sub_left ((Commute.one_right _).sub_right h)).smul_right u)).smul_left u)

theorem pinched_nonneg (P : JointTests κ n) (I : JointTests ι n) (i : ι)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : 0 ≤ P.pinched I a c i :=
  pinchedFactor_nonneg (P.isStarProjection _) (I.isStarProjection _).one_sub_nonneg ha hc

theorem pinched_bounds (P : JointTests κ n) (I : JointTests ι n) (i : ι)
    (ha : 0 < a) (ha' : a < 1) :
    P.pinched I a (1 - a) i ≤ I.reward 1 i ∧ I.reward (a / 2) i ≤ P.pinched I a (1 - a)⁻¹ i := by
  simpa only [reward, pinched, one_smul] using
    pinchedFactor_bounds (P.isStarProjection (P.affected I i))
    (I.isStarProjection {i}).one_sub_nonneg (I.isStarProjection {i}).one_sub.le_one ha ha'

private theorem commute_pinched_of {Z : Matrix n n ℂ}
    (hg : Commute Z (P.joint (P.affected I i))) (hx : Commute Z (I.joint {i})) :
    Commute Z (P.pinched I a c i) :=
  (hg.add_right (((hg.mul_right ((Commute.one_right _).sub_right hx)).mul_right hg).smul_right _))
    |>.add_right (((Commute.one_right _).sub_right hg).smul_right _)

/-- Each completed factor commutes with every check, including those
that the uncompressed input test can disturb. -/
theorem commute_pinched (P : JointTests κ n) (I : JointTests ι n) (a c : ℝ)
    (i : ι) (k : κ) : Commute (P.joint {k}) (P.pinched I a c i) := by
  by_cases h : Commute (P.joint {k}) (I.joint {i})
  · exact commute_pinched_of (P.commute _ _) h
  have h₁ : P.joint {k} * P.joint (P.affected I i) = P.joint (P.affected I i) := by
    rw [P.union, union_eq_right.2 (singleton_subset_iff.2 (mem_affected.2 h))]
  have h₂ := (P.commute _ _).symm.eq.trans h₁
  have hg := P.commute {k} (P.affected I i)
  unfold pinched pinchedFactor
  refine (hg.add_right (Commute.smul_right ?_ _)).add_right
    (((Commute.one_right _).sub_right hg).smul_right _)
  change _ * _ = _ * _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc _ _ (P.joint {k}), h₂]

private theorem Separated.single_commute (h : P.Separated I S)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    Commute (I.joint {i}) (P.pinched I a c j) := by
  refine commute_pinched_of (CheckedBy.commute_joint _ ?_) (I.commute _ _)
  exact fun k hk => ((h hi hj hne k).resolve_right (mem_affected.1 hk)).symm

theorem Separated.reward_commute_pinched (h : P.Separated I S)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    Commute (I.reward u i) (P.pinched I a c j) :=
  (Commute.one_left _).add_left (((Commute.one_left _).sub_left
    (h.single_commute hi hj hne)).smul_left _)

theorem Separated.pinched_commute (h : P.Separated I S) (a c : ℝ) :
    (S : Set ι).Pairwise (Function.onFun Commute (P.pinched I a c)) := by
  intro i hi j hj he
  exact commute_pinched_of (CheckedBy.commute_joint _ fun k _ => (P.commute_pinched I a c i k).symm)
    (h.single_commute hj hi he.symm).symm

end QCode.JointTests
