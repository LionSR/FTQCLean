/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.CutScore
import FTQCLean.Stabilizer.Hilbert.Recovery.FaultMoment
import FTQCLean.Quantum.Channel.BornTest

/-!
# Syndrome costs in the presence of a reference

For an unnormalized joint state, average any real function of the
eventual syndrome with the Born masses on the data. Orthogonality
and the cut moment bound apply separately to each reference column.
-/

open Matrix Finset Real ManyBody
open scoped Matrix.Norms.Frobenius

namespace Pauli

variable {ι κ I : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype I]
  {C : StabCode ι} {G : κ → Pauli ι} {w : ℕ} {z : κ → F2} {x y η : ℝ}

/-- Unnormalized mean under the complete check measurement. -/
noncomputable def syndromeCost (G : κ → Pauli ι) (c : (κ → F2) → ℝ)
    (Y : Matrix (ι → F2) I ℂ) : ℝ :=
  ∑ s, c s * ‖(syndromeSpace G s).projMatrix * Y‖ ^ 2

theorem syndromeCost_born (G : κ → Pauli ι) (c : (κ → F2) → ℝ) :
    BornTest (syndromeCost (I := I) G c) :=
  .sum (T := fun s Y => c s * ‖(syndromeSpace G s).projMatrix * Y‖ ^ 2)
    fun s => (BornTest.frobenius.pre (syndromeSpace G s).projMatrix).scale (c s)

theorem syndromeCost_cols (G : κ → Pauli ι) (c : (κ → F2) → ℝ) (Y : Matrix (ι → F2) I ℂ) :
    syndromeCost G c Y = ∑ i, ∑ s, c s * syndromeMass G (WithLp.toLp 2 (Y.col i)) s := by
  simp only [syndromeCost, frobenius_sq_cols, Finset.mul_sum, col_mul_eq_mulVec_col,
    syndromeMass_eq]
  rw [sum_comm]
  rfl

theorem syndromeCost_total (hG : C.IsGeneratedBy G) (Y : Matrix (ι → F2) I ℂ) :
    syndromeCost G (fun _ => 1) Y = ‖Y‖ ^ 2 := by
  rw [syndromeCost_cols, frobenius_sq_cols]
  simp only [one_mul, sum_syndromeMass hG.isHermitian hG.commute]

/-- Exponentiate the negative mean cost. This avoids replacing a
mean by a tail probability, even on a single unnormalized branch. -/
theorem syndromeCost_exp_le (hG : C.IsGeneratedBy G)
    (c : (κ → F2) → ℝ) (Y : Matrix (ι → F2) I ℂ) :
    exp (-(syndromeCost G c Y / ‖Y‖ ^ 2)) * ‖Y‖ ^ 2 ≤
      syndromeCost G (fun s => exp (-c s)) Y := by
  let M (s) := ‖(syndromeSpace G s).projMatrix * Y‖ ^ 2
  let u := syndromeCost G c Y / ‖Y‖ ^ 2
  have ht : ∑ s, M s = ‖Y‖ ^ 2 := by
    simpa only [syndromeCost, one_mul] using syndromeCost_total hG Y
  have hu : u * ‖Y‖ ^ 2 = syndromeCost G c Y := by
    by_cases h : Y = 0
    · simp [syndromeCost, h]
    exact div_mul_cancel₀ _ (by positivity)
  have hs : ∑ s, (u - c s + 1) * M s = ‖Y‖ ^ 2 := by
    simp only [add_mul, sub_mul, one_mul, sum_add_distrib, sum_sub_distrib,
      ← Finset.mul_sum, ht, hu]
    change syndromeCost G c Y - syndromeCost G c Y + ‖Y‖ ^ 2 = _
    ring
  change exp (-u) * ‖Y‖ ^ 2 ≤ _
  refine le_trans (le_of_eq (congrArg (exp (-u) * ·) hs.symm)) ?_
  rw [Finset.mul_sum, syndromeCost]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq
    (by rw [← exp_add]; ring_nf)

/-- **Columnwise fault moment.** A cost can use any joint explanation
of a realized syndrome, even when the two types of faults overlap. -/
theorem syndromeCost_tilt (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    {f : (κ → F2) → ℝ} (h : ∀ s, ∃ i j : ℕ, s ∈ faultWindow G z i j ∧ f s ≤ x ^ i * y ^ j)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hη : exp η * (1 + 3 * x) ^ (2 * w) * (1 + y) ^ 2 ≤ 2)
    (Y : Matrix (ι → F2) I ℂ) (D : Finset ι) (m : ℕ)
    (hY : ∀ i, cutRank D (Y.col i) ≤ 2 ^ m) :
    exp (C.cutEbits D * η) * syndromeCost G f Y ≤ 2 ^ m * ‖Y‖ ^ 2 := by
  rw [syndromeCost_cols, frobenius_sq_cols, exp_natCast_mul, Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h₀ := hG.weighted_fault_moment hw D (WithLp.toLp 2 (Y.col i)) h hx hx' hy hy'
    (exp_pos η).le hη
  exact h₀.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hY i) (by positivity))

end Pauli
