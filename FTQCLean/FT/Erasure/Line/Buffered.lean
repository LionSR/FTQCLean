/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.SparseCapacity
import FTQCLean.FT.Erasure.Line.Protection
import FTQCLean.FT.Erasure.Hazard.Capacity

/-!
# Reliable finite inner blocks with erased boundaries

Even a trigger straddling two blocks cannot affect the interior more
than the triggers internal to that block. Declaring the first and last
w−1 sites lost costs at most 4(w−1) bits of net logical count. Random
logical restriction then gives an inner code with a certified probability
of failing to correct the observed pattern.
-/

open Finset PatternLoss Real

namespace HazardLoss.Line

variable {m w : ℕ} {p R δ : ℝ}

/-- Include the two ends that can be hit from outside a block. -/
def buffered (m w : ℕ) (A : Finset (Fin (m + 1 - w))) : Finset (Fin m) :=
  lost (window m w) A ∪ (interior m (w - 1))ᶜ

theorem buffered_mono (m w : ℕ) : Monotone (buffered m w) :=
  fun _ _ h => Finset.union_subset_union (lost_mono _ h) Subset.rfl

/-- Pessimistic boundary flags have no read cost. -/
theorem buffered_reads (m : ℕ) (hw : 0 < w) :
    Reads (buffered m w) (window m w) (fun _ => w) := by
  refine Reads.uniform hw (fun j => (card_window j).le) ?_
  intro j i hi A
  simp [buffered, lost_insert, hi]

/-- Net logical loss incurred by fixing boundary flags. -/
theorem netLogical_buffered (S : StabCode (Fin m)) (w : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    netLogical (lost (window m w)) S (faultWeight fun _ => p) - 4 * ((w - 1 : ℕ) : ℝ) ≤
      netLogical (buffered m w) S (faultWeight fun _ => p) := by
  let μ := faultWeight (fun _ : Fin (m + 1 - w) => p)
  have hμ : ∑ A, μ A = 1 := sum_faultWeight _
  have h : meanLogical (buffered m w) S μ ≤
      meanLogical (lost (window m w)) S μ + 4 * ((w - 1 : ℕ) : ℝ) := by
    have hle (A) : (S.logicalCount (buffered m w A) : ℝ) ≤
        S.logicalCount (lost (window m w) A) + 4 * ((w - 1 : ℕ) : ℝ) := by
      have hsub : lost (window m w) A ⊆ buffered m w A := subset_union_left
      have hlog := S.logicalCount_le_add_of_subset hsub
      have hcard : #(buffered m w A) ≤ #(lost (window m w) A) + 2 * (w - 1) :=
        (card_union_le _ _).trans (Nat.add_le_add_left (card_ends_le _ _) _)
      exact_mod_cast (show S.logicalCount (buffered m w A) ≤
        S.logicalCount (lost (window m w) A) + 4 * (w - 1) by omega)
    refine le_trans (b := ∑ A, μ A * (S.logicalCount (lost (window m w) A) +
        4 * ((w - 1 : ℕ) : ℝ))) ?_ ?_
    · exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hle A)
        (faultWeight_nonneg (fun _ => hp) (fun _ => hp') A)
    simp only [meanLogical, mul_add, sum_add_distrib, ← sum_mul, hμ, one_mul, le_refl]
  unfold netLogical
  linarith only [h]

/-- From any finite seed, the reliability target costs a margin δ per site
plus one qubit of rounding. A second δ of rate is reserved for outer checks. -/
theorem reliable_inner (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ R) (hδ : 0 < δ) {S : StabCode (Fin m)}
    (hs : (R + 2 * δ) * m + 1 + 4 * ((w - 1 : ℕ) : ℝ) ≤
      netLogical (lost (window m w)) S (faultWeight fun _ => p)) :
    ∃ T : StabCode (Fin m), (R + δ) * m ≤ T.numLogical ∧
      erasureFailure (buffered m w) T (faultWeight fun _ => p) ≤
        2 * exp (-(4 * (δ * m) ^ 2) / (9 * (m * (w : ℝ)))) := by
  let k := ⌊(R + δ) * m + 1⌋₊
  have hk : (k : ℝ) ≤ (R + δ) * m + 1 := Nat.floor_le (by positivity)
  have hgap : (k : ℝ) + δ * m ≤
      netLogical (buffered m w) S (faultWeight fun _ => p) := by
    refine le_trans ?_ (netLogical_buffered S w hp hp')
    linarith only [hk, hs]
  obtain ⟨T, _, he, U, D, hd, hf⟩ := (buffered_reads m hw).exists_refinement_le_exp S
    (buffered_mono m w) (fun _ => hp) (fun _ => hp') (by positivity) hgap
  refine ⟨T, ?_, ?_⟩
  · rw [he]
    have h : (R + δ) * m + 1 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hf
  exact (erasureFailure_le _ T U hd (faultWeight_nonneg (fun _ => hp) (fun _ => hp'))
    (sum_faultWeight _)).trans (mul_le_mul_of_nonneg_left hf (by norm_num))

end HazardLoss.Line
