/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.Growing
import FTQCLean.Stabilizer.LDPC.Asymptotic

/-!
# A check-weight tradeoff without a block-length scale

Distance tending to infinity suffices for a rate bound in terms of local
Pauli labels. This includes CSS checks and arbitrary locally bicolored
generating lists. No bound is placed on the column weights.
-/

open Filter Finset

namespace CheckWeight

variable {w t d : ℕ} {ι κ : Type*} [Fintype ι] {S : StabCode ι} {M : κ → Pauli ι}

/-- **Finite rate bound with geometric correction.** For w > 4, the factor
multiplying the rate excess grows geometrically relative to (2w)^t. -/
theorem growing_bound (hw : 4 ≤ w) (hM : S.IsGeneratedBy M) (hg : ∀ j, (M j).weight ≤ w)
    (hd : S.DistGE d) (hl : (w - 1) ^ t < d) :
    2 * w * savings (2 * w) (w - 4) t * (w * S.numLogical) ≤
      2 * w * savings (2 * w) (w - 4) t *
        ((w - 4) * Fintype.card ι + (threeSites M).card) +
      (2 * w) ^ t * (2 * w * S.rank + 2 * Fintype.card ι) := by
  classical
  obtain ⟨u, he, _⟩ := hM.exists_hat_basis
  let g := fun i => (M (u i)).toSymp
  have hw' (j) : Symp.weight (g j) ≤ w := hg _
  let C := WeightedChecks.unitCost hw' (protected_of_span he hd hl)
  have hr : C.r = S.rank := Fintype.card_fin _
  have hn : C.n = Fintype.card ι := card_univ
  have ht : C.total = Fintype.card ι := (WeightedChecks.total_unitCost _ _).trans hn
  have hu : (tricolored C.g).card ≤ (threeSites M).card := card_le_card (tricolored_subset u)
  have h₁ : 4 * C.n ≤ C.deficit + (w * C.r + (tricolored C.g).card) :=
    by unfold WeightedChecks.deficit; omega
  have h₂ : w * S.numLogical ≤ (w - 4) * Fintype.card ι + (threeSites M).card + C.deficit := by
    rw [hn, hr] at h₁
    linarith only [h₁, hu, congrArg (w * ·) S.rank_add_numLogical,
      congrArg (· * Fintype.card ι) (Nat.sub_add_cancel hw)]
  have h := C.deficit_bound hw (le_refl ((w - 1) ^ t))
  rw [ht, hr] at h
  exact (Nat.mul_le_mul_left _ h₂).trans (by rw [mul_add]; exact Nat.add_le_add_left h _)

/-- **Finite logarithmic correction**, simultaneous in distance and check weight.
At w = 4 and with two labels per site this gives (4t+8)k ≤ 10n for 3^t < d. -/
theorem growing_linear (hw : 4 ≤ w) (hM : S.IsGeneratedBy M) (hg : ∀ j, (M j).weight ≤ w)
    (hd : S.DistGE d) (hl : (w - 1) ^ t < d) :
    t * (w * S.numLogical) ≤ t * ((w - 4) * Fintype.card ι + (threeSites M).card) +
      2 * w * S.rank + 2 * Fintype.card ι := by
  let D := w * S.numLogical - ((w - 4) * Fintype.card ι + (threeSites M).card)
  have h : 2 * w * savings (2 * w) (w - 4) t * D ≤
      (2 * w) ^ t * (2 * w * S.rank + 2 * Fintype.card ι) := by
    unfold D
    rw [Nat.mul_sub, Nat.sub_le_iff_le_add, add_comm]
    exact growing_bound hw hM hg hd hl
  have h' : t * D ≤ 2 * w * S.rank + 2 * Fintype.card ι := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 * w) ^ t by positivity)
    exact le_trans (by rw [← mul_assoc, mul_comm _ t]
                       exact Nat.mul_le_mul_right D (savings_ge _ _ _)) h
  unfold D at h'
  rw [Nat.mul_sub] at h'
  omega

/-- At weight four, the finite rate is controlled by the three-label sites
and the inverse logarithm of the distance. -/
theorem weight_four (hM : S.IsGeneratedBy M) (hg : ∀ j, (M j).weight ≤ 4)
    (hd : S.DistGE d) (hl : 3 ^ t < d) :
    (4 * t + 8) * S.numLogical ≤ t * (threeSites M).card + 10 * Fintype.card ι := by
  have h := growing_linear (by decide : 4 ≤ 4) hM hg hd hl
  norm_num at h
  linarith only [h, S.rank_add_numLogical]

section Family

variable {ι κ : ℕ → Type*} [∀ i, Fintype (ι i)]
  {S : ∀ i, StabCode (ι i)} {M : ∀ i, κ i → Pauli (ι i)} {d : ℕ → ℕ}

/-- **Rate at growing distance.** A local three-label density δ contributes
at most δ/w to the ceiling 1 − 4/w. Neither density need converge. -/
theorem limsup_growing (hw : 4 ≤ w) (hM : ∀ i, (S i).IsGeneratedBy (M i))
    (hg : ∀ i j, (M i j).weight ≤ w) (hd : ∀ i, (S i).DistGE (d i))
    (h : Tendsto d atTop atTop) :
    limsup (fun i => ((S i).numLogical : ℝ) / Fintype.card (ι i)) atTop ≤
      ((w : ℝ) - 4 + limsup
        (fun i => ((threeSites (M i)).card : ℝ) / Fintype.card (ι i)) atTop) / w := by
  refine limsup_density (F := fun δ => ((w : ℝ) - 4 + δ) / w)
    (fun i => (threeSites (M i)).card_le_univ) (by fun_prop) ?_
  intro δ hδ hu
  rw [← Nat.cast_ofNat (R := ℝ) (n := 4), ← Nat.cast_sub hw, ← one_mul δ,
    ← Nat.cast_one (R := ℝ)]
  apply limsup_slack (x := 2 * w + 2) (by omega) hδ hu
  intro q _
  filter_upwards [h.eventually (eventually_gt_atTop ((w - 1) ^ q))] with i hi
  linarith only [growing_linear hw (hM i) (hg i) (hd i) hi,
    Nat.mul_le_mul_left (2 * w) (S i).rank_le_card]

end Family

end CheckWeight
