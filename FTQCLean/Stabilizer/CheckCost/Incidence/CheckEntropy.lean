/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Priority.FreeReadout
import FTQCLean.Stabilizer.CheckCost.Redundancy.LightBasis
import FTQCLean.Binary.Boltzmann.SyndromeEntropy
import Mathlib.Analysis.Real.Sqrt

/-!
# Near-minimal redundancy forces dense checks

For `r` checks separating the identity and the `3n` one-site errors,
write `A = 3n + 1` and `δ = r log 2 − log A`. The sum of the squared
deviations `(4wᵢ − A)²` is at most `2A²δ`. In particular the total
incidence count is at least `A(r − √(2rδ))/4`. If degeneracy is
allowed, replace `n` by the number `k` of logical qubits. Extra rows
cannot lower this total. No restriction on the measurement circuit
or the decoding algorithm enters this estimate.
-/

open Finset Real

namespace Symp.Checks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {g : κ → Symp ι F2}

/-- The syndrome bias of an individual check. -/
theorem Separate.sign_sum (h : Separate g) (j : κ) :
    ∑ x ∈ syndromes g, F2.sign ℝ (x j) =
      #(syndromes g) - 4 * (Symp.weight (g j) : ℝ) := by
  classical
  have he : combine g (Pi.single j 1) = g j := by
    funext i
    rw [combine_apply, single_dotProduct, one_mul]
  have hs := h.spectrum (Pi.single j 1)
  simp only [F2.spectrum, single_dotProduct, one_mul, he] at hs
  rw [h.card]
  have hh := congrArg (Int.cast (R := ℝ)) hs
  push_cast at hh ⊢
  exact hh

/-- **Concentration of row weights.** A small gap to the Hamming
bound limits the *sum* of the squared deviations. -/
theorem Separate.deviation_sq (h : Separate g) :
    ∑ j, ((3 * (Fintype.card ι : ℝ) + 1) - 4 * Symp.weight (g j)) ^ 2 ≤
      2 * (3 * (Fintype.card ι : ℝ) + 1) ^ 2 *
        (Fintype.card κ * log 2 - log (3 * Fintype.card ι + 1)) := by
  let A : ℝ := #(syndromes g)
  have hT : (syndromes g).Nonempty := ⟨0, zero_mem_syndromes _⟩
  have hA : 0 < A := by unfold A; exact_mod_cast card_pos.mpr hT
  let b (j : κ) := (A - 4 * Symp.weight (g j)) / A
  have hb (j : κ) : ∑ x ∈ syndromes g, F2.sign ℝ (id x j) = #(syndromes g) * b j :=
    (h.sign_sum j).trans (mul_div_cancel₀ _ hA.ne').symm
  have hi := F2.log_card_add_bias_sq hT (Set.injOn_id _) b hb
  have he : 3 * (Fintype.card ι : ℝ) + 1 = A := by simp [A, h.card]
  rw [he]
  have hs : ∑ j, (A - 4 * Symp.weight (g j)) ^ 2 = A ^ 2 * ∑ j, b j ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_pow, show A * b j = _ from mul_div_cancel₀ _ hA.ne']
  rw [hs, show 2 * A ^ 2 * _ = A ^ 2 * (2 * (Fintype.card κ * log 2 - log A)) by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change log A + _ ≤ _ at hi
  linarith

/-- The total cost floor for a list on `n` sites with `r` rows. -/
noncomputable def costFloor (n r : ℕ) : ℝ :=
  (3 * (n : ℝ) + 1) * (r - √(2 * r * (r * log 2 - log (3 * n + 1)))) / 4

/-- Aggregate absolute error about the balanced row weight. -/
theorem Separate.abs_deviation (h : Separate g) :
    ∑ j, |3 * (Fintype.card ι : ℝ) + 1 - 4 * Symp.weight (g j)| ≤
      (3 * Fintype.card ι + 1) * √(2 * Fintype.card κ *
        (Fintype.card κ * log 2 - log (3 * Fintype.card ι + 1))) := by
  let A := 3 * (Fintype.card ι : ℝ) + 1
  let r : ℝ := Fintype.card κ
  have hs : (∑ j, |A - 4 * Symp.weight (g j)|) ^ 2 ≤
      A ^ 2 * (2 * r * (r * log 2 - log A)) := by
    have hb := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ))
      (fun j => |A - 4 * Symp.weight (g j)|)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at hb
    refine hb.trans ?_
    refine (mul_le_mul_of_nonneg_left h.deviation_sq (Nat.cast_nonneg _)).trans_eq ?_
    unfold A r
    ring
  have hh := Real.le_sqrt_of_sq_le hs
  rw [sqrt_mul (sq_nonneg A), sqrt_sq (show 0 ≤ A by unfold A; positivity)] at hh
  exact hh

theorem Separate.total_weight (h : Separate g) :
    costFloor (Fintype.card ι) (Fintype.card κ) ≤ (∑ j, Symp.weight (g j) : ℕ) := by
  let A := 3 * (Fintype.card ι : ℝ) + 1
  let r : ℝ := Fintype.card κ
  let W : ℝ := ∑ j, (Symp.weight (g j) : ℝ)
  have hh : r * A - 4 * W ≤ A * √(2 * r * (r * log 2 - log A)) := by
    refine le_trans ?_ h.abs_deviation
    have h' := sum_le_sum (s := univ) fun j _ => le_abs_self (A - 4 * Symp.weight (g j))
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h'
    exact h'
  unfold costFloor
  push_cast
  change A * (r - √(2 * r * (r * log 2 - log A))) / 4 ≤ W
  linarith

end Symp.Checks

namespace StabCode

open Symp.Checks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : StabCode ι} {M : κ → Pauli ι}

/-- Total support lower bound for any pure distance-three check list. -/
theorem IsGeneratedBy.costFloor_pure (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hp : ¬ S.IsDegenerateFor 1) :
    costFloor (Fintype.card ι) S.rank ≤ (∑ j, (M j).weight : ℕ) := by
  obtain ⟨_, hb, hle⟩ := hM.exists_basis_embedding
  have hh := (hb.isGeneratedBy.separate hd hp).total_weight
  rw [Fintype.card_fin] at hh
  exact hh.trans (Nat.cast_le.mpr hle)

/-- **Total support lower bound** for any stabilizer correcting one
error, including degenerate codes and overcomplete check lists. -/
theorem IsGeneratedBy.costFloor (hM : S.IsGeneratedBy M) (hd : S.DistGE 3) :
    costFloor S.numLogical S.rank ≤ (∑ j, (M j).weight : ℕ) := by
  obtain ⟨_, hb, hle⟩ := hM.exists_basis_embedding
  obtain ⟨g, hw, hs⟩ := hb.isGeneratedBy.exists_restricted_checks hd
  have hh := (separate_iff.mpr hs).total_weight
  rw [Fintype.card_fin, Fintype.card_fin] at hh
  exact hh.trans (Nat.cast_le.mpr ((sum_le_sum (fun j _ => hw j)).trans hle))

/-- **Row concentration with degeneracy.** The relative average
absolute deviation goes to zero at optimal redundancy. This
finite form allows any number of check rows. -/
theorem IsGeneratedBy.abs_deviation (hM : S.IsGeneratedBy M) (hd : S.DistGE 3) :
    ∑ j, |3 * (Fintype.card ι : ℝ) - 4 * (M j).weight| ≤
      (3 * S.numLogical + 1) * √(2 * Fintype.card κ *
        (Fintype.card κ * log 2 - log (3 * S.numLogical + 1))) +
      Fintype.card κ * (3 * (S.rank : ℝ) + 1) := by
  obtain ⟨f, hf⟩ := S.exists_free_embedding
  let g := fun j => Symp.comap f (M j).toSymp
  have h : Separate g := separate_iff.mpr (hM.free_restriction hd f hf)
  have hs := h.abs_deviation
  rw [Fintype.card_fin] at hs
  have hu (j : κ) : |3 * (Fintype.card ι : ℝ) - 4 * (M j).weight| ≤
      |3 * (S.numLogical : ℝ) + 1 - 4 * Symp.weight (g j)| + (3 * (S.rank : ℝ) + 1) := by
    have hl : Symp.weight (g j) ≤ (M j).weight := Symp.weight_comap_le f (M j).toSymp
    have hv : (M j).weight + S.numLogical ≤ Symp.weight (g j) + Fintype.card ι := by
      have h := Symp.weight_add_card_le_comap f (M j).toSymp
      rw [Fintype.card_fin] at h
      exact h
    have hn := S.rank_add_numLogical
    rify at hl hv hn
    have ha := le_abs_self (3 * (S.numLogical : ℝ) + 1 - 4 * Symp.weight (g j))
    have hb := neg_le_abs (3 * (S.numLogical : ℝ) + 1 - 4 * Symp.weight (g j))
    apply abs_le.mpr
    constructor <;> linarith
  refine (sum_le_sum (fun j _ => hu j)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  exact add_le_add_left hs _

end StabCode
