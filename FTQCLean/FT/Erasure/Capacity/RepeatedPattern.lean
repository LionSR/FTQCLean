/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.Parallel
import FTQCLean.FT.Erasure.Capacity.RestrictionFidelity
import FTQCLean.FT.Noise.TailBounds.SharpDifferences

/-!
# Finite-length threshold on repeated arrays

The code can couple the arrays arbitrarily. If changing the outcome
on one array can newly erase at most D sites, the logical leakage can
increase by at most 2D. McDiarmid's exponential moment then places the
direct and converse bounds at the same optimized net logical count.
No order or factorization of the loss rule within an array is needed.
-/

open Finset Real

namespace PatternLoss

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  {X : Ω → Finset ι} {u : Ω → ℝ} {m k D : ℕ} {L t : ℝ}

/-- The optimum net logical count in bits on m arrays. -/
noncomputable def repeatedOptimum (X : Ω → Finset ι) (u : Ω → ℝ) (m : ℕ) : ℝ :=
  stabilizerOptimum (parallel (Fin m) X) (DiscreteEntropy.iid (M := Fin m) u)

omit [Fintype Ω] in
theorem logicalCount_change (S : StabCode (ι × Fin m)) {x y : Fin m → Ω} {j : Fin m}
    (hxy : ∀ i, i ≠ j → x i = y i) :
    S.logicalCount (parallel (Fin m) X x) ≤ S.logicalCount (parallel (Fin m) X y) +
      2 * (X (x j) \ X (y j)).card := by
  let A := parallel (Fin m) X x
  let B := parallel (Fin m) X y
  have he (z : ι × Fin m) (hz : z ∈ A \ B) : z.2 = j := by
    simp only [A, B, mem_sdiff, mem_parallel] at hz
    by_contra hn
    exact hz.2 (hxy z.2 hn ▸ hz.1)
  have h : (A \ B).card ≤ (X (x j) \ X (y j)).card := by
    refine card_le_card_of_injOn Prod.fst (fun z hz => ?_) (fun z hz w hw e =>
      Prod.ext e ((he z hz).trans (he w hw).symm))
    simpa only [A, B, mem_coe, mem_sdiff, mem_parallel, he z hz] using hz
  have hl := S.logicalCount_le_add_of_subset (inter_subset_left (s₁ := A) (s₂ := B))
  have hm := S.logicalCount_mono (inter_subset_right (s₁ := A) (s₂ := B))
  have hc := card_sdiff_add_card_inter A B
  change S.logicalCount A ≤ S.logicalCount B + _
  omega

variable (hD : ∀ a b, (X a \ X b).card ≤ D)
  (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1)

include hD hp hu in
/-- A single radius controls the moment for every global stabilizer. -/
theorem logicalMoment_parallel (S : StabCode (ι × Fin m)) (t : ℝ) :
    ∑ a, DiscreteEntropy.iid (M := Fin m) u a *
        exp (t * S.logicalCount (parallel (Fin m) X a)) ≤
      exp (t * meanLogical (parallel (Fin m) X) S (DiscreteEntropy.iid (M := Fin m) u) +
        t ^ 2 * (m * (D : ℝ) ^ 2) / 2) := by
  let f (a : Fin m → Ω) : ℝ := S.logicalCount (parallel (Fin m) X a)
  have hl (x y : Fin m → Ω) (j) (hxy : ∀ i, i ≠ j → x i = y i) :
      f x ≤ f y + 2 * D := by
    unfold f
    exact_mod_cast (logicalCount_change (X := X) S hxy).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hD _ _)) _)
  have hf : BoundedDifferences.BD (fun _ => (2 : ℝ) * D) f := by
    intro x y j hxy
    exact abs_le.mpr ⟨by linarith [hl y x j fun i hi => (hxy i hi).symm],
      by linarith [hl x y j hxy]⟩
  have hm := BoundedDifferences.mgf_le_sharp hp hu hf t
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  let M := meanLogical (parallel (Fin m) X) S (DiscreteEntropy.iid (M := Fin m) u)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm (exp_pos (t * M)).le).trans_eq ?_)
  · rw [mul_sum]
    apply le_of_eq
    refine sum_congr rfl fun a _ => ?_
    change DiscreteEntropy.iid (M := Fin m) u a * exp (t * f a) =
      exp (t * M) * (DiscreteEntropy.iid (M := Fin m) u a * exp (t * (f a - M)))
    rw [mul_left_comm (exp _), ← exp_add]
    ring_nf
  rw [← exp_add]
  congr 1
  unfold M
  ring

include hD hp hu in
/-- **Direct bound.** One encoder and decoder satisfy all tilts in
the indicated interval simultaneously. -/
theorem exists_parallel_code (hgap : k + L ≤ repeatedOptimum X u m) (hL : 0 ≤ L) :
    ∃ (S : StabCode (ι × Fin m)) (_ : S.numLogical = k)
      (U : Encoder S.codeSpace (Fin (2 ^ k)))
      (V : KrausFamily (ι × Fin m → Option F2) (Fin (2 ^ k))),
      V.IsTP ∧ ∀ t : ℝ, 0 ≤ t → t ≤ log 2 →
      1 - fidelity (parallel (Fin m) X) (DiscreteEntropy.iid (M := Fin m) u)
        (KrausFamily.single U.toMatrix) V ≤ exp (-t * L + t ^ 2 * (m * (D : ℝ) ^ 2) / 2) := by
  have hv := DiscreteEntropy.iid_nonneg (M := Fin m) hp
  obtain ⟨T, he⟩ := exists_optimum (parallel (Fin m) X) (DiscreteEntropy.iid (M := Fin m) u)
  change _ = repeatedOptimum X u m at he
  rw [← he] at hgap
  have hk : k ≤ T.numLogical := by
    exact Nat.cast_le (α := ℝ) |>.mp ((le_add_of_nonneg_right hL).trans
      (hgap.trans (netLogical_le _ T hv)))
  obtain ⟨S, _, hs, U, V, hd, hf⟩ := exists_refinement_error_le_moment
    (parallel (Fin m) X) T hk hv (DiscreteEntropy.sum_iid (M := Fin m) hu)
  refine ⟨S, hs, U, V, hd, fun t ht ht' => (hf t ht ht').trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (logicalMoment_parallel hD hp hu T t) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  unfold netLogical at hgap
  linarith only [mul_le_mul_of_nonneg_left hgap ht]

include hD hp hu in
/-- **Strong converse for stabilizer encoders.** The decoder is arbitrary. -/
theorem parallel_fidelity_le {S : StabCode (ι × Fin m)}
    (hgap : repeatedOptimum X u m + L ≤ S.numLogical)
    {K : Type} [Fintype K] [DecidableEq K] (U : Encoder S.codeSpace K)
    {V : KrausFamily (ι × Fin m → Option F2) K} (hd : V.IsTP) (ht : 0 ≤ t) (ht' : t ≤ log 2) :
    fidelity (parallel (Fin m) X) (DiscreteEntropy.iid (M := Fin m) u)
      (KrausFamily.single U.toMatrix) V ≤ exp (-t * L + t ^ 2 * (m * (D : ℝ) ^ 2) / 2) := by
  have hv := DiscreteEntropy.iid_nonneg (M := Fin m) hp
  refine (fidelity_le _ hv U hd).trans ?_
  refine (inverseClasses_le_laplace _ S hv ht').trans ?_
  refine (logicalMoment_parallel hD hp hu S (-t)).trans (exp_le_exp.mpr ?_)
  have h := le_stabilizerOptimum (parallel (Fin m) X) (DiscreteEntropy.iid (M := Fin m) u) S
  change _ ≤ repeatedOptimum X u m at h
  unfold netLogical at h
  rw [neg_sq]
  linarith only [mul_le_mul_of_nonneg_left hgap ht, mul_le_mul_of_nonneg_left h ht]

end PatternLoss
