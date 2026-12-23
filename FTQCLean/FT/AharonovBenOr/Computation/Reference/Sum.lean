/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Gauge

/-!
# A stochastic mixture with an exact channel off one exceptional event
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem sum_diamond {p : I → Process X Y} {a : I → ℝ} (s : Finset I)
    (h : ∀ i ∈ s, Diamond (p i) (a i)) : Diamond (∑ i ∈ s, p i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    simpa only [sub_self] using (Diamond.refl (0 : Process X Y))
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

def combine [Fintype I] (p : I → ℝ) (L : I → Process X Y) :=
  ∑ i, (p i : ℂ) • L i

theorem except_diamond [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {L : I → Process X Y} (hl : ∀ i, Diamond (L i) 1)
    {K : Process X Y} (hk : Diamond K 1) (bad : I → Prop) [DecidablePred bad]
    (he : ∀ i, ¬bad i → L i = K) :
    Diamond (combine p L - K) (2 * ∑ i with bad i, p i) := by
  have hf : combine p L - K = ∑ i with bad i, (p i : ℂ) • (L i - K) := by
    rw [sum_filter]
    have hv (i : I) : (if bad i then (p i : ℂ) • (L i - K) else 0) =
        (p i : ℂ) • (L i - K) := by
      split
      · rfl
      next h => rw [he i h, sub_self, smul_zero]
    simp only [hv]
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, ← Complex.ofReal_sum,
      hs, Complex.ofReal_one, one_smul, combine]
  rw [hf, mul_sum]
  refine sum_diamond _ fun i _ => ?_
  simpa only [Complex.norm_real, Real.norm_of_nonneg (hp i), one_add_one_eq_two,
    mul_comm] using ((hl i).sub hk).scale (p i : ℂ)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
