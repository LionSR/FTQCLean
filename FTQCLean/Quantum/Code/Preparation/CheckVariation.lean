/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.ProtectedVariation
import FTQCLean.Quantum.Code.Preparation.WeightedChecks
import FTQCLean.Quantum.Code.Preparation.CompatibleTests

/-!
# Variation of a coherent filter under shallow preparation

Delete the failed checks that could be changed by one transported
input test. A filter of the remaining checks commutes with that test.
Summing the squared differences with the undeleted filter bounds its
mass on any protected band. Neither the number of workspace sites nor
the size of the accepted list appears in this inequality.
-/

open Matrix Finset

namespace QCode

variable {ι X κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    [Fintype κ] [DecidableEq κ] [Fintype Ω] {Q : QCode (ι → X)} {P : JointTests κ (ι → X)}
    {V : Ω → QCode (ι → X)} {F : Ω → Finset κ} {U : Matrix (ι → X) (ι → X) ℂ}
    {s t w δ : ℕ} {g : ℝ}

/-- How many checks can change at one input and how many inputs can
affect each check. -/
theorem Spread.affected_bounds (h : Spread U s t) (T : κ → Finset ι)
    (hs : ∀ k, (P.joint {k}).IsSupportedOn (T k))
    (hδ : ∀ i, #{k | i ∈ T k} ≤ δ) (x : ι → X) :
    let D := P.affected (inputTests h.unitary x)
    (∀ i, (D i).card ≤ s * δ) ∧ (∀ k, #{i | k ∈ D i} ≤ t * (T k).card) := by
  classical
  intro D
  obtain ⟨ha, hb⟩ := h.conflicts T hs hδ
  refine ⟨fun i => (card_le_card ?_).trans (ha i), fun k => (card_le_card ?_).trans (hb k)⟩
  · intro k hk
    exact mem_filter.2 ⟨mem_univ _, fun hc => JointTests.mem_affected.1 hk (hc x)⟩
  · intro i hi
    exact mem_filter.2 ⟨mem_univ _, fun hc =>
      JointTests.mem_affected.1 (mem_filter.1 hi).2 (hc x)⟩

private theorem sum_incidence {α β : Type*} [Fintype α] [DecidableEq β]
    (T : α → Finset β) (A : Finset β) (h : ∀ j, T j ⊆ A) :
    ∑ j, (T j).card = ∑ i ∈ A, #{j | i ∈ T j} := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (h j)]

/-- Total influence counts backward spread times total support size.
Only sites in the union of the check supports enter the estimate. -/
theorem sum_affected_le {D : ι → Finset κ} {T : κ → Finset ι}
    (hb : ∀ k, #{i | k ∈ D i} ≤ t * (T k).card)
    (hδ : ∀ i, #{k | i ∈ T k} ≤ δ) :
    ∑ i, (D i).card ≤ t * ((univ.biUnion T).card * δ) := by
  rw [sum_incidence D univ (fun _ => subset_univ _)]
  refine le_trans (sum_le_sum (fun k _ => hb k)) ?_
  rw [← mul_sum, sum_incidence T (univ.biUnion T) (fun j =>
    subset_biUnion_of_mem T (mem_univ j))]
  exact Nat.mul_le_mul_left t ((sum_le_sum fun i _ => hδ i).trans_eq
    (by rw [sum_const, smul_eq_mul]))

namespace CheckBand

/-- **Variation by deletion.** The supports of the comparisons can
depend on the input, the circuit and the check measurements. -/
theorem variation (hP : (⊤ : QCode (ι → X)).CheckBand P univ V F)
    {c : ι → ℝ} (hp : Q.InputGap U g c) (hc₀ : ∀ i, 0 ≤ c i) (h : Spread U s t)
    (f : Finset κ → ℝ) (hf : ∀ y, f (F y) ≠ 0 → V y ≤ Q) (x : ι → X) :
    let D := P.affected (inputTests h.unitary x)
    let p := fun y => ‖WithLp.toLp 2 ((V y).projMatrix *ᵥ U.col x)‖ ^ 2
    g * ∑ y, p y * f (F y) ^ 2 ≤
      ∑ y, p y * ∑ i, (f (F y) - f (F y \ D i)) ^ 2 * c i := by
  intro D p
  let I := inputTests h.unitary x
  let g := fun (i : ι) (A : Finset κ) => f (A \ D i)
  have hc (i) : Commute (reweight V F (g i)) (I.joint {i}) := by
    apply hP.commute_reweight
    intro a b hab
    apply congrArg f
    ext k
    rw [mem_sdiff, mem_sdiff]
    by_cases hk : k ∈ D i
    · simp [hk]
    · have he : Commute (P.joint {k}) (I.joint {i}) :=
        by_contra fun hn => hk (JointTests.mem_affected.2 hn)
      rw [hab k he]
  have hi (i) : I.joint {i} *ᵥ U.col x = U.col x := by
    have he : I.joint univ *ᵥ U.col x = U.col x := inputTests_apply h.unitary x
    conv_lhs => rw [← he]
    rw [mulVec_mulVec, I.union, union_eq_right.2 (subset_univ _), he]
  have hv (i) : I.joint {i} *ᵥ (reweight V F (g i) *ᵥ U.col x) =
      reweight V F (g i) *ᵥ U.col x := by
    rw [mulVec_mulVec, ← (hc i).eq, ← mulVec_mulVec, hi]
  have ht := hp.variation hc₀ h.unitary x (reweight_mem hf (U.col x)) _ hv
  simp only [← sub_mulVec, reweight_sub, hP.norm_sq_reweight, Pi.sub_apply] at ht
  simp_rw [Finset.sum_mul] at ht
  rw [sum_comm] at ht
  conv_rhs => simp only [Finset.mul_sum, ← mul_assoc]
  exact ht

end CheckBand

end QCode
