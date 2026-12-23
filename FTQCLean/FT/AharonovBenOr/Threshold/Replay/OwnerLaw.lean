/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ProductLaw

/-!
# Charging faults to their actual parent occurrences

Each occupied implementation slot has a unique parent. Add one
virtual occurrence per parent. The stochastic rate is at most the
sum of all these rates, even with arbitrary correlations across the
physical slots and a side record.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.Draw

noncomputable section

variable {I J K Ω O : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype Ω] [Fintype O]
    {m k r s : ℕ} {η δ q : ℝ}

open PhysicalClock

theorem push (law : FaultRecordLaw I Ω) (owner : I → J)
    (hb : ∀ j, ∑ i with owner i = j, law.rates i ≤ q) :
    IsLocalStochastic (fun S => ∑ o, law.pushJoint (fun F _ => F.image owner) S o)
      (fun _ => q) := by
  classical
  let W (j : J) := (univ.filter (fun i => owner i = j)).image (fun i => ({i} : Finset I))
  apply law.pushJoint_localStochastic _ (fun _ => W)
  · intro T F _ _ hT
    have hh (j) (hj : j ∈ T) : ∃ i ∈ F, owner i = j := mem_image.mp (hT hj)
    choose f hf using hh
    let S (j) := if h : j ∈ T then ({f j h} : Finset I) else ∅
    refine ⟨S, ?_, ?_⟩
    · intro j hj
      rw [show S j = {f j hj} from dite_eq_left hj]
      exact ⟨mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, (hf j hj).2⟩, rfl⟩,
        singleton_subset_iff.mpr (hf j hj).1⟩
    intro j hj k hk h
    simp only [S, dite_eq_left hj, dite_eq_left hk, disjoint_singleton]
    intro he
    exact h ((hf j hj).2.symm.trans ((congrArg owner he).trans (hf k hk).2))
  intro _ j _
  unfold FaultRecordLaw.budget W
  rw [sum_image (by intro a _ b _ he; exact singleton_injective he)]
  simpa only [prod_singleton] using hb j

omit [Fintype J] in
theorem owner_mix [Finite J] (law : FaultRecordLaw I Ω) (owner : I → J)
    (hb : ∀ j, ∑ i with owner i = j, law.rates i ≤ q)
    (wire : K × Address m r → Option J) (k : ℕ) (hw : ReuseLE wire 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (out : Finset I × Ω → O → ℝ)
    (hout : ∀ x, IsProbDist (out x)) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (he : ∀ x, coarse wire k (x.1.image owner) = ∅ → out x = ideal) :
    statDist (mix law out) ideal ≤ Fintype.card K * bound m k q r := by
  let := Fintype.ofFinite J
  let p := law.pushLaw (fun F _ => F.image owner) (fun _ => q) (push law owner hb)
  have hs := coarse_stochastic p wire k hw hq hq1 (fun _ => (pow_one q).symm.le)
  let marked (F : Finset I) := coarse wire k (F.image owner)
  have hm : (∑ x : Finset I × Ω with (marked x.1).Nonempty, law.joint x.1 x.2) ≤
      Fintype.card K * bound m k q r := by
    rw [sum_pairs law marked Finset.Nonempty]
    simpa only [sum_const, card_univ, nsmul_eq_mul, p, marked,
      FaultRecordLaw.pushJoint_pushLaw] using hs.sum_nonempty_le
  exact (statDist_mixture_le (fun _ => law.joint_nonneg _ _)
    (by rw [Fintype.sum_prod_type]; exact law.stochastic.sum_eq_one) hout hi
    (fun x => (marked x.1).Nonempty) (fun x h => he x (not_nonempty_iff_eq_empty.mp h))).trans hm

def parent (i : I ↪ J × Fin s) : I ⊕ J → J := Sum.elim (Prod.fst ∘ i) id

theorem parent_rate (law : FaultRecordLaw I Ω) (i : I ↪ J × Fin s)
    (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (he : 0 ≤ η) (hr : ∀ x, law.rates x ≤ η) (j : J) :
    ∑ x with parent i x = j, (withCoins law J δ h₀ h₁).rates x ≤ s * η + δ := by
  let V := univ.filter (fun x => (i x).1 = j)
  have hc : V.card ≤ s := by
    rw [← Fintype.card_fin s]
    refine card_le_card_of_injOn (fun x => (i x).2) (fun _ _ => mem_univ _) ?_
    intro x hx y hy e
    exact i.injective (Prod.ext (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) e)
  have hb : ∑ x ∈ V, law.rates x ≤ (s : ℝ) * η :=
    (sum_le_sum fun x _ => hr x).trans (by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) he)
  rw [sum_filter, Fintype.sum_sum_type]
  have heq : (∑ y : J, if y = j then δ else (0 : ℝ)) = δ := by
    rw [← sum_filter, filter_eq', ite_eq_left (mem_univ _), sum_singleton]
  change (∑ a, if (i a).1 = j then law.rates a else 0) +
    (∑ y : J, if y = j then δ else (0 : ℝ)) ≤ _
  rw [heq]
  exact add_le_add (by simpa only [V, sum_filter] using hb) le_rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.Draw
