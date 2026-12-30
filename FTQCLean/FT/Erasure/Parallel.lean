/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.SupportOdds
import FTQCLean.ForMathlib.Coding.ChannelCoding
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Tensorization of support odds for correlated erasures

Independent uses of one array may still have arbitrary correlations
inside each array. For a joint support meeting b distinct copies, the
bound on complete-loss odds improves from r to r^b.
-/

open Finset

namespace PatternLoss

variable {ι κ Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {X : Ω → Finset ι} {u : Ω → ℝ} {q : ℝ}

/-- Loss on copies indexed by κ. The outcomes specify one pattern per copy. -/
def parallel (κ : Type) [Fintype κ] (X : Ω → Finset ι) (a : κ → Ω) : Finset (ι × κ) :=
  univ.filter fun x => x.1 ∈ X (a x.2)

/-- Independent column weights. -/
noncomputable abbrev productWeight (κ : Type) [Fintype κ] (u : Ω → ℝ) : (κ → Ω) → ℝ :=
  DiscreteEntropy.iid u

variable (κ)

omit [DecidableEq κ] [Fintype Ω] in
theorem productWeight_nonneg (hu : ∀ a, 0 ≤ u a) (a : κ → Ω) :
    0 ≤ productWeight κ u a := DiscreteEntropy.iid_nonneg hu a

theorem sum_productWeight (hu : ∑ a, u a = 1) : ∑ a, productWeight κ u a = 1 :=
  DiscreteEntropy.sum_iid hu

variable {κ}

omit [DecidableEq κ] [Fintype Ω] in
@[simp] theorem mem_parallel {x : ι × κ} {a : κ → Ω} :
    x ∈ parallel κ X a ↔ x.1 ∈ X (a x.2) := by simp [parallel]

omit [Fintype Ω] in
theorem parallel_compl (X : Ω → Finset ι) (a : κ → Ω) :
    (parallel κ X a)ᶜ = parallel κ (fun t => (X t)ᶜ) a := by
  ext
  simp

/-- The joint probability that a subset is fully contained in the
chosen region factors over columns. -/
theorem parallel_mass (X : Ω → Finset ι) (u : Ω → ℝ) (T : Finset (ι × κ)) :
    (∑ a with T ⊆ parallel κ X a, productWeight κ u a) =
      ∏ k, ∑ a with ({i | (i, k) ∈ T} : Finset ι) ⊆ X a, u a := by
  simp_rw [sum_filter]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold productWeight DiscreteEntropy.iid
  rw [Fintype.prod_ite_zero]
  have he : T ⊆ parallel κ X a ↔ ∀ k, ({i | (i, k) ∈ T} : Finset ι) ⊆ X (a k) := by
    constructor
    · exact fun h k i hi => mem_parallel.mp (h (mem_filter.mp hi).2)
    rintro h ⟨i, k⟩ hi
    exact mem_parallel.mpr (h k (mem_filter.mpr ⟨mem_univ _, hi⟩))
  simp only [he]

theorem productWeight_marginal (hu : ∑ a, u a = 1) (k : κ) (f : Ω → ℝ) :
    ∑ a, productWeight κ u a * f (a k) = ∑ b, u b * f b := by
  have h := Fintype.prod_sum fun j : κ => fun b => u b * (if j = k then f b else 1)
  have ha (a : κ → Ω) : (∏ j, u (a j) * (if j = k then f (a j) else 1)) =
      productWeight κ u a * f (a k) := by
    rw [prod_mul_distrib, prod_ite_eq']
    simp [productWeight, DiscreteEntropy.iid]
  have hb (j : κ) : (∑ b, u b * (if j = k then f b else 1)) =
      if j = k then ∑ b, u b * f b else 1 := by
    by_cases hj : j = k <;> simp [hj, hu]
  simpa only [ha, hb, prod_ite_eq', mem_univ, ite_true] using h.symm

/-- **Odds exponent.** The exponent is exactly the number of copies
touched by the joint test, with no restriction on its shape in each copy. -/
theorem SupportOdds.parallel_power (h : SupportOdds X u q) (hu : ∀ a, 0 ≤ u a)
    (hq : 0 < q) (T : Finset (ι × κ)) :
    (∑ a with T ⊆ parallel κ X a, productWeight κ u a) ≤
      ((1 - q) / q) ^ (T.image Prod.snd).card *
        ∑ a with T ⊆ (parallel κ X a)ᶜ, productWeight κ u a := by
  let r := (1 - q) / q
  let B (k : κ) := univ.filter fun i => (i, k) ∈ T
  have he (k : κ) : k ∈ T.image Prod.snd ↔ (B k).Nonempty := by
    simp [B, Finset.Nonempty]
  have hr : r ^ (T.image Prod.snd).card =
      ∏ k, if (B k).Nonempty then r else 1 := by
    have ht : T.image Prod.snd = univ.filter fun k => (B k).Nonempty := by
      ext k
      simp only [he, mem_filter, mem_univ, true_and]
    rw [ht, ← prod_const, prod_filter]
  simp_rw [parallel_compl]
  rw [parallel_mass, parallel_mass, hr, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hu _) fun k _ => ?_
  change (∑ a with B k ⊆ X a, u a) ≤
    (if (B k).Nonempty then r else 1) * ∑ a with B k ⊆ (X a)ᶜ, u a
  split
  next ht =>
    unfold r
    rw [div_mul_eq_mul_div, le_div_iff₀' hq]
    exact h _ ht
  next ht => simp [not_nonempty_iff_eq_empty.mp ht]

theorem SupportOdds.parallel (h : SupportOdds X u q) (κ : Type) [Fintype κ] [DecidableEq κ]
    (hu : ∀ a, 0 ≤ u a) (hq : 1 / 2 ≤ q) (hq' : q ≤ 1) :
    SupportOdds (PatternLoss.parallel κ X) (productWeight κ u) q := by
  have hp : 0 < q := by linarith
  intro T hT
  rw [← le_div_iff₀' hp, ← div_mul_eq_mul_div]
  refine (h.parallel_power hu hp T).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => productWeight_nonneg κ hu _))
  exact pow_le_of_le_one (by exact div_nonneg (sub_nonneg.mpr hq') hp.le)
    ((div_le_one hp).mpr (by linarith)) (card_pos.mpr (hT.image Prod.snd)).ne'

end PatternLoss
