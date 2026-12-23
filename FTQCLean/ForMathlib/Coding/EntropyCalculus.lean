/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ShannonEntropy
import Mathlib.Algebra.BigOperators.Field

/-!
# Entropy of random variables on a finite probability space

A probability vector `r` on a finite type `Ω` and a map `F : Ω → T` give the law of `F`.
`ent r F` is the Shannon entropy of that law.

## Main results

* `DiscreteEntropy.ent_eq`: `H(F) = E[-log P(F)]`.
* `DiscreteEntropy.ent_le_of_factor`: entropy does not increase under deterministic maps.
* `DiscreteEntropy.ent_submod`: **submodularity**
  `H(K, F, G) + H(K) ≤ H(K, F) + H(K, G)`, i.e. conditional mutual information is nonnegative.
-/

open Finset Real

namespace DiscreteEntropy

variable {Ω T S X Y Z : Type*} [Fintype Ω]

/-- The law of `F : Ω → T` under the weights `r`. -/
def law [DecidableEq T] (r : Ω → ℝ) (F : Ω → T) (t : T) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => F ω = t), r ω

/-- The entropy of `F` under `r`. -/
noncomputable def ent [Fintype T] [DecidableEq T] (r : Ω → ℝ) (F : Ω → T) : ℝ := H (law r F)

section Law

variable [DecidableEq T] {r : Ω → ℝ}

theorem law_eq_sum (r : Ω → ℝ) (F : Ω → T) (t : T) :
    law r F t = ∑ ω, r ω * if F ω = t then 1 else 0 := by
  rw [law, sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp

theorem law_nonneg (hr : ∀ ω, 0 ≤ r ω) (F : Ω → T) (t : T) : 0 ≤ law r F t :=
  sum_nonneg fun ω _ => hr ω

theorem le_law (hr : ∀ ω, 0 ≤ r ω) (F : Ω → T) (ω : Ω) : r ω ≤ law r F (F ω) :=
  single_le_sum (fun ω _ => hr ω) (by simp)

theorem sum_law_mul [Fintype T] (r : Ω → ℝ) (F : Ω → T) (g : T → ℝ) :
    ∑ t, law r F t * g t = ∑ ω, r ω * g (F ω) := by
  rw [← sum_fiberwise univ F (fun ω => r ω * g (F ω))]
  refine sum_congr rfl fun t _ => ?_
  rw [law, sum_mul]
  refine sum_congr rfl fun ω hω => ?_
  rw [(mem_filter.1 hω).2]

theorem sum_law [Fintype T] (r : Ω → ℝ) (F : Ω → T) : ∑ t, law r F t = ∑ ω, r ω := by
  simpa using sum_law_mul r F (fun _ => 1)

theorem ent_eq [Fintype T] (r : Ω → ℝ) (F : Ω → T) :
    ent r F = ∑ ω, r ω * -log (law r F (F ω)) := by
  rw [ent, H_eq_sum_mul_neg_log, sum_law_mul r F (fun t => -log (law r F t))]

theorem ent_nonneg [Fintype T] (hr : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (F : Ω → T) :
    0 ≤ ent r F :=
  H_nonneg (law_nonneg hr F) (by rw [sum_law, hr1])

/-- Entropy does not increase under a deterministic map: if `F = φ ∘ G` then `H(F) ≤ H(G)`. -/
theorem ent_le_of_factor [Fintype T] [Fintype S] [DecidableEq S] (hr : ∀ ω, 0 ≤ r ω)
    {F : Ω → T} {G : Ω → S} (φ : S → T) (hF : ∀ ω, F ω = φ (G ω)) : ent r F ≤ ent r G := by
  rw [ent_eq, ent_eq]
  refine sum_le_sum fun ω _ => ?_
  rcases (hr ω).eq_or_lt with h | h
  · rw [← h]
    simp
  · refine mul_le_mul_of_nonneg_left (neg_le_neg ?_) h.le
    refine log_le_log (h.trans_le (le_law hr G ω)) ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hr _
    intro ω' hω'
    simp only [mem_filter, mem_univ, true_and] at hω' ⊢
    rw [hF, hF, hω']

/-- Two maps that determine each other have the same entropy. -/
theorem ent_eq_of_factor [Fintype T] [Fintype S] [DecidableEq S] (hr : ∀ ω, 0 ≤ r ω)
    {F : Ω → T} {G : Ω → S} (φ : S → T) (ψ : T → S) (hF : ∀ ω, F ω = φ (G ω))
    (hG : ∀ ω, G ω = ψ (F ω)) : ent r F = ent r G :=
  le_antisymm (ent_le_of_factor hr φ hF) (ent_le_of_factor hr ψ hG)

/-- A constant map has zero entropy. -/
theorem ent_const [Fintype T] (hr1 : ∑ ω, r ω = 1) (c : T) : ent r (fun _ => c) = 0 := by
  rw [ent_eq]
  have : law r (fun _ => c) c = 1 := by simp [law, hr1]
  simp [this]

/-- A map into a subsingleton type has zero entropy. -/
theorem ent_subsingleton [Fintype T] [Subsingleton T] (hr : ∀ ω, 0 ≤ r ω)
    (hr1 : ∑ ω, r ω = 1) (F : Ω → T) : ent r F = 0 := by
  rcases isEmpty_or_nonempty Ω with hΩ | hne
  · simp [ent_eq]
  · obtain ⟨ω₀⟩ := hne
    refine le_antisymm ?_ (ent_nonneg hr hr1 F)
    calc ent r F ≤ ent r (fun _ : Ω => ()) :=
          ent_le_of_factor hr (fun _ => F ω₀) fun ω => Subsingleton.elim _ _
      _ = 0 := ent_const hr1 ()

end Law

section Submod

variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  {r : Ω → ℝ}

omit [Fintype Z] in
theorem sum_law_pair (r : Ω → ℝ) (K : Ω → Z) (F : Ω → X) (z : Z) :
    ∑ x, law r (fun ω => (K ω, F ω)) (z, x) = law r K z := by
  simp_rw [law_eq_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [Prod.mk.injEq, ite_and]
  by_cases hK : K ω = z <;> simp [hK]

theorem exists_of_law_pos {F : Ω → T} [DecidableEq T] {t : T}
    (h : 0 < law r F t) : ∃ ω, F ω = t ∧ 0 < r ω := by
  by_contra hne
  push Not at hne
  have : law r F t ≤ 0 := sum_nonpos fun ω hω => hne ω (mem_filter.1 hω).2
  linarith

/-- **Submodularity of entropy**: `H(K, F, G) + H(K) ≤ H(K, F) + H(K, G)`. -/
theorem ent_submod (hr : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (K : Ω → Z) (F : Ω → X)
    (G : Ω → Y) :
    ent r (fun ω => (K ω, F ω, G ω)) + ent r K ≤
      ent r (fun ω => (K ω, F ω)) + ent r (fun ω => (K ω, G ω)) := by
  set W : Ω → Z × X × Y := fun ω => (K ω, F ω, G ω) with hW
  set KF : Ω → Z × X := fun ω => (K ω, F ω) with hKF
  set KG : Ω → Z × Y := fun ω => (K ω, G ω) with hKG
  let q : Z × X × Y → ℝ := fun t => law r KF (t.1, t.2.1) * law r KG (t.1, t.2.2) / law r K t.1
  have hq0 : ∀ t, 0 ≤ q t := fun t =>
    div_nonneg (mul_nonneg (law_nonneg hr _ _) (law_nonneg hr _ _)) (law_nonneg hr _ _)
  have hq1 : ∑ t, q t ≤ 1 := by
    have : ∑ t, q t = ∑ z, law r K z * law r K z / law r K z := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun z _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [q]
      simp_rw [← sum_div, ← sum_mul_sum]
      rw [sum_law_pair, sum_law_pair]
    rw [this, ← hr1, ← sum_law r K]
    refine sum_le_sum fun z _ => ?_
    rcases eq_or_ne (law r K z) 0 with h | h
    · simp [h]
    · rw [mul_div_assoc, div_self h, mul_one]
  have hpos : ∀ ω, 0 < r ω → 0 < law r KF (KF ω) ∧ 0 < law r KG (KG ω) ∧ 0 < law r K (K ω) :=
    fun ω h => ⟨h.trans_le (le_law hr _ ω), h.trans_le (le_law hr _ ω),
      h.trans_le (le_law hr _ ω)⟩
  have hpq : ∀ t, 0 < law r W t → 0 < q t := by
    intro t ht
    obtain ⟨ω, rfl, hω⟩ := exists_of_law_pos ht
    obtain ⟨h1, h2, h3⟩ := hpos ω hω
    exact div_pos (mul_pos h1 h2) h3
  have key := gibbs (law_nonneg hr W) (by rw [sum_law, hr1]) hq0 hq1 hpq
  rw [sum_law_mul r W (fun t => log (q t))] at key
  have hsplit : ∑ ω, r ω * log (q (W ω)) = ∑ ω, r ω * log (law r KF (KF ω)) +
      ∑ ω, r ω * log (law r KG (KG ω)) - ∑ ω, r ω * log (law r K (K ω)) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hr ω).eq_or_lt with h | h
    · rw [← h]
      simp
    · obtain ⟨h1, h2, h3⟩ := hpos ω h
      simp only [q, W, KF, KG]
      rw [log_div (mul_pos h1 h2).ne' h3.ne', log_mul h1.ne' h2.ne']
      ring
  rw [hsplit] at key
  change H (law r W) ≤ _ at key
  rw [← ent, ent_eq r W] at key
  rw [ent_eq r W, ent_eq r K, ent_eq r KF, ent_eq r KG]
  simp only [mul_neg, sum_neg_distrib] at key ⊢
  linarith

end Submod

end DiscreteEntropy
