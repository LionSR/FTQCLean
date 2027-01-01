/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.MinimalRisk
import FTQCLean.ForMathlib.Coding.SupportBall
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The exact remainder after protecting part of a layer

A `(k+1)`-set requires a new term only if all of its `k`-subsets
are protected. At `k=2` these are precisely triangles in the
protected-pair graph. Double counting gives a remainder which
scales with the covered part, even if very few sets are covered.
-/

open Finset

namespace IsLocalStochastic

variable {X : Type*} [Fintype X] [DecidableEq X] {t k : ℕ} {A : Finset (Finset X)}

omit [Fintype X] [DecidableEq X] in
/-- Cost of any constant-size witness family. -/
theorem cost_layer {H : Finset (Finset X)} (hh : ∀ U ∈ H, #U = t) (p : ℝ) :
    cost H p = #H * p ^ t := by
  unfold cost
  rw [sum_congr rfl (fun U h => congrArg (fun a : ℕ => p ^ a) (hh U h)),
    sum_const, nsmul_eq_mul]

omit [DecidableEq X] in
theorem cost_full_layer (X : Type*) [Fintype X] (t : ℕ) (p : ℝ) :
    cost ((univ : Finset X).powersetCard t) p = (Fintype.card X).choose t * p ^ t := by
  rw [cost_layer (t := t) (fun U h => (mem_powersetCard.mp h).2), card_powersetCard, card_univ]

theorem EventBudget.layer (t : ℕ) (p : ℝ) :
    EventBudget (fun U : Finset X => t ≤ #U) p ((Fintype.card X).choose t * p ^ t) := by
  apply of_cover (H := (univ : Finset X).powersetCard t) _ (cost_full_layer X t p).le
  intro U hu
  obtain ⟨V, hv, he⟩ := exists_subset_card_eq hu
  exact ⟨V, mem_powersetCard.mpr ⟨subset_univ _, he⟩, hv⟩

/-- All `(k+1)`-cliques of a family of `k`-sets. -/
def nextCliques (A : Finset (Finset X)) (k : ℕ) :=
  ((univ : Finset X).powersetCard (k + 1)).filter fun U => U.powersetCard k ⊆ A

theorem mem_nextCliques {U : Finset X} :
    U ∈ nextCliques A k ↔ #U = k + 1 ∧ U.powersetCard k ⊆ A := by
  simp [nextCliques, mem_powersetCard]

theorem nextCliques_layer (B : Finset X) (hk : 0 < k) :
    nextCliques (B.powersetCard k) k = B.powersetCard (k + 1) := by
  ext U
  rw [mem_nextCliques, mem_powersetCard]
  constructor
  · rintro ⟨hu, hh⟩
    refine ⟨?_, hu⟩
    intro i hi
    obtain ⟨V, hv, hs, he⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hi)
      (show #({i} : Finset X) ≤ k by simpa) (by omega)
    exact (mem_powersetCard.mp (hh (mem_powersetCard.mpr ⟨hs, he⟩))).1
      (singleton_subset_iff.mp hv)
  exact fun h => ⟨h.2, powersetCard_mono h.1⟩

/-- Every complete extension contains `k+1` covered sets, each
with at most `n-k` extensions. Equality for the full layer. -/
theorem nextCliques_bound (ha : A ⊆ (univ : Finset X).powersetCard k) :
    #(nextCliques A k) * (k + 1) ≤ #A * (Fintype.card X - k) := by
  apply card_mul_le_card_mul (fun U V => V ⊆ U)
  · intro U hu
    obtain ⟨hc, hs⟩ := mem_nextCliques.mp hu
    have he : #(U.powersetCard k) = k + 1 := by
      rw [card_powersetCard, hc, Nat.choose_succ_self_right]
    refine he.symm.le.trans (card_le_card ?_)
    exact fun V hv => mem_filter.mpr ⟨hs hv, (mem_powersetCard.mp hv).1⟩
  intro V hv
  have he := (mem_powersetCard.mp (ha hv)).2
  have hw := card_filter_powersetCard_subset V univ (k + 1) (subset_univ _)
    (by omega)
  rw [he, card_univ, show k + 1 - k = 1 by omega, Nat.choose_one_right] at hw
  refine (card_le_card ?_).trans_eq hw
  exact fun U hu => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hu).1).1,
    (mem_filter.mp hu).2⟩

theorem remainder_disjoint (A : Finset (Finset X)) (k : ℕ) :
    Disjoint ((univ : Finset X).powersetCard k \ A) (nextCliques A k) := by
  apply disjoint_left.mpr
  intro U hu hv
  have := (mem_powersetCard.mp (mem_sdiff.mp hu).1).2
  have := (mem_nextCliques.mp hv).1
  omega

/-- Exact description of the minimal omitted supports. -/
theorem seeds_partial (ha : A ⊆ (univ : Finset X).powersetCard (t + 1)) :
    seeds (fun U => U ∉ univ.supportBall t ∪ A) =
      ((univ : Finset X).powersetCard (t + 1) \ A) ∪ nextCliques A (t + 1) := by
  have small (U : Finset X) (hu : #U ≤ t) : U ∈ univ.supportBall t ∪ A :=
    mem_union.mpr (.inl (mem_supportBall.mpr ⟨subset_univ _, hu⟩))
  have big (U : Finset X) (hu : t + 1 < #U) : U ∉ univ.supportBall t ∪ A := by
    intro hh
    rcases mem_union.mp hh with h | h
    · have := (mem_supportBall.mp h).2
      omega
    have := (mem_powersetCard.mp (ha h)).2
    omega
  ext U
  rw [mem_union, mem_sdiff, mem_powersetCard, mem_nextCliques, mem_seeds]
  constructor
  · rintro ⟨hu, hm⟩
    have hl : t + 1 ≤ #U := Nat.lt_of_not_ge fun h => hu (small _ h)
    rcases eq_or_lt_of_le hl with he | he
    · exact .inl ⟨⟨subset_univ _, he.symm⟩, fun h => hu (mem_union.mpr (.inr h))⟩
    have hc : #U = t + 1 + 1 := by
      obtain ⟨V, hv, ht⟩ := exists_subset_card_eq he
      by_contra hn
      exact hm V ⟨hv, fun h => by have := card_le_card h; omega⟩ (big V (by omega))
    refine .inr ⟨hc, ?_⟩
    intro V hv
    obtain ⟨hs, ht⟩ := mem_powersetCard.mp hv
    have hh := not_not.mp (hm V ⟨hs, fun h => by have := card_le_card h; omega⟩)
    exact (mem_union.mp hh).resolve_left (fun h => by have := (mem_supportBall.mp h).2; omega)
  rintro (⟨⟨_, he⟩, hu⟩ | ⟨he, hu⟩)
  · refine ⟨fun h => hu ((mem_union.mp h).resolve_left ?_), fun V hv hn =>
      hn (small _ (by have := card_lt_card hv; omega))⟩
    intro h
    have := (mem_supportBall.mp h).2
    omega
  refine ⟨big _ (by omega), fun V hv hn => hn ?_⟩
  have := card_lt_card hv
  by_cases hh : #V ≤ t
  · exact small V hh
  exact mem_union.mpr (.inr (hu (mem_powersetCard.mpr ⟨hv.1, by omega⟩)))

/-- Exact price polynomial before clipping at one. -/
theorem partial_cost (ha : A ⊆ (univ : Finset X).powersetCard (t + 1)) (p : ℝ) :
    cost (seeds (fun U => U ∉ univ.supportBall t ∪ A)) p =
      ((Fintype.card X).choose (t + 1) - (#A : ℝ)) * p ^ (t + 1) +
        #(nextCliques A (t + 1)) * p ^ (t + 2) := by
  let D := (univ : Finset X).powersetCard (t + 1) \ A
  have hm (U) (hu : U ∈ D) : #U = t + 1 := (mem_powersetCard.mp (mem_sdiff.mp hu).1).2
  have ht (U) (hu : U ∈ nextCliques A (t + 1)) : #U = t + 2 := (mem_nextCliques.mp hu).1
  rw [seeds_partial ha, show cost (D ∪ nextCliques A (t + 1)) p =
    cost D p + cost (nextCliques A (t + 1)) p from sum_union (remainder_disjoint _ _),
    cost_layer hm, cost_layer ht]
  unfold D
  rw [card_sdiff_of_subset ha, Nat.cast_sub (card_le_card ha), card_powersetCard, card_univ]

theorem partial_iff {p δ : ℝ} (ha : A ⊆ (univ : Finset X).powersetCard (t + 1))
    (hp : 0 ≤ p) (he : δ < 1) (hn : ((Fintype.card X - 1 : ℕ) : ℝ) * p ≤ 1) :
    EventBudget (fun U => U ∉ univ.supportBall t ∪ A) p δ ↔
      ((Fintype.card X).choose (t + 1) - (#A : ℝ)) * p ^ (t + 1) +
        #(nextCliques A (t + 1)) * p ^ (t + 2) ≤ δ := by
  rw [eventBudget_iff_small hp he hn, partial_cost ha]

/-- A designated region only pays the higher term within the
region. This is exact for the event of violating the promise. -/
theorem region_iff {p δ : ℝ} (B : Finset X) (hp : 0 ≤ p) (he : δ < 1)
    (hn : ((Fintype.card X - 1 : ℕ) : ℝ) * p ≤ 1) :
    EventBudget (fun U => U ∉ univ.supportBall t ∪ B.powersetCard (t + 1)) p δ ↔
      ((Fintype.card X).choose (t + 1) - ((#B).choose (t + 1) : ℝ)) * p ^ (t + 1) +
        (#B).choose (t + 2) * p ^ (t + 2) ≤ δ := by
  rw [partial_iff (powersetCard_mono (subset_univ B)) hp he hn,
    nextCliques_layer B (Nat.succ_pos t), card_powersetCard, card_powersetCard]

/-- Upper bound for any rate, with the actual number of complete
extensions. No independence assumptions enter this test. -/
theorem EventBudget.partial_layer {p δ : ℝ} (ha : A ⊆ (univ : Finset X).powersetCard (t + 1))
    (hu : (Fintype.card X).choose (t + 1) * p ^ (t + 1) +
      #(nextCliques A (t + 1)) * p ^ (t + 2) ≤ δ + #A * p ^ (t + 1)) :
    EventBudget (fun U => U ∉ univ.supportBall t ∪ A) p δ := by
  apply of_cover (H := seeds _) (fun _ h => exists_seed h)
  rw [partial_cost ha]
  linarith

end IsLocalStochastic
