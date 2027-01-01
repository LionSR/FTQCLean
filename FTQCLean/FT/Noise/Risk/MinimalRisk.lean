/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.AntichainRisk

/-!
# Exact risk from minimal fault sets

For an arbitrary event, possibly nonmonotone, sum the costs of
its inclusion-minimal witnesses. If the witnesses satisfy the
prefix-cover test, this union bound clipped at one is the exact
maximum over local-stochastic laws. A worst-case law exists and
can be supported on these witnesses and the empty fault set.
-/

open Finset

noncomputable section

namespace IsLocalStochastic

variable {X : Type*} [Fintype X] [DecidableEq X] {P : Finset X → Prop}
  {H : Finset (Finset X)} {p ε : ℝ}

open Classical in
/-- Inclusion-minimal occurrences. The event need not be monotone. -/
def seeds (P : Finset X → Prop) : Finset (Finset X) :=
  univ.filter fun U => P U ∧ ∀ V, V ⊂ U → ¬P V

theorem mem_seeds {U : Finset X} :
    U ∈ seeds P ↔ P U ∧ ∀ V, V ⊂ U → ¬P V := by
  classical
  simp only [seeds, mem_filter, mem_univ, true_and]

theorem seeds_antichain (P : Finset X → Prop) :
    IsAntichain (· ⊆ ·) (seeds P : Set (Finset X)) := by
  intro R hr U hu hne hs
  exact (mem_seeds.mp hu).2 R ⟨hs, fun h => hne (Subset.antisymm hs h)⟩ (mem_seeds.mp hr).1

theorem exists_seed {S : Finset X} (h : P S) : ∃ U ∈ seeds P, U ⊆ S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hh : ∀ U, U ⊂ S → ¬P U
    · exact ⟨S, mem_seeds.mpr ⟨h, hh⟩, Subset.rfl⟩
    push Not at hh
    obtain ⟨U, hu, hv⟩ := hh
    obtain ⟨V, ht, hs⟩ := ih U hu hv
    exact ⟨V, ht, hs.trans hu.1⟩

/-- The union-bound polynomial for a family of witnesses. -/
def cost (H : Finset (Finset X)) (p : ℝ) := ∑ U ∈ H, p ^ U.card

omit [Fintype X] [DecidableEq X] in
theorem cost_nonneg (H : Finset (Finset X)) (hp : 0 ≤ p) : 0 ≤ cost H p :=
  sum_nonneg fun _ _ => by positivity

theorem EventBudget.of_cover (h : ∀ S, P S → ∃ U ∈ H, U ⊆ S) (hc : cost H p ≤ ε) :
    EventBudget P p ε := by
  classical
  intro w hw
  refine (hw.sum_le_sum_of_exists_subset P H h).trans ?_
  simpa only [prod_const, cost] using hc

theorem EventBudget.one (P : Finset X → Prop) (p : ℝ) : EventBudget P p 1 := by
  intro w hw
  exact (sum_le_univ_sum_of_nonneg (fun U => hw.nonneg U)).trans_eq hw.sum_eq_one

theorem EventBudget.clipped (P : Finset X → Prop) (p : ℝ) :
    EventBudget P p (min 1 (cost (seeds P) p)) := by
  intro w hw
  exact le_min (one P p w hw) (of_cover (H := seeds P) (fun _ h => exists_seed h) le_rfl w hw)

/-- Place each witness at its full weight, scaling uniformly
only if the total exceeds one. -/
def seedLaw (H : Finset (Finset X)) (p : ℝ) (U : Finset X) :=
  (if U ∈ H then p ^ U.card / max 1 (cost H p) else 0) +
    if U = ∅ then 1 - cost H p / max 1 (cost H p) else 0

theorem seedLaw_local (hp : 0 ≤ p)
    (h : ∀ R : Finset X, R.Nonempty → ∑ U ∈ H with R ⊆ U, p ^ U.card ≤ p ^ R.card) :
    IsLocalStochastic (seedLaw H p) (fun _ => p) := by
  have hd : (1 : ℝ) ≤ max 1 (cost H p) := le_max_left _ _
  have hd' := zero_lt_one.trans_le hd
  have hn : 0 ≤ 1 - cost H p / max 1 (cost H p) :=
    sub_nonneg.mpr ((div_le_one hd').mpr (le_max_right _ _))
  have ht : ∑ U, seedLaw H p U = 1 := by
    simp only [seedLaw, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
      ← sum_filter, filter_mem_eq_inter, univ_inter, div_eq_mul_inv, ← sum_mul]
    unfold cost
    ring
  refine ⟨fun U => add_nonneg (by split <;> positivity) (by split <;> linarith), ht, ?_⟩
  intro R
  rcases R.eq_empty_or_nonempty with rfl | hr
  · simpa using ht.le
  have he : ∀ U ∈ univ.filter (R ⊆ ·), seedLaw H p U =
      if U ∈ H then p ^ U.card / max 1 (cost H p) else 0 := by
    intro U hu
    simp [seedLaw, (hr.mono (mem_filter.mp hu).2).ne_empty]
  rw [sum_congr rfl he, ← sum_filter, filter_filter, prod_const]
  rw [show univ.filter (fun U => R ⊆ U ∧ U ∈ H) = H.filter (R ⊆ ·) by ext; simp [and_comm]]
  exact (sum_le_sum (fun U _ => div_le_self (by positivity : 0 ≤ p ^ U.card) hd)).trans (h R hr)

open Classical in
/-- The clipped union bound is attained, including when the
event is certain or impossible. -/
theorem seedLaw_attains
    (hw : IsLocalStochastic (seedLaw (seeds P) p) (fun _ => p)) :
    ∑ U with P U, seedLaw (seeds P) p U = min 1 (cost (seeds P) p) := by
  let a := cost (seeds P) p
  have hd : 0 < max 1 a := zero_lt_one.trans_le (le_max_left _ _)
  have h : min 1 a = a / max 1 a := by
    rcases le_total a 1 with hh | hh
    · rw [min_eq_right hh, max_eq_left hh, div_one]
    rw [min_eq_left hh, max_eq_right hh, div_self (zero_lt_one.trans_le hh).ne']
  have hn : 0 ≤ 1 - a / max 1 a :=
    sub_nonneg.mpr ((div_le_one hd).mpr (le_max_right _ _))
  apply le_antisymm
  · exact EventBudget.clipped P p _ hw
  rw [h, show a / max 1 a = ∑ U ∈ seeds P, p ^ U.card / max 1 a by
    simp only [a, cost, div_eq_mul_inv, ← sum_mul]]
  refine le_trans (b := ∑ U ∈ seeds P, seedLaw (seeds P) p U) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg (fun U hu =>
      mem_filter.mpr ⟨mem_univ _, (mem_seeds.mp hu).1⟩) (fun U _ _ => hw.nonneg U))
  intro U hu
  rw [seedLaw, ite_eq_left hu]
  exact le_add_of_nonneg_right (by split <;> [exact hn; exact le_rfl])

/-- Exact risk without any quantifier over noise laws. -/
theorem eventBudget_iff_clipped (hp : 0 ≤ p) (hc : PrefixCovers (seeds P) p) :
    EventBudget P p ε ↔ min 1 (cost (seeds P) p) ≤ ε := by
  classical
  have hw := seedLaw_local hp (hc.mass hp (seeds_antichain P))
  exact ⟨fun h => (seedLaw_attains hw).symm.le.trans (h _ hw),
    fun h w hw => (EventBudget.clipped P p w hw).trans h⟩

theorem eventBudget_iff_cost (hp : 0 ≤ p) (he : ε < 1) (hc : PrefixCovers (seeds P) p) :
    EventBudget P p ε ↔ cost (seeds P) p ≤ ε := by
  rw [eventBudget_iff_clipped hp hc, min_le_iff, or_iff_right he.not_ge]

/-- For every event on `n` sites, the union bound over its
minimal occurrences is exact at budgets below one if `(n-1)p ≤ 1`. -/
theorem eventBudget_iff_small (hp : 0 ≤ p) (he : ε < 1)
    (h : ((Fintype.card X - 1 : ℕ) : ℝ) * p ≤ 1) :
    EventBudget P p ε ↔ cost (seeds P) p ≤ ε :=
  eventBudget_iff_cost hp he (.of_small hp h)

/-- Higher failure order expands the exact range. -/
theorem eventBudget_iff_order {t : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1)
    (ht : ∀ U, P U → t ≤ U.card)
    (h : ((Fintype.card X - (t - 1) : ℕ) : ℝ) * p ≤ 1) :
    EventBudget P p ε ↔ cost (seeds P) p ≤ ε :=
  eventBudget_iff_cost hp he (.of_size hp hp' (fun U hu => ht U (mem_seeds.mp hu).1) h)

end IsLocalStochastic
