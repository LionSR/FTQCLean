/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.ArrowTheorem
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Top trading cycles and the core of a housing market

**Shapley–Scarf housing market.** Each agent `i : N` owns one indivisible house (labelled `i`)
and has a strict ranking `p i : Pref N` of all houses (`ArrowTheorem.Pref`). An *allocation* is
an injective map `a : N → N` (agent `i` receives house `a i`). A coalition `S` **blocks** `a` if
its members can reallocate their own houses among themselves (`τ : S → S` injective) so that
everybody in `S` is weakly better off and somebody strictly better off. The **strong core** is
the set of allocations no coalition blocks.

`TopTradingCycles.core_nonempty`: **the strong core is nonempty** — Gale's *top trading
cycles* algorithm produces a core allocation. Every agent points to the owner of her favourite
remaining house; the resulting functional graph has a cycle (`exists_cycle`); agents in the
cycle trade along it and leave; repeat. Agents in a cycle get their favourite remaining house,
so they cannot gain in a blocking coalition, and a blocking coalition must therefore live
entirely among the agents removed later (`exists_on`).

`TopTradingCycles.core_unique` (Roth–Postlewaite): **the strong core is a singleton**. Any
unblocked allocation must give the agents of the first top cycle their favourite houses
(otherwise that cycle blocks), hence maps the remaining agents among themselves; induct
(`unique_on`).

Consequences for any core allocation: **individual rationality** (`InCore.individuallyRational`)
and **Pareto efficiency** (`InCore.pareto`).

## References

* L. Shapley and H. Scarf, *On cores and indivisibility*, J. Math. Econ. 1 (1974).
* A. E. Roth and A. Postlewaite, *Weak versus strong domination in a market with indivisible
  goods*, J. Math. Econ. 4 (1977).
-/

open Finset ArrowTheorem

namespace TopTradingCycles

variable {N : Type*}

/-- Coalition `S` blocks the allocation `a`: some reallocation `τ` of `S`'s own houses makes
every member weakly better off and some member strictly better off. -/
def Blocks (p : N → Pref N) (a : N → N) (S : Finset N) : Prop :=
  ∃ τ : N → N, (∀ i ∈ S, τ i ∈ S) ∧ Set.InjOn τ S ∧ (∀ i ∈ S, (p i).val (a i) ≤ (p i).val (τ i)) ∧
    ∃ j ∈ S, (p j).val (a j) < (p j).val (τ j)

/-- The (strong) core: allocations that no coalition blocks. -/
def InCore (p : N → Pref N) (a : N → N) : Prop := Function.Injective a ∧ ∀ S, ¬ Blocks p a S

/-- A self-map of a nonempty finite set has a periodic point in it. -/
lemma exists_cycle [Finite N] (g : N → N) {R : Finset N} (hR : R.Nonempty)
    (hg : ∀ i ∈ R, g i ∈ R) : ∃ c ∈ R, ∃ k, 0 < k ∧ Function.IsPeriodicPt g k c := by
  have := Fintype.ofFinite N
  obtain ⟨i₀, hi₀⟩ := hR
  have hmem : ∀ n, g^[n] i₀ ∈ R := by
    intro n
    induction n with
    | zero => exact hi₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact hg _ ih
  obtain ⟨m, n, hmn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (Fintype.card N + 1) => g^[j] i₀) (by simp)
  have key : ∀ m n : ℕ, m < n → g^[m] i₀ = g^[n] i₀ →
      ∃ c ∈ R, ∃ k, 0 < k ∧ Function.IsPeriodicPt g k c := by
    intro m n hlt he
    refine ⟨g^[m] i₀, hmem m, n - m, by omega, ?_⟩
    change g^[n - m] (g^[m] i₀) = g^[m] i₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, he]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmn) with h | h
  · exact key _ _ h he
  · exact key _ _ h he.symm

variable [Finite N] (p : N → Pref N)

/-- **A top trading cycle.** If every agent points to her favourite house `g i` in the
nonempty set `R`, some nonempty `C ⊆ R` is a cycle: `g` permutes `C`. -/
lemma top_cycle (R : Finset N) (hR : R.Nonempty) : ∃ C ⊆ R, C.Nonempty ∧ ∃ g : N → N,
    (∀ i, g i ∈ R) ∧ (∀ i, ∀ x ∈ R, (p i).val x ≤ (p i).val (g i)) ∧ (∀ x ∈ C, g x ∈ C) ∧
    Set.InjOn g C := by
  classical
  choose g hgR hgtop using fun i => R.exists_max_image (fun x => (p i).val x) hR
  obtain ⟨c, hcR, k, hk, hper⟩ := exists_cycle g hR fun i _ => hgR i
  set C := (range k).image (fun j => g^[j] c) with hC
  have hcC : c ∈ C := mem_image.mpr ⟨0, by simp [hk], rfl⟩
  have hCR : C ⊆ R := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    cases j with
    | zero => exact hcR
    | succ j => rw [Function.iterate_succ_apply']; exact hgR _
  have hgC : ∀ x ∈ C, g x ∈ C := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨(j + 1) % k, mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
    rw [hper.iterate_mod_apply, Function.iterate_succ_apply']
  have hperC : ∀ x ∈ C, g^[k] x = x := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    exact hper.apply_iterate j
  refine ⟨C, hCR, ⟨c, hcC⟩, g, hgR, hgtop, hgC, ?_⟩
  intro x hx y hy hxy
  have hk' : k = (k - 1) + 1 := by omega
  rw [← hperC x hx, ← hperC y hy, hk', Function.iterate_succ_apply,
    Function.iterate_succ_apply, hxy]

/-- **Top trading cycles, inductive form.** On every set `R` of remaining agents there is an
allocation of `R`'s houses among `R` that no coalition inside `R` blocks. -/
lemma exists_on (R : Finset N) : ∃ a : N → N, (∀ i ∈ R, a i ∈ R) ∧ Set.InjOn a R ∧
    ∀ S ⊆ R, ¬ Blocks p a S := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
  rcases R.eq_empty_or_nonempty with rfl | hR
  · refine ⟨id, by simp, by simp, fun S hS ⟨_, _, _, _, j, hj, _⟩ => ?_⟩
    exact absurd (hS hj) (by simp)
  obtain ⟨C, hCR, ⟨c, hcC⟩, g, hgR, hgtop, hgC, hinjC⟩ := top_cycle p R hR
  -- recurse on the agents outside the cycle
  have hsub : R \ C ⊂ R := sdiff_ssubset hCR ⟨c, hcC⟩
  obtain ⟨a', ha'R, ha'inj, ha'core⟩ := ih (R \ C) hsub
  refine ⟨fun i => if i ∈ C then g i else a' i, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hiC : i ∈ C
    · simp only [hiC, ite_true]; exact hgR i
    · simp only [hiC, ite_false]
      exact (mem_sdiff.mp (ha'R i (mem_sdiff.mpr ⟨hi, hiC⟩))).1
  · intro x hx y hy hxy
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C <;>
      simp only [hxC, hyC, ite_true, ite_false] at hxy
    · exact hinjC hxC hyC hxy
    · exact absurd (hxy ▸ hgC x hxC)
        (mem_sdiff.mp (ha'R y (mem_sdiff.mpr ⟨hy, hyC⟩))).2
    · exact absurd (hxy ▸ hgC y hyC)
        (mem_sdiff.mp (ha'R x (mem_sdiff.mpr ⟨hx, hxC⟩))).2
    · exact ha'inj (mem_coe.mpr (mem_sdiff.mpr ⟨hx, hxC⟩))
        (mem_coe.mpr (mem_sdiff.mpr ⟨hy, hyC⟩)) hxy
  · rintro S hSR ⟨τ, hτS, hτinj, hle, j, hjS, hj⟩
    -- cycle agents already get their favourite house: `τ` agrees with `g` on them
    have hτg : ∀ i ∈ S, i ∈ C → τ i = g i := by
      intro i hi hiC
      have h1 := hle i hi
      simp only [hiC, ite_true] at h1
      exact (p i).property (le_antisymm (hgtop i _ (hSR (hτS i hi))) h1)
    have hjC : j ∉ C := by
      intro hjC
      have := hτg j hjS hjC
      simp only [hjC, ite_true] at hj
      exact absurd hj (by rw [this]; exact lt_irrefl _)
    -- so `τ` permutes the cycle agents of `S`, and maps the others among themselves
    set D := S.filter (· ∈ C)
    have hDD : ∀ x ∈ D, τ x ∈ D := by
      intro x hx
      obtain ⟨hxS, hxC⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hτS x hxS, hτg x hxS hxC ▸ hgC x hxC⟩
    have hinjD : Set.InjOn τ D := hτinj.mono (by intro x hx; exact (mem_filter.mp hx).1)
    have himD : D.image τ = D :=
      eq_of_subset_of_card_le
        (by intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hDD x hx)
        (card_image_of_injOn hinjD).ge
    have hout : ∀ i ∈ S, i ∉ C → τ i ∉ C := by
      intro i hi hiC hτi
      have : τ i ∈ D.image τ := by rw [himD]; exact mem_filter.mpr ⟨hτS i hi, hτi⟩
      obtain ⟨x, hx, hxi⟩ := mem_image.mp this
      have := hτinj (mem_coe.mpr (mem_filter.mp hx).1) (mem_coe.mpr hi) hxi
      exact hiC (this ▸ (mem_filter.mp hx).2)
    refine ha'core (S.filter (· ∉ C)) ?_ ⟨τ, ?_, ?_, ?_, j, mem_filter.mpr ⟨hjS, hjC⟩, ?_⟩
    · intro x hx
      obtain ⟨hxS, hxC⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hSR hxS, hxC⟩
    · intro x hx
      obtain ⟨hxS, hxC⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hτS x hxS, hout x hxS hxC⟩
    · exact hτinj.mono (by intro x hx; exact (mem_filter.mp hx).1)
    · intro x hx
      obtain ⟨hxS, hxC⟩ := mem_filter.mp hx
      have := hle x hxS
      simpa only [hxC, ite_false] using this
    · simpa only [hjC, ite_false] using hj

/-- **Shapley–Scarf.** The strong core of a housing market is nonempty: the top trading cycles
allocation lies in it. -/
theorem core_nonempty : ∃ a, InCore p a := by
  have := Fintype.ofFinite N
  obtain ⟨a, -, hinj, hcore⟩ := exists_on p univ
  exact ⟨a, Set.injOn_univ.mp (by simpa using hinj), fun S => hcore S (subset_univ S)⟩

omit [Finite N] in
/-- In an allocation of `R` that the top cycle `C` does not block, every agent of `C` gets
her favourite house of `R`. -/
lemma eq_top_of_unblocked {R C : Finset N} {g a : N → N} (hCR : C ⊆ R)
    (hgtop : ∀ i, ∀ x ∈ R, (p i).val x ≤ (p i).val (g i)) (hgC : ∀ x ∈ C, g x ∈ C)
    (hinjC : Set.InjOn g C) (haR : ∀ i ∈ R, a i ∈ R) (ha : ¬ Blocks p a C) :
    ∀ i ∈ C, a i = g i := by
  intro i hi
  by_contra hne
  exact ha ⟨g, hgC, hinjC, fun k hk => hgtop k _ (haR k (hCR hk)), i, hi,
    lt_of_le_of_ne (hgtop i _ (haR i (hCR hi))) (fun e => hne ((p i).property e))⟩

omit [Finite N] in
/-- An injective allocation of `R` agreeing on `C` with a permutation `g` of `C` maps the
rest of `R` to the rest of `R`. -/
lemma maps_sdiff [DecidableEq N] {R C : Finset N} {g a : N → N} (hCR : C ⊆ R)
    (hgC : ∀ x ∈ C, g x ∈ C) (hinjC : Set.InjOn g C) (haR : ∀ i ∈ R, a i ∈ R)
    (ha : Set.InjOn a R) (hag : ∀ i ∈ C, a i = g i) : ∀ i ∈ R \ C, a i ∈ R \ C := by
  intro i hi
  obtain ⟨hiR, hiC⟩ := mem_sdiff.mp hi
  refine mem_sdiff.mpr ⟨haR i hiR, fun haC => hiC ?_⟩
  have himC : C.image g = C := eq_of_subset_of_card_le
    (by intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hgC x hx)
    (card_image_of_injOn hinjC).ge
  rw [← himC] at haC
  obtain ⟨x, hx, hxi⟩ := mem_image.mp haC
  rw [← hag x hx] at hxi
  exact (ha (mem_coe.mpr (hCR hx)) (mem_coe.mpr hiR) hxi) ▸ hx

/-- **Uniqueness, inductive form.** Two allocations of `R` that no coalition inside `R`
blocks coincide on `R`. -/
lemma unique_on (R : Finset N) {a b : N → N} (haR : ∀ i ∈ R, a i ∈ R) (ha : Set.InjOn a R)
    (hac : ∀ S ⊆ R, ¬ Blocks p a S) (hbR : ∀ i ∈ R, b i ∈ R) (hb : Set.InjOn b R)
    (hbc : ∀ S ⊆ R, ¬ Blocks p b S) : ∀ i ∈ R, a i = b i := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp
  obtain ⟨C, hCR, ⟨c, hcC⟩, g, -, hgtop, hgC, hinjC⟩ := top_cycle p R hR
  have hA := eq_top_of_unblocked p hCR hgtop hgC hinjC haR (hac C hCR)
  have hB := eq_top_of_unblocked p hCR hgtop hgC hinjC hbR (hbc C hCR)
  have hsub : R \ C ⊆ R := sdiff_subset
  have key := ih (R \ C) (sdiff_ssubset hCR ⟨c, hcC⟩)
    (maps_sdiff hCR hgC hinjC haR ha hA) (ha.mono (coe_subset.mpr hsub))
    (fun S hS => hac S (hS.trans hsub))
    (maps_sdiff hCR hgC hinjC hbR hb hB) (hb.mono (coe_subset.mpr hsub))
    (fun S hS => hbc S (hS.trans hsub))
  intro i hi
  by_cases hiC : i ∈ C
  · rw [hA i hiC, hB i hiC]
  · exact key i (mem_sdiff.mpr ⟨hi, hiC⟩)

variable {p}

/-- **Roth–Postlewaite.** The strong core of a housing market has exactly one element (the top
trading cycles allocation). -/
theorem core_unique {a b : N → N} (ha : InCore p a) (hb : InCore p b) : a = b := by
  have := Fintype.ofFinite N
  funext i
  exact unique_on p univ (fun _ _ => mem_univ _) ha.1.injOn (fun S _ => ha.2 S)
    (fun _ _ => mem_univ _) hb.1.injOn (fun S _ => hb.2 S) i (mem_univ i)

/-- The strong core consists of exactly one allocation. -/
theorem existsUnique_core (p : N → Pref N) : ∃! a, InCore p a :=
  let ⟨a, ha⟩ := core_nonempty p
  ⟨a, ha, fun _ hb => core_unique hb ha⟩


omit [Finite N] in
/-- Core allocations are individually rational: nobody ends up worse than her own house. -/
theorem InCore.individuallyRational {a : N → N} (h : InCore p a) (i : N) :
    (p i).val i ≤ (p i).val (a i) := by
  by_contra hlt
  exact h.2 {i} ⟨id, by simp, by simp, by simpa using (not_le.mp hlt).le, i, by simp,
    not_le.mp hlt⟩

/-- Core allocations are Pareto efficient. -/
theorem InCore.pareto {a b : N → N} (h : InCore p a) (hb : Function.Injective b)
    (hle : ∀ i, (p i).val (a i) ≤ (p i).val (b i)) : ∀ i, (p i).val (a i) = (p i).val (b i) := by
  intro i
  by_contra hne
  have := Fintype.ofFinite N
  exact h.2 univ ⟨b, by simp, hb.injOn, fun i _ => hle i, i, mem_univ i,
    lt_of_le_of_ne (hle i) hne⟩

end TopTradingCycles
