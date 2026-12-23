/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.TournamentKings
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.EquivFin

/-!
# Tournament solutions: the Smith set, the uncovered set and Copeland winners

Let `beats` be a tournament (for instance the majority relation of an election with an odd
number of voters).

* A set `D` is *dominant* if each member beats each non-member. Dominant sets form a chain
  (`SmithSet.dominant_total`).
* The **Smith set** (top cycle) is the set of players from which every player is reachable.
  It is dominant (`SmithSet.smith_dominant`), contained in every nonempty dominant set
  (`SmithSet.smith_subset`), and nonempty (`SmithSet.smith_nonempty`): it is the unique minimal
  nonempty dominant set.
* `x` *covers* `y` if `x` beats `y` and everyone `y` beats. A player is uncovered iff it is a
  king (`SmithSet.uncovered_iff_isKing`); kings lie in the Smith set (`SmithSet.king_mem_smith`).
* A **Copeland winner** (a player of maximal score) is uncovered
  (`SmithSet.copeland_uncovered`).
* A Condorcet winner is the whole Smith set (`SmithSet.smith_eq_singleton`).

## References

* J. H. Smith, *Aggregation of preferences with variable electorate*, Econometrica 41 (1973).
* N. R. Miller, *A new solution set for tournaments and majority voting*, Amer. J. Polit. Sci.
  24 (1980).
-/

namespace SmithSet

open Finset Relation TournamentKings

variable {V : Type*} {beats : V → V → Prop}

/-- Every member of `D` beats every non-member. -/
def Dominant (beats : V → V → Prop) (D : Set V) : Prop := ∀ x ∈ D, ∀ y ∉ D, beats x y

/-- The Smith set: players reaching everybody. -/
def smith (beats : V → V → Prop) : Set V := {x | ∀ y, ReflTransGen beats x y}

/-- **Dominant sets are nested.** -/
theorem dominant_total (hT : IsTournament beats) {D E : Set V}
    (hD : Dominant beats D) (hE : Dominant beats E) : D ⊆ E ∨ E ⊆ D := by
  by_contra h
  simp only [not_or, Set.not_subset] at h
  obtain ⟨⟨x, hxD, hxE⟩, ⟨y, hyE, hyD⟩⟩ := h
  exact hT.asymm _ _ (hD x hxD y hyD) (hE y hyE x hxE)

/-- Paths starting outside a dominant set stay outside. -/
theorem not_mem_of_reach (hT : IsTournament beats) {D : Set V}
    (hD : Dominant beats D) {x y : V} (h : ReflTransGen beats x y) (hx : x ∉ D) : y ∉ D := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih => exact fun hc => hT.asymm _ _ hbc (hD _ hc _ ih)

/-- **The Smith set is dominant.** -/
theorem smith_dominant (hT : IsTournament beats) :
    Dominant beats (smith beats) := by
  intro x hx y hy
  by_contra hxy
  have hne : x ≠ y := by rintro rfl; exact hy hx
  have hyx := (hT.total x y hne).resolve_left hxy
  exact hy fun z => ReflTransGen.head hyx (hx z)

/-- **The Smith set lies in every nonempty dominant set.** -/
theorem smith_subset (hT : IsTournament beats) {D : Set V}
    (hD : Dominant beats D) (hne : D.Nonempty) : smith beats ⊆ D := by
  intro x hx
  by_contra hxD
  obtain ⟨d, hd⟩ := hne
  exact not_mem_of_reach hT hD (hx d) hxD hd

/-- **Kings are in the Smith set.** -/
theorem king_mem_smith [Fintype V] {v : V} (hv : IsKing beats v) : v ∈ smith beats := by
  intro u
  by_cases huv : u = v
  · rw [huv]
  · rcases hv.2 u (mem_univ u) huv with h | ⟨w, -, hvw, hwu⟩
    · exact ReflTransGen.single h
    · exact ReflTransGen.head hvw (ReflTransGen.single hwu)

/-- **The Smith set is nonempty.** -/
theorem smith_nonempty [Finite V] [Nonempty V] (hT : IsTournament beats) :
    (smith beats).Nonempty := by
  have := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := exists_king hT univ univ_nonempty
  exact ⟨v, king_mem_smith hv⟩

/-- **The Smith set is the unique minimal nonempty dominant set.** -/
theorem smith_unique [Finite V] [Nonempty V] (hT : IsTournament beats) {D : Set V}
    (hD : Dominant beats D) (hne : D.Nonempty)
    (hmin : ∀ E, Dominant beats E → E.Nonempty → E ⊆ D → E = D) : D = smith beats :=
  (hmin _ (smith_dominant hT) (smith_nonempty hT) (smith_subset hT hD hne)).symm

/-- `x` covers `y`: it beats `y` and everyone `y` beats. -/
def Covers (beats : V → V → Prop) (x y : V) : Prop := beats x y ∧ ∀ z, beats y z → beats x z

/-- **Uncovered players are exactly the kings.** -/
theorem uncovered_iff_isKing [Fintype V] (hT : IsTournament beats) {y : V} :
    (∀ x, ¬ Covers beats x y) ↔ IsKing beats y := by
  constructor
  · intro h
    refine ⟨mem_univ _, fun x _ hxy => ?_⟩
    by_contra hk
    simp only [not_or, not_exists, not_and, mem_univ, true_and] at hk
    obtain ⟨hyx, hno⟩ := hk
    have hxy' := (hT.total y x hxy.symm).resolve_left hyx
    refine h x ⟨hxy', fun z hyz => ?_⟩
    have hzx : z ≠ x := by rintro rfl; exact hT.asymm _ _ hxy' hyz
    exact (hT.total x z hzx.symm).resolve_right (hno z hyz)
  · rintro hk x ⟨hxy, hcov⟩
    have hxy' : x ≠ y := by rintro rfl; exact hT.asymm _ _ hxy hxy
    rcases hk.2 x (mem_univ x) hxy' with h | ⟨w, -, hyw, hwx⟩
    · exact hT.asymm _ _ hxy h
    · exact hT.asymm _ _ (hcov w hyw) hwx

/-- The Copeland score: the number of players beaten. -/
noncomputable def score [Fintype V] (beats : V → V → Prop) (x : V) : ℕ :=
  by classical exact (univ.filter (beats x)).card

/-- A covering player has a strictly larger score. -/
theorem score_lt_of_covers [Fintype V] (hT : IsTournament beats) {x y : V}
    (h : Covers beats x y) : score beats y < score beats x := by
  classical
  unfold score
  refine card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
  · rw [mem_filter] at hz ⊢
    exact ⟨mem_univ _, h.2 z hz.2⟩
  · have := hsub (mem_filter.2 ⟨mem_univ y, h.1⟩)
    exact hT.asymm _ _ (mem_filter.1 this).2 (mem_filter.1 this).2

/-- **Copeland winners are uncovered**, hence kings and members of the Smith set. -/
theorem copeland_uncovered [Fintype V] (hT : IsTournament beats) {y : V}
    (hy : ∀ x, score beats x ≤ score beats y) : ∀ x, ¬ Covers beats x y := fun x h =>
  absurd (hy x) (not_le.2 (score_lt_of_covers hT h))

/-- **A Condorcet winner is the whole Smith set.** -/
theorem smith_eq_singleton (hT : IsTournament beats) {a : V}
    (ha : ∀ x, x ≠ a → beats a x) : smith beats = {a} := by
  have hdom : Dominant beats {a} := fun x hx y hy => by
    rw [Set.mem_singleton_iff] at hx hy
    rw [hx]; exact ha y hy
  have hsub := smith_subset hT hdom (Set.singleton_nonempty a)
  have hmem : a ∈ smith beats := fun y => by
    by_cases hy : y = a
    · rw [hy]
    · exact ReflTransGen.single (ha y hy)
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 hmem)

end SmithSet
