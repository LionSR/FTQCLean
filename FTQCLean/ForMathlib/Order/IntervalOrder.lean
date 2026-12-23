/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Fishburn's theorem on interval orders

A partial order is an *interval order* if its elements can be represented by closed intervals
`[l x, r x]` such that `x < y` iff the interval of `x` lies entirely to the left of that of `y`:
`r x < l y`. It is *`(2+2)`-free* if there are no `a < b`, `c < d` with `a ≮ d` and `c ≮ b`.

**Theorem** (`IntervalOrder.isIntervalOrder_iff`, Fishburn 1970). A finite partial order is an
interval order if and only if it is `(2+2)`-free.

**Proof.** An interval representation of a `2+2` would give `r a < l b ≤ r c < l d ≤ r a`.
Conversely, in a `(2+2)`-free order the strict down-sets `D x = {w | w < x}` form a chain under
inclusion (`IntervalOrder.chain_D`). Put `l x = |D x|` and `r x = |I x| - 1`, where
`I x = {w | ∀ z > x, w < z}` is the intersection of the down-sets above `x`; since the down-sets
form a chain, `I x` is the smallest of them (or everything, if `x` is maximal).

## References

* P. C. Fishburn, *Intransitive indifference with unequal indifference intervals*, J. Math.
  Psych. 7 (1970), 144–149.
-/

open Finset

namespace IntervalOrder

variable (α : Type*) [PartialOrder α]

/-- An interval representation with natural-number endpoints. -/
def IsIntervalOrder : Prop :=
  ∃ l r : α → ℕ, (∀ x, l x ≤ r x) ∧ ∀ x y, x < y ↔ r x < l y

/-- No induced `2 + 2`. -/
def TwoPlusTwoFree : Prop :=
  ∀ a b c d : α, a < b → c < d → a < d ∨ c < b

variable {α}

/-- **Interval orders are `(2+2)`-free.** -/
theorem twoPlusTwoFree_of_isIntervalOrder (h : IsIntervalOrder α) : TwoPlusTwoFree α := by
  obtain ⟨l, r, hlr, hlt⟩ := h
  intro a b c d hab hcd
  by_contra hcon
  push Not at hcon
  have h1 := (hlt a b).1 hab
  have h2 := (hlt c d).1 hcd
  have h3 := (not_congr (hlt a d)).1 hcon.1
  have h4 := (not_congr (hlt c b)).1 hcon.2
  have := hlr b
  have := hlr d
  omega

variable [Fintype α] [DecidableRel ((· < ·) : α → α → Prop)]

/-- The strict down-set of `x`. -/
def D (x : α) : Finset α := univ.filter (· < x)

/-- The common strict lower bounds of the elements above `x`. -/
def I (x : α) : Finset α := univ.filter fun w => ∀ z, x < z → w < z

lemma mem_D {x w : α} : w ∈ D x ↔ w < x := by simp [D]

lemma mem_I {x w : α} : w ∈ I x ↔ ∀ z, x < z → w < z := by simp [I]

/-- In a `(2+2)`-free order the strict down-sets form a chain. -/
theorem chain_D (h : TwoPlusTwoFree α) (y z : α) : D y ⊆ D z ∨ D z ⊆ D y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, ha, haz⟩, ⟨c, hc, hcy⟩⟩ := And.intro (not_subset.1 hcon.1) (not_subset.1 hcon.2)
  rw [mem_D] at ha haz hc hcy
  rcases h a y c z ha hc with h' | h'
  · exact haz h'
  · exact hcy h'

omit [PartialOrder α] [Fintype α] [DecidableRel ((· < ·) : α → α → Prop)] in
lemma subset_of_card_le {A B : Finset α} (hAB : A ⊆ B ∨ B ⊆ A) (h : #A ≤ #B) : A ⊆ B := by
  rcases hAB with hAB | hBA
  · exact hAB
  · exact (eq_of_subset_of_card_le hBA h).ge

lemma self_mem_I (x : α) : x ∈ I x := mem_I.2 fun _ hz => hz

lemma D_ssubset_I (x : α) : D x ⊂ I x := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun w hw => mem_I.2 fun z hz => (mem_D.1 hw).trans hz,
    fun h => ?_⟩
  have := self_mem_I x
  rw [← h, mem_D] at this
  exact lt_irrefl x this

/-- `I x` is the down-set of some element above `x`, or everything if `x` is maximal. -/
theorem I_eq (h : TwoPlusTwoFree α) (x : α) :
    (∃ z, x < z ∧ I x = D z) ∨ I x = univ := by
  by_cases hx : (univ.filter (x < ·)).Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := Finset.exists_min_image _ (fun z => #(D z)) hx
    have hz₀' := (mem_filter.1 hz₀).2
    refine Or.inl ⟨z₀, hz₀', Subset.antisymm (fun w hw => mem_D.2 (mem_I.1 hw z₀ hz₀')) ?_⟩
    intro w hw
    refine mem_I.2 fun z hz => ?_
    have hsub := subset_of_card_le (chain_D h z₀ z) (hmin z (mem_filter.2 ⟨mem_univ _, hz⟩))
    exact mem_D.1 (hsub hw)
  · refine Or.inr (eq_univ_of_forall fun w => mem_I.2 fun z hz => ?_)
    exact absurd ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩ hx

/-- **Fishburn.** A `(2+2)`-free finite order is an interval order, with `l x = |D x|` and
`r x = |I x| - 1`. -/
theorem intervals_of_twoPlusTwoFree (h : TwoPlusTwoFree α) :
    (∀ x : α, #(D x) ≤ #(I x) - 1) ∧ ∀ x y : α, x < y ↔ #(I x) - 1 < #(D y) := by
  refine ⟨fun x => ?_, fun x y => ⟨fun hxy => ?_, ?_⟩⟩
  · have := card_lt_card (D_ssubset_I x)
    omega
  · have hsub : I x ⊆ D y := fun w hw => mem_D.2 (mem_I.1 hw y hxy)
    have := card_le_card hsub
    have := card_pos.2 ⟨x, self_mem_I x⟩
    omega
  · intro hlt
    have hpos := card_pos.2 ⟨x, self_mem_I x⟩
    have hle : #(I x) ≤ #(D y) := by omega
    rcases I_eq h x with ⟨z, hxz, hz⟩ | hu
    · rw [hz] at hle
      exact mem_D.1 (subset_of_card_le (chain_D h z y) hle (hz ▸ self_mem_I x))
    · rw [hu, card_univ] at hle
      have : #(D y) < Fintype.card α := by
        rw [← card_univ]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _, fun h' => by
          have := mem_univ y
          rw [← h', mem_D] at this
          exact lt_irrefl y this⟩)
      omega

omit [Fintype α] [DecidableRel ((· < ·) : α → α → Prop)] in
/-- **Fishburn's theorem.** A finite order is an interval order iff it is `(2+2)`-free. -/
theorem isIntervalOrder_iff [Finite α] : IsIntervalOrder α ↔ TwoPlusTwoFree α := by
  classical
  have := Fintype.ofFinite α
  refine ⟨twoPlusTwoFree_of_isIntervalOrder, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := intervals_of_twoPlusTwoFree h
  exact ⟨fun x => #(D x), fun x => #(I x) - 1, h1, h2⟩

end IntervalOrder
