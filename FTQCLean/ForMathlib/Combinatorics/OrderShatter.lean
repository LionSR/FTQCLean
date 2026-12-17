/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Order-shattering

`Mathlib.Combinatorics.SetFamily.Shatter` lists order-shattering as TODO. For a family `𝒜` of
subsets of `{0, …, n - 1}`, Anstee, Rónyai and Sali define when `𝒜` *order-shatters* a set `s`:
the empty set is order-shattered iff `𝒜` is nonempty, and a nonempty `s` with largest element `m`
is order-shattered iff for some trace `T` of `𝒜` above `m` the two subfamilies of sets with that
trace, split by whether they contain `m`, both order-shatter `s \ {m}`.

Peeling off the top element `n - 1` of the ground set gives the recursion used here: with
`𝒜₀ = {A ∈ 𝒜 | n - 1 ∉ A}` and `𝒜₁ = {A \ {n - 1} | n - 1 ∈ A ∈ 𝒜}`,

* a set `s` not containing `n - 1` is order-shattered by `𝒜` iff by `𝒜₀` or by `𝒜₁`;
* a set `s` containing `n - 1` is order-shattered by `𝒜` iff `s \ {n - 1}` is by both.

The theorem of Anstee–Rónyai–Sali is that the number of order-shattered sets is *exactly* `#𝒜`,
which sharpens Pajor's inequality `#𝒜 ≤ #(shattered sets)`, since order-shattered sets are
shattered.

## Main results

* `OrderShatter.osSets n 𝒜`: the family of sets order-shattered by `𝒜`, on ground set `range n`.
* `OrderShatter.card_osSets`: `#(osSets n 𝒜) = #𝒜` (Anstee–Rónyai–Sali).
* `OrderShatter.osSets_subset_shatterer`: order-shattered sets are shattered.
* `OrderShatter.osSets_succ`: the family does not depend on the chosen ground set.
* `OrderShatter.osSets_eq_self`: a down-set order-shatters exactly its own members.

## References

* R. P. Anstee, L. Rónyai, A. Sali, *Shattering news*, Graphs Combin. 18 (2002), 59–73.
-/

open Finset

namespace OrderShatter

/-- Sets of `𝒜` avoiding `n`. -/
def lo (n : ℕ) (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) := 𝒜.filter (n ∉ ·)

/-- Sets of `𝒜` containing `n`, with `n` removed. -/
def hi (n : ℕ) (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (𝒜.filter (n ∈ ·)).image (·.erase n)

/-- The sets order-shattered by `𝒜`, with the ground set `range n`. -/
def osSets : ℕ → Finset (Finset ℕ) → Finset (Finset ℕ)
  | 0, 𝒜 => if 𝒜.Nonempty then {∅} else ∅
  | n + 1, 𝒜 => osSets n (lo n 𝒜) ∪ osSets n (hi n 𝒜) ∪
      (osSets n (lo n 𝒜) ∩ osSets n (hi n 𝒜)).image (insert n)

lemma osSets_zero (𝒜 : Finset (Finset ℕ)) : osSets 0 𝒜 = if 𝒜.Nonempty then {∅} else ∅ := rfl

lemma osSets_succ' (n : ℕ) (𝒜 : Finset (Finset ℕ)) :
    osSets (n + 1) 𝒜 = osSets n (lo n 𝒜) ∪ osSets n (hi n 𝒜) ∪
      (osSets n (lo n 𝒜) ∩ osSets n (hi n 𝒜)).image (insert n) := rfl

lemma lo_subset {n : ℕ} {𝒜 : Finset (Finset ℕ)} (h : 𝒜 ⊆ (range (n + 1)).powerset) :
    lo n 𝒜 ⊆ (range n).powerset := by
  intro A hA
  obtain ⟨hA, hn⟩ := mem_filter.1 hA
  have := mem_powerset.1 (h hA)
  refine mem_powerset.2 fun x hx => ?_
  have hx' := mem_range.1 (this hx)
  have : x ≠ n := fun h => hn (h ▸ hx)
  exact mem_range.2 (by omega)

lemma hi_subset {n : ℕ} {𝒜 : Finset (Finset ℕ)} (h : 𝒜 ⊆ (range (n + 1)).powerset) :
    hi n 𝒜 ⊆ (range n).powerset := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
  have := mem_powerset.1 (h (mem_filter.1 hB).1)
  refine mem_powerset.2 fun x hx => ?_
  obtain ⟨hxn, hx⟩ := mem_erase.1 hx
  have := mem_range.1 (this hx)
  exact mem_range.2 (by omega)

lemma card_lo_add_card_hi (n : ℕ) (𝒜 : Finset (Finset ℕ)) :
    #(lo n 𝒜) + #(hi n 𝒜) = #𝒜 := by
  rw [hi, card_image_of_injOn, lo, add_comm, card_filter_add_card_filter_not]
  intro A hA B hB h
  have hA := (mem_filter.1 hA).2
  have hB := (mem_filter.1 hB).2
  simpa [insert_erase hA, insert_erase hB] using congrArg (insert n) h

/-- Order-shattered sets lie in the ground set. -/
lemma osSets_subset (n : ℕ) (𝒜 : Finset (Finset ℕ)) : osSets n 𝒜 ⊆ (range n).powerset := by
  induction n generalizing 𝒜 with
  | zero =>
    rw [osSets_zero]
    split_ifs <;> simp
  | succ n ih =>
    rw [osSets_succ']
    intro s hs
    rcases mem_union.1 hs with hs | hs
    · rcases mem_union.1 hs with hs | hs <;>
        exact powerset_mono.2 (range_subset_range.2 (Nat.le_succ n)) (ih _ hs)
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
      have := mem_powerset.1 (ih _ (mem_inter.1 ht).1)
      refine mem_powerset.2 (insert_subset (mem_range.2 (Nat.lt_succ_self n)) ?_)
      exact this.trans (range_subset_range.2 (Nat.le_succ n))

lemma notMem_of_mem_osSets {n : ℕ} {𝒜 : Finset (Finset ℕ)} {s : Finset ℕ}
    (hs : s ∈ osSets n 𝒜) : n ∉ s := fun h =>
  by simpa using mem_range.1 (mem_powerset.1 (osSets_subset n 𝒜 hs) h)

/-- **Anstee–Rónyai–Sali.** A family of subsets of `range n` order-shatters exactly as many sets
as it has members. -/
theorem card_osSets {n : ℕ} {𝒜 : Finset (Finset ℕ)} (h : 𝒜 ⊆ (range n).powerset) :
    #(osSets n 𝒜) = #𝒜 := by
  induction n generalizing 𝒜 with
  | zero =>
    rw [osSets_zero]
    rcases 𝒜.eq_empty_or_nonempty with rfl | hne
    · simp
    · have : 𝒜 = {∅} := by
        refine eq_singleton_iff_nonempty_unique_mem.2 ⟨hne, fun A hA => ?_⟩
        simpa using h hA
      simp [this]
  | succ n ih =>
    rw [osSets_succ', card_union_of_disjoint, card_image_of_injOn, card_union_add_card_inter,
      ih (lo_subset h), ih (hi_subset h), card_lo_add_card_hi]
    · intro s hs t ht hst
      have hs := notMem_of_mem_osSets (mem_inter.1 hs).1
      have ht := notMem_of_mem_osSets (mem_inter.1 ht).1
      rw [← erase_insert hs, ← erase_insert ht]
      exact congrArg (·.erase n) hst
    · refine disjoint_left.2 fun s hs hs' => ?_
      obtain ⟨t, -, rfl⟩ := mem_image.1 hs'
      rcases mem_union.1 hs with hs | hs <;> exact notMem_of_mem_osSets hs (mem_insert_self _ _)

/-- Order-shattered sets are shattered. -/
theorem osSets_subset_shatterer (n : ℕ) (𝒜 : Finset (Finset ℕ)) :
    osSets n 𝒜 ⊆ 𝒜.shatterer := by
  induction n generalizing 𝒜 with
  | zero =>
    intro s hs
    rw [osSets_zero] at hs
    split_ifs at hs with hne
    · rw [mem_singleton.1 hs, mem_shatterer, shatters_empty]
      exact hne
    · simp at hs
  | succ n ih =>
    have hlo : ∀ s, (lo n 𝒜).Shatters s → 𝒜.Shatters s := fun s hs =>
      hs.mono_left (filter_subset _ _)
    have hhi : ∀ s, n ∉ s → (hi n 𝒜).Shatters s → 𝒜.Shatters s := by
      intro s hns hs t ht
      obtain ⟨u, hu, hst⟩ := hs ht
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hu
      refine ⟨B, (mem_filter.1 hB).1, ?_⟩
      rw [← hst, inter_erase, erase_eq_of_notMem fun h => hns (mem_inter.1 h).1]
    intro s hs
    rw [osSets_succ'] at hs
    rw [mem_shatterer]
    rcases mem_union.1 hs with hs | hs
    · rcases mem_union.1 hs with hs | hs
      · exact hlo s (mem_shatterer.1 (ih _ hs))
      · exact hhi s (notMem_of_mem_osSets hs) (mem_shatterer.1 (ih _ hs))
    · obtain ⟨s, hs', rfl⟩ := mem_image.1 hs
      obtain ⟨h0, h1⟩ := mem_inter.1 hs'
      have hns := notMem_of_mem_osSets h0
      have h0 := mem_shatterer.1 (ih _ h0)
      have h1 := mem_shatterer.1 (ih _ h1)
      intro t ht
      by_cases hnt : n ∈ t
      · obtain ⟨u, hu, hsu⟩ := h1 (t := t.erase n) fun x hx => by
          obtain ⟨hxn, hx⟩ := mem_erase.1 hx
          exact (mem_insert.1 (ht hx)).resolve_left hxn
        obtain ⟨B, hB, rfl⟩ := mem_image.1 hu
        obtain ⟨hB, hnB⟩ := mem_filter.1 hB
        refine ⟨B, hB, ?_⟩
        rw [← insert_erase hnt, ← hsu, insert_inter_of_mem hnB, inter_erase,
          erase_eq_of_notMem fun h => hns (mem_inter.1 h).1]
      · obtain ⟨u, hu, hsu⟩ := h0 (t := t) fun x hx =>
          (mem_insert.1 (ht hx)).resolve_left fun h => hnt (h ▸ hx)
        obtain ⟨hu, hnu⟩ := mem_filter.1 hu
        exact ⟨u, hu, by rw [insert_inter_of_notMem hnu, hsu]⟩

/-- Pajor's inequality, recovered from Anstee–Rónyai–Sali. -/
theorem card_le_card_shatterer {n : ℕ} {𝒜 : Finset (Finset ℕ)} (h : 𝒜 ⊆ (range n).powerset) :
    #𝒜 ≤ #𝒜.shatterer :=
  card_osSets h ▸ card_le_card (osSets_subset_shatterer n 𝒜)

@[simp] lemma osSets_empty (n : ℕ) : osSets n ∅ = ∅ := by
  induction n with
  | zero => simp [osSets_zero]
  | succ n ih => simp [osSets_succ', lo, hi, ih]

/-- Enlarging the ground set does not change the order-shattered sets. -/
theorem osSets_succ {n : ℕ} {𝒜 : Finset (Finset ℕ)} (h : 𝒜 ⊆ (range n).powerset) :
    osSets (n + 1) 𝒜 = osSets n 𝒜 := by
  have hlo : lo n 𝒜 = 𝒜 := filter_true_of_mem fun A hA hn => by
    simpa using mem_range.1 (mem_powerset.1 (h hA) hn)
  have hhi : hi n 𝒜 = ∅ := by
    rw [hi, image_eq_empty, filter_eq_empty_iff]
    intro A hA hn
    simpa using mem_range.1 (mem_powerset.1 (h hA) hn)
  simp [osSets_succ', hlo, hhi]

/-- A down-set order-shatters exactly its own members. -/
theorem osSets_eq_self {n : ℕ} {𝒜 : Finset (Finset ℕ)} (h : 𝒜 ⊆ (range n).powerset)
    (h𝒜 : IsLowerSet (𝒜 : Set (Finset ℕ))) : osSets n 𝒜 = 𝒜 := by
  have := osSets_subset_shatterer n 𝒜
  rw [shatterer_eq.2 h𝒜] at this
  exact eq_of_subset_of_card_le this (card_osSets h).ge

end OrderShatter
