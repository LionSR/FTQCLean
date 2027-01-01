/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckBudget

/-!
# Trading single errors for pairs in a partial line spread

Suppose a collection of good sites can correct some pairs. For
each such pair, every sum of two single-error syndromes lands
among the syndromes of a set of bad sites, disjoint from the
good ones. Then the number of good pairs is at most the number
of pairs of bad sites. The counting argument is injective. Two
consecutive labels on an oriented pair identify both endpoints.
-/

open Finset Function

namespace Symp.Checks

variable {ι κ : Type*} {g : κ → Symp ι F2}

theorem column_cycle (g : κ → Symp ι F2) (i : ι) (a : Fin 3) :
    columns g (i, a) + columns g (i, a + 1) = columns g (i, a + 2) := by
  have ht : ∀ a : Fin 3, ∀ x y : F2, triple x y a + triple x y (a + 1) =
      triple x y (a + 2) := by decide +kernel
  funext j
  have he (a : Fin 3) : columns g (i, a) j =
      triple (g j (.inl i)) (g j (.inr i)) a := by fin_cases a <;> rfl
  rw [Pi.add_apply, he, he, he, ht]

theorem column_pair (g : κ → Symp ι F2) (i : ι) (a b : Fin 3) (h : a ≠ b) :
    ∃ c, columns g (i, a) + columns g (i, b) = columns g (i, c) := by
  have ht : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide +kernel
  rcases ht a b h with rfl | rfl
  · exact ⟨_, column_cycle g i a⟩
  exact ⟨_, (add_comm _ _).trans (column_cycle g i b)⟩

/-- Send the labels of an ordered pair and rotate the first
label for the second syndrome. -/
def relay (g : κ → Symp ι F2) (e : (ι × ι) × (Fin 3 × Fin 3)) :
    (κ → F2) × (κ → F2) :=
  (columns g (e.1.1, e.2.1) + columns g (e.1.2, e.2.2),
   columns g (e.1.1, e.2.1 + 1) + columns g (e.1.2, e.2.2))

theorem relay_sum (g : κ → Symp ι F2) (e : (ι × ι) × (Fin 3 × Fin 3)) :
    (relay g e).1 + (relay g e).2 = columns g (e.1.1, e.2.1 + 2) := by
  simp only [relay, add_add_add_comm, F2.vec_add_self, add_zero, column_cycle]

theorem Separate.relay_injective (h : Separate g) : Injective (relay g) := by
  rintro ⟨⟨i, j⟩, a, b⟩ ⟨⟨u, v⟩, c, d⟩ he
  have hh := congrArg (fun t => t.1 + t.2) he
  rw [relay_sum, relay_sum] at hh
  obtain ⟨hi, ha⟩ := Prod.mk.inj (h.2 hh)
  change i = u at hi
  have hac : a = c := add_right_cancel ha
  subst u c
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2 (add_left_cancel (Prod.mk.inj he).1))
  rfl

variable [DecidableEq ι]

/-- Two-element sets containing the same ordered edge agree. -/
theorem pair_of_mem {U : Finset ι} {i j : ι} (hc : U.card = 2)
    (h : (i, j) ∈ U.offDiag) : U = {i, j} := by
  obtain ⟨hi, hj, hn⟩ := mem_offDiag.mp h
  exact (eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
    (by simp [hc, show i ≠ j from hn])).symm

theorem oriented_card {G : Finset (Finset ι)} (hg : ∀ U ∈ G, U.card = 2) :
    #(G.biUnion offDiag) = G.card * 2 := by
  have hd : (G : Set (Finset ι)).PairwiseDisjoint offDiag := by
    intro U hu V hv hn
    apply disjoint_left.mpr
    rintro ⟨i, j⟩ hU hV
    exact hn ((pair_of_mem (hg _ hu) hU).trans (pair_of_mem (hg _ hv) hV).symm)
  rw [card_biUnion hd]
  exact (sum_congr rfl (fun U hU => by rw [offDiag_card, hg U hU] : ∀ U ∈ G,
    #U.offDiag = 2)).trans (by simp)

/-- **Pair trade.** An injection gives the exact factor one.
No multiplicity bound or independence of the faults is needed. -/
theorem Separate.pair_trade (hs : Separate g) {B : Finset ι} {G : Finset (Finset ι)}
    (hg : ∀ U ∈ G, U.card = 2) (hd : ∀ U ∈ G, Disjoint U B)
    (hp : ∀ i j, {i, j} ∈ G → i ≠ j → ∀ a b : Fin 3,
      ∃ u ∈ B, ∃ c, columns g (i, a) + columns g (j, b) = columns g (u, c)) :
    G.card * 2 ≤ B.card * B.card - B.card := by
  classical
  let A := G.biUnion offDiag
  let T := (univ : Finset (Fin 3 × Fin 3))
  let f (e : (ι × ι) × (Fin 3 × Fin 3)) := (columns g (e.1.1, e.2.1), columns g (e.1.2, e.2.2))
  have hu : (A ×ˢ T).image (relay g) ⊆ (B.offDiag ×ˢ T).image f := by
    intro w hw
    obtain ⟨⟨⟨i, j⟩, a, b⟩, h, rfl⟩ := mem_image.mp hw
    obtain ⟨U, ht, he⟩ := mem_biUnion.mp (mem_product.mp h).1
    obtain ⟨hi, _, hij⟩ := mem_offDiag.mp he
    have hn : i ∉ B := disjoint_left.mp (hd U ht) hi
    have hm : {i, j} ∈ G := pair_of_mem (hg U ht) he ▸ ht
    obtain ⟨u, hu, c, hc⟩ := hp i j hm hij a b
    obtain ⟨v, hv, d, hd⟩ := hp i j hm hij (a + 1) b
    have huv : u ≠ v := by
      intro eq
      subst v
      have hx : columns g (u, c) + columns g (u, d) = columns g (i, a + 2) := by
        rw [← hc, ← hd]
        exact relay_sum g ((i, j), a, b)
      have hcd : c ≠ d := by
        rintro rfl
        rw [F2.vec_add_self] at hx
        exact hs.1 _ hx.symm
      obtain ⟨l, hl⟩ := column_pair g u c d hcd
      have hui := (Prod.mk.inj (hs.2 (hl.symm.trans hx))).1
      exact hn (hui ▸ hu)
    exact mem_image.mpr ⟨((u, v), c, d), mem_product.mpr
      ⟨mem_offDiag.mpr ⟨hu, hv, huv⟩, mem_univ _⟩, Prod.ext hc.symm hd.symm⟩
  have hh := (card_le_card hu).trans card_image_le
  rw [card_image_of_injective _ hs.relay_injective, card_product, card_product, offDiag_card,
    show A.card = G.card * 2 from oriented_card hg] at hh
  exact Nat.le_of_mul_le_mul_right hh (by decide : 0 < T.card)

end Symp.Checks
