/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fin.Basic

/-!
# The Erdős–Szekeres theorem

Every sequence of more than `r s` distinct elements of a linear order has a strictly increasing
subsequence of length `r + 1` or a strictly decreasing subsequence of length `s + 1`.

*Proof* (Seidenberg). Label position `i` by the pair `(a i, d i)` of the longest increasing and
decreasing subsequences ending at `i`. For `i < j` the pair strictly grows in one coordinate,
since `xⱼ` extends an increasing subsequence ending at `i` if `xᵢ < xⱼ` and a decreasing one
otherwise. So the labels are distinct, and if they lie in `[1, r] × [1, s]` there are at most
`r s` positions.

* `ErdosSzekeres.erdos_szekeres`.

## References

* P. Erdős and G. Szekeres, *A combinatorial problem in geometry*, Compositio Math. 2 (1935).
* A. Seidenberg, *A simple proof of a theorem of Erdős and Szekeres*, J. London Math. Soc. 34
  (1959).
-/

open Finset

namespace ErdosSzekeres

variable {α : Type*} {n : ℕ} (f : Fin n → α)

open Classical in
/-- Length of the longest subsequence ending at `i` along which `R` holds between consecutive
(hence, for transitive `R`, all) earlier and later terms. -/
noncomputable def len (R : α → α → Prop) (i : Fin n) : ℕ :=
  ((univ : Finset (Finset (Fin n))).filter fun I =>
    i ∈ I ∧ (∀ j ∈ I, j ≤ i) ∧ ∀ j ∈ I, ∀ k ∈ I, j < k → R (f j) (f k)).sup card

open Classical in
theorem le_len (R : α → α → Prop) {i : Fin n} {I : Finset (Fin n)} (hi : i ∈ I)
    (hle : ∀ j ∈ I, j ≤ i) (hR : ∀ j ∈ I, ∀ k ∈ I, j < k → R (f j) (f k)) :
    I.card ≤ len f R i :=
  le_sup (f := card) (mem_filter.2 ⟨mem_univ _, hi, hle, hR⟩)

open Classical in
theorem exists_len (R : α → α → Prop) (i : Fin n) : ∃ I : Finset (Fin n), i ∈ I ∧
    (∀ j ∈ I, j ≤ i) ∧ (∀ j ∈ I, ∀ k ∈ I, j < k → R (f j) (f k)) ∧ I.card = len f R i := by
  have hne : ((univ : Finset (Finset (Fin n))).filter fun I =>
      i ∈ I ∧ (∀ j ∈ I, j ≤ i) ∧ ∀ j ∈ I, ∀ k ∈ I, j < k → R (f j) (f k)).Nonempty :=
    ⟨{i}, mem_filter.2 ⟨mem_univ _, mem_singleton_self _, fun _ hj => (mem_singleton.1 hj).le,
      fun _j hj _k hk h => absurd ((mem_singleton.1 hj).trans (mem_singleton.1 hk).symm) h.ne⟩⟩
  obtain ⟨I, hI, h⟩ := exists_mem_eq_sup _ hne card
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hI
  exact ⟨I, h1, h2, h3, h.symm⟩

theorem one_le_len (R : α → α → Prop) (i : Fin n) : 1 ≤ len f R i :=
  le_len f R (I := {i}) (mem_singleton_self _) (fun _ hj => (mem_singleton.1 hj).le)
    fun _j hj _k hk h => absurd ((mem_singleton.1 hj).trans (mem_singleton.1 hk).symm) h.ne

/-- Extending the best subsequence ending at `i` by a later `j`. -/
theorem len_lt (R : α → α → Prop) (hR : ∀ a b c, R a b → R b c → R a c) {i j : Fin n}
    (hij : i < j) (h : R (f i) (f j)) : len f R i < len f R j := by
  obtain ⟨I, hi, hle, hI, hc⟩ := exists_len f R i
  have hj : j ∉ I := fun hj => absurd (hle j hj) (not_le.2 hij)
  have := le_len f R (I := insert j I) (mem_insert_self _ _)
    (fun k hk => by
      rcases mem_insert.1 hk with rfl | hk
      · exact le_rfl
      · exact (hle k hk).trans hij.le)
    (fun k hk l hl hkl => by
      rcases mem_insert.1 hk with hk' | hk' <;> rcases mem_insert.1 hl with hl' | hl'
      · exact absurd (hk'.trans hl'.symm) hkl.ne
      · exact absurd ((hle l hl').trans_lt (hk' ▸ hij)) (not_lt.2 hkl.le)
      · rw [hl']
        rcases (hle k hk').lt_or_eq with hki | hki
        · exact hR _ _ _ (hI k hk' i hi hki) h
        · rw [hki]; exact h
      · exact hI k hk' l hl' hkl)
  rw [card_insert_of_notMem hj, hc] at this
  omega

/-- **Erdős–Szekeres.** -/
theorem erdos_szekeres [LinearOrder α] (hf : Function.Injective f) {r s : ℕ} (hn : r * s < n) :
    (∃ I : Finset (Fin n), r < I.card ∧ ∀ j ∈ I, ∀ k ∈ I, j < k → f j < f k) ∨
      ∃ I : Finset (Fin n), s < I.card ∧ ∀ j ∈ I, ∀ k ∈ I, j < k → f k < f j := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  let Ri : α → α → Prop := fun x y => x < y
  let Rd : α → α → Prop := fun x y => y < x
  have ti : ∀ x y z, Ri x y → Ri y z → Ri x z := fun _ _ _ => lt_trans
  have td : ∀ x y z, Rd x y → Rd y z → Rd x z := fun _ _ _ hxy hyz => hyz.trans hxy
  have ha : ∀ i, len f Ri i ≤ r := fun i => by
    obtain ⟨I, -, -, hI, hc⟩ := exists_len f Ri i
    by_contra h
    exact h1 ⟨I, by omega, hI⟩
  have hd : ∀ i, len f Rd i ≤ s := fun i => by
    obtain ⟨I, -, -, hI, hc⟩ := exists_len f Rd i
    by_contra h
    exact h2 ⟨I, by omega, hI⟩
  have key : ∀ i j, i < j → len f Ri i ≠ len f Ri j ∨ len f Rd i ≠ len f Rd j := by
    intro i j h
    rcases lt_or_gt_of_ne (hf.ne h.ne) with hfx | hfx
    · exact Or.inl (len_lt f Ri ti h hfx).ne
    · exact Or.inr (len_lt f Rd td h hfx).ne
  have hinj : Function.Injective fun i => (len f Ri i, len f Rd i) := by
    intro i j hij
    simp only [Prod.mk.injEq] at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · rcases key i j h with h' | h'
      · exact h' hij.1
      · exact h' hij.2
    · rcases key j i h with h' | h'
      · exact h' hij.1.symm
      · exact h' hij.2.symm
  have hsub : (univ.image fun i => (len f Ri i, len f Rd i)) ⊆ Icc 1 r ×ˢ Icc 1 s := fun p hp => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hp
    simp only [mem_product, mem_Icc]
    exact ⟨⟨one_le_len f _ i, ha i⟩, one_le_len f _ i, hd i⟩
  have := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, card_product, Nat.card_Icc,
    Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at this
  omega

end ErdosSzekeres
