/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BendCenters

/-!
# Two classical counts for the bend contribution

The first check matrix contributes its distinct active weight-two
row supports. The second contributes ordered two-color subsets of a
minimum word that extend to disjoint pieces with equal unit syndrome.
Both counts live on a single classical factor. Repeated witnesses in
the same matrix count only once.
-/

open Finset Matrix CSSCode

namespace HGP

variable {R I S J : Type} [Fintype I] [Fintype J] [Fintype R] [DecidableEq I] [DecidableEq S]
  {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}

/-- An active check with exactly two endpoints in the kernel support. -/
def Link (H : Matrix R I F2) (a b : I) : Prop :=
  a ≠ b ∧ a ∈ H.activeSites ∧ ∃ r, ∀ i, H r i ≠ 0 ↔ i = a ∨ i = b

open scoped Classical in
/-- Each unordered pair is counted once, even if checks repeat. -/
noncomputable def links (H : Matrix R I F2) :=
  univ.filter fun p : Sym2 I => ∃ q : I × I, s(q.1, q.2) = p ∧ Link H q.1 q.2

theorem mem_links {p : Sym2 I} :
    p ∈ links H ↔ ∃ q : I × I, s(q.1, q.2) = p ∧ Link H q.1 q.2 := by
  classical
  simp [links]

/-- Any fixed orientation suffices as both orders of the colors count. -/
noncomputable def ends {H : Matrix R I F2} (p : links H) :=
  Classical.choose (mem_links.mp p.property)

theorem ends_spec (p : links H) : s((ends p).1, (ends p).2) = p.val ∧
    Link H (ends p).1 (ends p).2 := Classical.choose_spec (mem_links.mp p.property)

open scoped Classical in
/-- Ordered pairs of nonempty sets of marked positions. The masks must
extend to disjoint legs of a word of weight `d` cut by one syndrome bit.
The feasibility test is empty outside the odd critical layer. -/
noncomputable def splitMasks (K : Matrix S J F2) (d t : ℕ) :=
  univ.filter fun C : Finset J × Finset J =>
    d + 1 = 2 * t ∧ C.1.card + C.2.card = t ∧ C.1.Nonempty ∧ C.2.Nonempty ∧
    ∃ s x y, K *ᵥ x = Pi.single s 1 ∧ K *ᵥ y = Pi.single s 1 ∧
      (∀ j, x j ≠ 0 → y j = 0) ∧ hammingNorm (x + y) = d ∧
      (∀ j ∈ C.1, x j ≠ 0) ∧ ∀ j ∈ C.2, y j ≠ 0

theorem mem_splitMasks {C : Finset J × Finset J} :
    C ∈ splitMasks K d t ↔
      d + 1 = 2 * t ∧ C.1.card + C.2.card = t ∧ C.1.Nonempty ∧ C.2.Nonempty ∧
      ∃ s x y, K *ᵥ x = Pi.single s 1 ∧ K *ᵥ y = Pi.single s 1 ∧
        (∀ j, x j ≠ 0 → y j = 0) ∧ hammingNorm (x + y) = d ∧
        (∀ j ∈ C.1, x j ≠ 0) ∧ ∀ j ∈ C.2, y j ≠ 0 := by
  classical
  simp [splitMasks]

theorem swap_mem_splitMasks {C : Finset J × Finset J} (h : C ∈ splitMasks K d t) :
    C.swap ∈ splitMasks K d t := by
  obtain ⟨hd, ht, ha, hb, s, x, y, hx, hy, hh, hw, hu, hv⟩ := mem_splitMasks.mp h
  refine mem_splitMasks.mpr ⟨hd, (add_comm _ _).trans ht, hb, ha, s, y, x, hy, hx, ?_,
    by rw [add_comm]; exact hw, hv, hu⟩
  exact fun j hj => of_not_not fun hn => hj (hh j hn)

/-- The correction from a single ordered pair of constituent checks. -/
noncomputable def bendCount (H : Matrix R I F2) (K : Matrix S J F2) (d t : ℕ) :=
  (links H).card * (splitMasks K d t).card

end HGP
