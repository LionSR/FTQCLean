/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Designs.Combinatorial
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Boolean Steiner quadruple systems

In an elementary abelian `2`-group `V` (every `x` has `x + x = 0`), for instance `𝔽₂^m`, the
`4`-subsets with zero sum form a Steiner quadruple system `S(3, 4, |V|)`
(`SteinerQuadruple.isDesign`): three distinct points `a, b, c` lie in exactly one such block,
`{a, b, c, a + b + c}`. These are the planes of the affine geometry `AG(m, 2)`, and the
minimum-weight words of the extended Hamming code.

* The number of blocks is `C(2^m, 3) / 4` (`SteinerQuadruple.card_mul_four`).
* An `S(3, 4, v)` with `v ≥ 2` has `v ≡ 2, 4 (mod 6)` (`SteinerQuadruple.card_mod_six`).
* Deriving at a point gives a Steiner triple system `S(2, 3, 2^m - 1)` on the remaining points
  (`SteinerQuadruple.isDesign_derived`): the lines of the projective geometry `PG(m - 1, 2)`.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 2, §5.
* C. C. Lindner and C. A. Rodger, *Design Theory*, 2nd ed., CRC (2009), Ch. 5.
-/

open Finset

namespace SteinerQuadruple

variable {V : Type*} [AddCommGroup V]

/-- The `4`-subsets of `V` with zero sum. -/
def blocks (V : Type*) [AddCommGroup V] [DecidableEq V] [Fintype V] : Finset (Finset V) :=
  ((univ : Finset V).powersetCard 4).filter fun b => ∑ x ∈ b, x = 0

theorem neg_eq_self (h2 : ∀ x : V, x + x = 0) (x : V) : -x = x :=
  neg_eq_iff_add_eq_zero.2 (h2 x)

theorem eq_of_add_eq_zero (h2 : ∀ x : V, x + x = 0) {a b : V} (h : a + b = 0) : a = b := by
  rw [eq_neg_of_add_eq_zero_left h, neg_eq_self h2]

theorem fourth_ne (h2 : ∀ x : V, x + x = 0) {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : a + b + c ≠ a ∧ a + b + c ≠ b ∧ a + b + c ≠ c := by
  refine ⟨fun h => hbc (eq_of_add_eq_zero h2 ?_), fun h => hac (eq_of_add_eq_zero h2 ?_),
    fun h => hab (eq_of_add_eq_zero h2 ?_)⟩
  · have : a + (b + c) = a + 0 := by rw [add_zero, ← add_assoc, h]
    exact add_left_cancel this
  · have : b + (a + c) = b + 0 :=
      calc b + (a + c) = a + b + c := by abel
        _ = b + 0 := by rw [h, add_zero]
    exact add_left_cancel this
  · have : a + b + c = 0 + c := by rw [zero_add, h]
    exact add_right_cancel this

theorem mem_blocks_quad [DecidableEq V] [Fintype V] (h2 : ∀ x : V, x + x = 0) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c, a + b + c} : Finset V) ∈ blocks V := by
  obtain ⟨hda, hdb, hdc⟩ := fourth_ne h2 hab hac hbc
  simp only [blocks, mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · rw [card_insert_of_notMem (by simp [hab, hac, hda.symm]),
      card_insert_of_notMem (by simp [hbc, hdb.symm]), card_insert_of_notMem (by simp [hdc.symm]),
      card_singleton]
  · rw [sum_insert (by simp [hab, hac, hda.symm]), sum_insert (by simp [hbc, hdb.symm]),
      sum_insert (by simp [hdc.symm]), sum_singleton]
    have := h2 (a + b + c)
    rw [← this]
    abel

/-- **Boolean Steiner quadruple systems:** in an elementary abelian `2`-group the zero-sum
`4`-sets form an `S(3, 4, |V|)`. -/
theorem isDesign [DecidableEq V] [Fintype V] (h2 : ∀ x : V, x + x = 0) :
    Designs.IsDesign 3 4 1 (blocks V) := by
  refine ⟨fun b hb => (mem_powersetCard.1 (mem_filter.1 hb).1).2, fun T hT => ?_⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hT
  rw [card_eq_one]
  refine ⟨{a, b, c, a + b + c}, ?_⟩
  ext s
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hs, hTs⟩
    simp only [blocks, mem_filter, mem_powersetCard, subset_univ, true_and] at hs
    have hd : #(s \ {a, b, c}) = 1 := by rw [card_sdiff_of_subset hTs, hs.1, hT]
    obtain ⟨d, hd'⟩ := card_eq_one.1 hd
    have hdT : d ∉ ({a, b, c} : Finset V) := by
      have : d ∈ s \ {a, b, c} := by rw [hd']; exact mem_singleton_self d
      exact (mem_sdiff.1 this).2
    have hseq : s = insert d {a, b, c} := by
      rw [insert_eq, ← hd', sdiff_union_of_subset hTs]
    have hsum := hs.2
    rw [hseq, sum_insert hdT, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]),
      sum_singleton] at hsum
    have hdv : d = a + b + c := by
      have := eq_of_add_eq_zero h2 hsum
      rw [this]
      abel
    rw [hseq, hdv]
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  · rintro rfl
    exact ⟨mem_blocks_quad h2 hab hac hbc, by simp [insert_subset_iff]⟩

/-- **The number of blocks:** `4 b = C(v, 3)`. -/
theorem card_mul_four [DecidableEq V] [Fintype V] (h2 : ∀ x : V, x + x = 0) :
    #(blocks V) * 4 = (Fintype.card V).choose 3 := by
  have := (isDesign h2).card_mul_choose
  simpa using this

/-- **Projective Steiner triple systems:** the blocks through `0`, with `0` removed, form an
`S(2, 3, |V| - 1)` on the nonzero elements. -/
theorem isDesign_derived [DecidableEq V] [Fintype V] (h2 : ∀ x : V, x + x = 0) :
    Designs.IsDesign 2 3 1
      (((blocks V).filter ((0 : V) ∈ ·)).image fun b => b.subtype (· ≠ (0 : V))) :=
  (isDesign h2).derived 0

/-- The vectors of `𝔽₂^m` satisfy `x + x = 0`. -/
theorem add_self_eq_zero_vec (m : ℕ) (x : Fin m → ZMod 2) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

/-- **`S(3, 4, 2^m)` exists for every `m`.** -/
theorem exists_sqs (m : ℕ) :
    ∃ B : Finset (Finset (Fin m → ZMod 2)), Designs.IsDesign 3 4 1 B ∧
      #B * 4 = (2 ^ m).choose 3 := by
  refine ⟨blocks _, isDesign (add_self_eq_zero_vec m), ?_⟩
  rw [card_mul_four (add_self_eq_zero_vec m), Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Necessary condition for Steiner quadruple systems:** an `S(3, 4, v)` with `v ≥ 2` has
`v ≡ 2` or `4 (mod 6)`. The derived design at a point is an `S(2, 3, v - 1)`. -/
theorem card_mod_six {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Finset (Finset ι)}
    (hB : Designs.IsDesign 3 4 1 B) (hv : 2 ≤ Fintype.card ι) :
    Fintype.card ι % 6 = 2 ∨ Fintype.card ι % 6 = 4 := by
  obtain ⟨p⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hc : Fintype.card {x // x ≠ p} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have := Designs.steiner_triple (hB.derived p) (by rw [hc]; omega)
  rw [hc] at this
  omega

end SteinerQuadruple
