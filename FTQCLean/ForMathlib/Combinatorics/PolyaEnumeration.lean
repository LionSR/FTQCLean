/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Pólya enumeration (unweighted)

Let a group `G` act on a set `X`; it acts on colorings `c : X → C` by
`(g • c)(x) = c(g⁻¹ • x)`. The *cycles* of `g` are the orbits of `⟨g⟩` on `X`.

* `fixed_iff`: `g • c = c` iff `c ∘ (g • ·) = c`;
* `apply_zpow_smul`: then `c` is constant on the cycles of `g`;
* `fixedEquiv`: colorings fixed by `g` are exactly colorings of the cycles of `g`;
* `card_fixed`: their number is `|C| ^ (#cycles of g)`;
* `polya`: **Pólya's enumeration theorem** (with Burnside's lemma):
  `#(colorings up to G) · |G| = ∑_{g ∈ G} |C| ^ (#cycles of g)`.
-/

open MulAction

namespace PolyaEnumeration

attribute [local instance] arrowAction

variable {G X C : Type*} [Group G] [MulAction G X]

/-- The cycles of `g` on `X`: the orbits of the cyclic subgroup `⟨g⟩`. -/
abbrev Cycles (g : G) (X : Type*) [MulAction G X] := orbitRel.Quotient (Subgroup.zpowers g) X

theorem smul_apply (g : G) (c : X → C) (x : X) : (g • c) x = c (g⁻¹ • x) := rfl

theorem fixed_iff (g : G) (c : X → C) : g • c = c ↔ ∀ x, c (g • x) = c x := by
  constructor
  · intro h x
    have := congrFun h (g • x)
    rw [smul_apply, inv_smul_smul] at this
    exact this.symm
  · intro h
    funext x
    rw [smul_apply, ← h (g⁻¹ • x), smul_inv_smul]

theorem apply_zpow_smul {g : G} {c : X → C} (h : ∀ x, c (g • x) = c x) (k : ℤ) :
    ∀ x, c ((g ^ k) • x) = c x := by
  induction k using Int.induction_on with
  | zero => intro x; rw [zpow_zero, one_smul]
  | succ k ih => intro x; rw [zpow_add_one, mul_smul, ih, h]
  | pred k ih =>
    intro x
    rw [zpow_sub_one, mul_smul, ih]
    have := h (g⁻¹ • x)
    rw [smul_inv_smul] at this
    exact this.symm

theorem apply_eq_of_rel {g : G} {c : X → C} (h : ∀ x, c (g • x) = c x) {a b : X}
    (hab : orbitRel (Subgroup.zpowers g) X a b) : c a = c b := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := hab
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  exact apply_zpow_smul h k b

/-- Colorings fixed by `g` are colorings of the cycles of `g`. -/
def fixedEquiv (g : G) : fixedBy (X → C) g ≃ (Cycles g X → C) where
  toFun c := Quotient.lift c.val fun _ _ hab =>
    apply_eq_of_rel ((fixed_iff g c.val).1 c.property) hab
  invFun f := ⟨fun x => f (Quotient.mk'' x), by
    change g • _ = _
    rw [fixed_iff]
    intro x
    congr 1
    exact Quotient.sound' ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩⟩
  left_inv c := rfl
  right_inv f := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl

/-- The number of colorings fixed by `g` is `|C| ^ (#cycles of g)`. -/
theorem card_fixed [Finite X] [Finite C] (g : G) :
    Nat.card (fixedBy (X → C) g) = Nat.card C ^ Nat.card (Cycles g X) := by
  rw [Nat.card_congr (fixedEquiv g), Nat.card_fun]

/-- **Pólya's enumeration theorem**: the number of colorings up to the action of `G`, times
`|G|`, is `∑_g |C| ^ (#cycles of g)`. -/
theorem polya [Fintype G] [Finite X] [Finite C] :
    Nat.card (orbitRel.Quotient G (X → C)) * Fintype.card G =
      ∑ g : G, Nat.card C ^ Nat.card (Cycles g X) := by
  classical
  have : Fintype (X → C) := Fintype.ofFinite _
  have : Fintype (orbitRel.Quotient G (X → C)) := Fintype.ofFinite _
  have := sum_card_fixedBy_eq_card_orbits_mul_card_group G (X → C)
  rw [Nat.card_eq_fintype_card, ← this]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← card_fixed g, Nat.card_eq_fintype_card]

end PolyaEnumeration
