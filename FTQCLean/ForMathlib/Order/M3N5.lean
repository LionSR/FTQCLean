/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Order.ModularLattice
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# The `M₃`–`N₅` theorem and Daykin's characterization of distributive lattices

* **Dedekind.** A lattice is modular iff it contains no pentagon `N₅`. Here a pentagon is a triple
  `a < c` and `b` with `a ⊔ b = c ⊔ b` and `a ⊓ b = c ⊓ b`.
* **Birkhoff.** A lattice is distributive iff it contains neither `N₅` nor the diamond `M₃`. Here
  a diamond is three distinct elements with a common pairwise meet and a common pairwise join.
* **Daykin** (1977). A lattice is distributive iff `|s| |t| ≤ |s ⊼ t| |s ⊻ t|` for all finite
  `s, t`. This is the converse of `Finset.le_card_infs_mul_card_sups` and a TODO of
  `Mathlib.Combinatorics.SetFamily.FourFunctions`.

The diamond comes from the classical construction. In a modular lattice, set
`d = (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)`, `e = (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)` and
`x' = (x ⊔ (y ⊓ z)) ⊓ (y ⊔ z)`, and define `y'`, `z'` cyclically. Then any two of `x', y', z'`
meet in `d` and join in `e`, and `d ≠ e` when the distributive law fails at `x, y, z`.

## References

* G. Birkhoff, *Lattice theory*, AMS Colloquium Publications 25.
* D. E. Daykin, *A lattice is distributive iff |A| |B| ≤ |A ∨ B| |A ∧ B|*, Nanta Math. 10 (1977).
-/

namespace M3N5

variable {α : Type*} [Lattice α]

/-- A pentagon `N₅`: `a < c` with the same join and meet with `b`. -/
def IsN5 (a b c : α) : Prop := a < c ∧ a ⊔ b = c ⊔ b ∧ a ⊓ b = c ⊓ b

/-- A diamond `M₃`: three distinct elements with common pairwise meets and joins. -/
def IsM3 (a b c : α) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a ⊓ b = b ⊓ c ∧ b ⊓ c = c ⊓ a ∧ a ⊔ b = b ⊔ c ∧ b ⊔ c = c ⊔ a

variable (α) in
/-- The distributive law, as a proposition. -/
def Distrib : Prop := ∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z

/-! ### Dedekind's theorem -/

theorem not_isN5 [IsModularLattice α] (a b c : α) : ¬ IsN5 a b c := by
  rintro ⟨hac, hsup, hinf⟩
  have : c = a := by
    calc c = (c ⊔ b) ⊓ c := by rw [inf_comm, inf_sup_self]
      _ = (a ⊔ b) ⊓ c := by rw [hsup]
      _ = a ⊔ b ⊓ c := sup_inf_assoc_of_le b hac.le
      _ = a ⊔ a ⊓ b := by rw [inf_comm b c, ← hinf]
      _ = a := sup_inf_self
  exact hac.ne this.symm

theorem isModularLattice_of_forall_not_isN5 (h : ∀ a b c : α, ¬ IsN5 a b c) :
    IsModularLattice α := by
  refine ⟨fun {x} y {z} hxz => ?_⟩
  by_contra hlt
  set a := x ⊔ y ⊓ z
  set c := (x ⊔ y) ⊓ z
  have hac : a ≤ c :=
    le_inf (sup_le le_sup_left (inf_le_left.trans le_sup_right)) (sup_le hxz inf_le_right)
  have hxc : x ≤ c := le_inf le_sup_left hxz
  apply h a y c
  refine ⟨lt_of_le_of_ne hac fun e => hlt (e ▸ le_rfl), ?_, ?_⟩
  · apply le_antisymm
    · exact sup_le (hac.trans le_sup_left) le_sup_right
    · refine sup_le ?_ le_sup_right
      calc c ≤ x ⊔ y := inf_le_left
        _ ≤ a ⊔ y := sup_le_sup_right le_sup_left y
  · apply le_antisymm
    · exact inf_le_inf_right y hac
    · refine le_inf ?_ inf_le_right
      calc c ⊓ y ≤ y ⊓ z := le_inf inf_le_right (inf_le_left.trans inf_le_right)
        _ ≤ a := le_sup_right

/-- **Dedekind's theorem**: a lattice is modular iff it contains no pentagon. -/
theorem isModularLattice_iff : IsModularLattice α ↔ ∀ a b c : α, ¬ IsN5 a b c :=
  ⟨fun _ => not_isN5, isModularLattice_of_forall_not_isN5⟩

/-! ### Birkhoff's theorem -/

theorem Distrib.isModularLattice (h : Distrib α) : IsModularLattice α := by
  refine ⟨fun {x} y {z} hxz => le_of_eq ?_⟩
  rw [inf_comm, h, inf_eq_right.2 hxz, inf_comm]

theorem Distrib.not_isM3 (h : Distrib α) (a b c : α) : ¬ IsM3 a b c := by
  rintro ⟨hab, -, -, h1, h2, h3, h4⟩
  have ha : a = a ⊓ b := by
    calc a = a ⊓ (b ⊔ c) := by rw [h4]; exact (inf_eq_left.2 le_sup_right).symm
      _ = a ⊓ b ⊔ a ⊓ c := h a b c
      _ = a ⊓ b := by rw [inf_comm a c, ← h2, ← h1, sup_idem]
  have hb : b = a ⊓ b := by
    calc b = b ⊓ (c ⊔ a) := by rw [← h4]; exact (inf_eq_left.2 le_sup_left).symm
      _ = b ⊓ c ⊔ b ⊓ a := h b c a
      _ = a ⊓ b := by rw [← h1, inf_comm b a, sup_idem]
  exact hab (ha.trans hb.symm)

section Modular

variable [IsModularLattice α]

/-- The cyclic construction `x' = (x ⊔ (y ⊓ z)) ⊓ (y ⊔ z)`. -/
def p (x y z : α) : α := (x ⊔ y ⊓ z) ⊓ (y ⊔ z)

omit [IsModularLattice α] in
/-- The common meet `(x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)`. -/
def dd (x y z : α) : α := x ⊓ y ⊔ y ⊓ z ⊔ z ⊓ x

omit [IsModularLattice α] in
/-- The common join `(x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)`. -/
def ee (x y z : α) : α := (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)

/-- The other form of `x'`: `(x ⊓ (y ⊔ z)) ⊔ (y ⊓ z)`. -/
theorem p_eq (x y z : α) : p x y z = x ⊓ (y ⊔ z) ⊔ y ⊓ z := by
  rw [p, sup_comm x, sup_inf_assoc_of_le x (inf_le_sup : y ⊓ z ≤ y ⊔ z), sup_comm]

theorem p_inf_p (x y z : α) : p x y z ⊓ p y z x = dd x y z := by
  have h1 : p x y z ⊓ p y z x = (x ⊔ y ⊓ z) ⊓ (y ⊔ z ⊓ x) := by
    apply le_antisymm
    · exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
    · refine le_inf (le_inf inf_le_left ?_) (le_inf inf_le_right ?_)
      · exact inf_le_right.trans (sup_le le_sup_left (inf_le_left.trans le_sup_right))
      · exact inf_le_left.trans (sup_le le_sup_right (inf_le_right.trans le_sup_left))
  have h2 : (x ⊔ y ⊓ z) ⊓ (y ⊔ z ⊓ x) = y ⊓ z ⊔ x ⊓ (y ⊔ z ⊓ x) := by
    rw [sup_comm x, sup_inf_assoc_of_le x (inf_le_left.trans le_sup_left : y ⊓ z ≤ y ⊔ z ⊓ x)]
  have h3 : x ⊓ (y ⊔ z ⊓ x) = z ⊓ x ⊔ y ⊓ x := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le y (inf_le_right : z ⊓ x ≤ x)]
  rw [h1, h2, h3, dd, inf_comm y x]
  ac_rfl

theorem p_sup_p (x y z : α) : p x y z ⊔ p y z x = ee x y z := by
  have h := p_inf_p (α := αᵒᵈ) (OrderDual.toDual x) (OrderDual.toDual y) (OrderDual.toDual z)
  simp only [p, dd, ← toDual_sup, ← toDual_inf, OrderDual.toDual_inj] at h
  rw [p_eq, p_eq, ee, ← h]

omit [IsModularLattice α] in
theorem dd_rotate (x y z : α) : dd y z x = dd x y z := by
  simp only [dd]
  ac_rfl

omit [IsModularLattice α] in
theorem ee_rotate (x y z : α) : ee y z x = ee x y z := by
  simp only [ee]
  ac_rfl

/-- If `d = e` then the distributive law holds at `x, y, z`. -/
theorem distrib_of_dd_eq_ee {x y z : α} (h : dd x y z = ee x y z) :
    x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := by
  have hxe : x ⊓ ee x y z = x ⊓ (y ⊔ z) := by
    apply le_antisymm
    · exact le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_right))
    · exact le_inf inf_le_left (le_inf (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
        (inf_le_left.trans le_sup_right))
  have hxd : x ⊓ dd x y z = x ⊓ y ⊔ x ⊓ z := by
    have hle : x ⊓ y ⊔ z ⊓ x ≤ x := sup_le inf_le_left inf_le_right
    have : dd x y z = x ⊓ y ⊔ z ⊓ x ⊔ y ⊓ z := by
      simp only [dd]
      ac_rfl
    rw [this, inf_comm, sup_inf_assoc_of_le (y ⊓ z) hle, inf_comm z x]
    exact sup_eq_left.2 ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans le_sup_left)
  rw [← hxe, ← h, hxd]

/-- **The diamond.** A modular lattice in which the distributive law fails contains `M₃`. -/
theorem exists_isM3 (h : ¬ Distrib α) : ∃ a b c : α, IsM3 a b c := by
  simp only [Distrib, not_forall] at h
  obtain ⟨x, y, z, hxyz⟩ := h
  have hde : dd x y z ≠ ee x y z := fun e => hxyz (distrib_of_dd_eq_ee e)
  have m1 := p_inf_p x y z
  have m2 := p_inf_p y z x
  have m3 := p_inf_p z x y
  have j1 := p_sup_p x y z
  have j2 := p_sup_p y z x
  have j3 := p_sup_p z x y
  rw [dd_rotate] at m2
  rw [dd_rotate, dd_rotate] at m3
  rw [ee_rotate] at j2
  rw [ee_rotate, ee_rotate] at j3
  have hne : ∀ u v : α, u ⊓ v = dd x y z → u ⊔ v = ee x y z → u ≠ v := by
    rintro u v hm hj rfl
    rw [inf_idem] at hm
    rw [sup_idem] at hj
    exact hde (hm.symm.trans hj)
  refine ⟨p x y z, p y z x, p z x y, hne _ _ m1 j1, hne _ _ m2 j2, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hne _ _ m3 j3).symm
  · rw [m1, m2]
  · rw [m2, m3]
  · rw [j1, j2]
  · rw [j2, j3]

end Modular

/-- **Birkhoff's theorem**: a lattice is distributive iff it contains neither `N₅` nor `M₃`. -/
theorem distrib_iff : Distrib α ↔ (∀ a b c : α, ¬ IsN5 a b c) ∧ ∀ a b c : α, ¬ IsM3 a b c := by
  refine ⟨fun h => ⟨fun a b c => @not_isN5 _ _ h.isModularLattice a b c, h.not_isM3⟩, ?_⟩
  rintro ⟨h5, h3⟩
  have := isModularLattice_of_forall_not_isN5 h5
  by_contra hd
  obtain ⟨a, b, c, h⟩ := exists_isM3 hd
  exact h3 a b c h

/-! ### Daykin's theorem -/

open Finset
open scoped FinsetFamily

omit [Lattice α] in
theorem card_le_one_of_forall_eq {s : Finset α} {x : α} (h : ∀ y ∈ s, y = x) : #s ≤ 1 :=
  card_le_one.2 fun a ha b hb => (h a ha).trans (h b hb).symm

variable [DecidableEq α]

/-- **Daykin's theorem**: a lattice is distributive iff `|s| |t| ≤ |s ⊼ t| |s ⊻ t|` for all finite
`s, t`. -/
theorem distrib_iff_card :
    Distrib α ↔ ∀ s t : Finset α, #s * #t ≤ #(s ⊼ t) * #(s ⊻ t) := by
  constructor
  · intro h s t
    let : DistribLattice α := DistribLattice.ofInfSupLe fun a b c => (h a b c).le
    exact le_card_infs_mul_card_sups s t
  · intro h
    rw [distrib_iff]
    constructor
    · rintro a b c ⟨hac, hsup, hinf⟩
      have := h {b} {a, c}
      rw [card_singleton, card_pair hac.ne, one_mul] at this
      have h1 : #({b} ⊼ {a, c}) ≤ 1 := card_le_one_of_forall_eq (x := a ⊓ b) fun y hy => by
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_infs.1 hy
        rw [mem_singleton] at hu
        subst hu
        rcases mem_insert.1 hv with rfl | hv
        · exact inf_comm _ _
        · rw [mem_singleton.1 hv, hinf, inf_comm]
      have h2 : #({b} ⊻ {a, c}) ≤ 1 := card_le_one_of_forall_eq (x := a ⊔ b) fun y hy => by
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_sups.1 hy
        rw [mem_singleton] at hu
        subst hu
        rcases mem_insert.1 hv with rfl | hv
        · exact sup_comm _ _
        · rw [mem_singleton.1 hv, hsup, sup_comm]
      have := this.trans (Nat.mul_le_mul h1 h2)
      omega
    · rintro a b c ⟨-, hbc, -, h1, h2, h3, h4⟩
      have := h {a} {b, c}
      rw [card_singleton, card_pair hbc, one_mul] at this
      have h5 : #({a} ⊼ {b, c}) ≤ 1 := card_le_one_of_forall_eq (x := a ⊓ b) fun y hy => by
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_infs.1 hy
        rw [mem_singleton] at hu
        subst hu
        rcases mem_insert.1 hv with rfl | hv
        · rfl
        · rw [mem_singleton.1 hv, h1, h2, inf_comm]
      have h6 : #({a} ⊻ {b, c}) ≤ 1 := card_le_one_of_forall_eq (x := a ⊔ b) fun y hy => by
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_sups.1 hy
        rw [mem_singleton] at hu
        subst hu
        rcases mem_insert.1 hv with rfl | hv
        · rfl
        · rw [mem_singleton.1 hv, h3, h4, sup_comm]
      have := this.trans (Nat.mul_le_mul h5 h6)
      omega

end M3N5
