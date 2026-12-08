/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneWiring

/-!
# Placing the physical rectangle addresses on block-wire edges

Each physical H or CNOT fault location is sent to its actual EC edge or its
gate column. For either rectangle the resulting map is injective and its
image is precisely the full search region. On a good CNOT the retained faults
also determine an optional local address. Physical replacement at a split still
requires evaluating the retained trailing ECs with identity on the omitted banks
and passing the resulting fixed-transcript residual into a joint continuation.
-/

open Finset ExRecWiring Steane713.Ancilla
open Steane713.Syndrome.Layout.ThreeRound (Address)

namespace Steane713.Syndrome.Wiring

variable {Edge : Type*} {n : ℕ}

/-- The first summand in the Hadamard gadget is its leading EC. -/
def placeH (i : Fin n) (a b : Edge) : Layout.ThreeRound.Hadamard.RightSite → Site Edge n
  | .inl x => .inl (a, x)
  | .inr (.inl x) => .inl (b, x)
  | .inr (.inr j) => .inr (i, j)

/-- The CNOT gate fault acts at one pair-column, while its four EC operands
retain both their physical addresses and their control/target labels. -/
def placeCNOT (i : Fin n) (a b c d : Edge) : CNOT.Site → Site Edge n
  | .inl (t, x) => .inl (if t then b else a, x)
  | .inr (.inl j) => .inr (i, j)
  | .inr (.inr (t, x)) => .inl (if t then d else c, x)

namespace Schedule

variable [DecidableEq Edge] (s : Schedule Edge n)

theorem placeH_injective {i : Fin n} {a b : Edge} (hp : s.ports i = .hadamard a b) :
    Function.Injective (placeH i a b) := by
  have ne : a ≠ b := by
    have dis := s.ports_disjoint i
    simpa [hp, Ports.inputs, Ports.outputs] using dis
  rintro (x | x | j) (y | y | k) eq <;> simp_all [placeH, ne.symm]

theorem placeCNOT_injective {i : Fin n} {a b c d : Edge} {hab : a ≠ b} {hcd : c ≠ d}
    (hp : s.ports i = .cnot a b c d hab hcd) : Function.Injective (placeCNOT i a b c d) := by
  have dis := s.ports_disjoint i
  rw [hp] at dis
  have sep : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    simp [Ports.inputs, Ports.outputs] at dis
    grind
  rcases sep with ⟨hac, had, hbc, hbd⟩
  rintro (⟨x, u⟩ | j | ⟨x, u⟩) (⟨y, v⟩ | k | ⟨y, v⟩) eq <;>
    (try cases x) <;> (try cases y) <;> simp_all [placeCNOT, eq_comm]

variable [Fintype Edge]

theorem placeH_image {i : Fin n} {a b : Edge} (hp : s.ports i = .hadamard a b) :
    univ.image (placeH i a b) = region s.wire ∅ i := by
  rw [s.region_sites, kept_empty, hp]
  ext x
  rcases x with ⟨e, u⟩ | ⟨j, w⟩
  · simp only [inl_mem_disjSum, mem_product, mem_univ, and_true, mem_image, true_and,
      Ports.inputs, Ports.outputs, mem_union, mem_singleton]
    constructor
    · rintro ⟨(v | v | g), he⟩ <;> simp_all [placeH, eq_comm]
    · rintro (rfl | rfl)
      · exact ⟨.inl u, rfl⟩
      · exact ⟨.inr (.inl u), rfl⟩
  · simp only [inr_mem_disjSum, mem_product, mem_univ, and_true, mem_image, true_and, mem_singleton]
    constructor
    · rintro ⟨(v | v | g), he⟩ <;> simp_all [placeH, eq_comm]
    · rintro rfl
      exact ⟨.inr (.inr w), rfl⟩

theorem placeCNOT_image {i : Fin n} {a b c d : Edge} {hab : a ≠ b} {hcd : c ≠ d}
    (hp : s.ports i = .cnot a b c d hab hcd) :
    univ.image (placeCNOT i a b c d) = region s.wire ∅ i := by
  rw [s.region_sites, kept_empty, hp]
  ext x
  rcases x with ⟨e, u⟩ | ⟨j, w⟩
  · simp only [inl_mem_disjSum, mem_product, mem_univ, and_true, mem_image, true_and,
      Ports.inputs, Ports.outputs, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨(⟨t, v⟩ | g | ⟨t, v⟩), he⟩ <;> (try cases t) <;> simp_all [placeCNOT, eq_comm]
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact ⟨.inl (false, u), rfl⟩
      · exact ⟨.inl (true, u), rfl⟩
      · exact ⟨.inr (.inr (false, u)), rfl⟩
      · exact ⟨.inr (.inr (true, u)), rfl⟩
  · simp only [inr_mem_disjSum, mem_product, mem_univ, and_true, mem_image, true_and, mem_singleton]
    constructor
    · rintro ⟨(⟨t, v⟩ | g | ⟨t, v⟩), he⟩ <;> simp_all [placeCNOT, eq_comm]
    · rintro rfl
      exact ⟨.inr (.inl w), rfl⟩

/-- The mask on the actual CNOT fault alphabet. Its gate and both input banks
are always tested. Each output bank follows its own edge. -/
theorem cnot_retained (B : Finset (Fin n)) {i : Fin n} {a b c d : Edge} {hab : a ≠ b}
    {hcd : c ≠ d} (hp : s.ports i = .cnot a b c d hab hcd) (x : CNOT.Site) :
    placeCNOT i a b c d x ∈ region s.wire B i ↔ match x with
      | .inr (.inr (t, _)) => (if t then d else c) ∈ s.kept B i
      | _ => True := by
  have dis := s.ports_disjoint i
  rw [hp] at dis
  have hc : c ∉ ({a, b} : Finset Edge) := fun h => disjoint_left.mp dis h (by simp [Ports.outputs])
  have hd : d ∉ ({a, b} : Finset Edge) := fun h => disjoint_left.mp dis h (by simp [Ports.outputs])
  rw [s.region_sites, hp]
  rcases x with ⟨t, u⟩ | j | ⟨t, u⟩
  · cases t <;> simp [placeCNOT, Ports.inputs]
  · simp [placeCNOT]
  · cases t <;> simp only [placeCNOT, Bool.false_eq_true, ite_false, ite_true,
      inl_mem_disjSum, mem_product, mem_univ, and_true, mem_union, Ports.inputs]
    · simp [hc]
    · simp [hd]

/-- An unflagged CNOT has zero or one actual local fault in the masked gadget.
Faults on output ECs delegated to a successor do not appear in this support. -/
theorem good_cnot_address (Φ : Finset (Site Edge n)) {i : Fin n} {a b c d : Edge} {hab : a ≠ b}
    {hcd : c ≠ d} (hp : s.ports i = .cnot a b c d hab hcd) (good : i ∉ bad s.wire Φ) :
    ∃ o : Option CNOT.Site, o.toFinset.image (placeCNOT i a b c d) =
      Φ ∩ region s.wire (bad s.wire Φ) i := by
  let active := Φ ∩ region s.wire (bad s.wire Φ) i
  have count : active.card ≤ 1 := by
    have safe := mt (flag_rule s.wire Φ i).mpr good
    dsimp [active]
    omega
  by_cases empty : active = ∅
  · exact ⟨none, by simpa only [Option.toFinset_none, image_empty] using empty.symm⟩
  · obtain ⟨x, hx⟩ := card_eq_one.mp (Nat.le_antisymm count
      (card_pos.mpr (nonempty_iff_ne_empty.mpr empty)))
    have member : x ∈ active := hx ▸ mem_singleton_self x
    have full := (region_antitone s.wire (empty_subset (bad s.wire Φ)) i) (mem_inter.mp member).2
    rw [← s.placeCNOT_image hp] at full
    obtain ⟨l, _, rfl⟩ := mem_image.mp full
    exact ⟨some l, by simpa only [Option.toFinset_some, image_singleton] using hx.symm⟩

end Schedule

end Steane713.Syndrome.Wiring
