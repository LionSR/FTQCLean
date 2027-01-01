/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedRep.GadgetSim
import FTQCLean.FT.Threshold.Reduction.WitnessReduction

/-!
# The faults behind the errors of a gadget

Let the faults of a gadget be dephasing (`BiasedRep.Tame`): no `X` part on a block and no `Z` part,
in the frame of the ancilla, on the ancilla. Then the output blocks have no logical `X` error, and
the other errors need many faults:

* the measurement of a parity is wrong only if faults hit more than half of its repetitions; a fault
  hits the repetition with its preparation, its measurement and its couplings
  (`BiasedRep.parGroup`);
* a qubit of an output block has a `Z` error only if its preparation or one of its couplings has a
  fault (`BiasedRep.outGroup`);
* the `X` measurement of a qubit of an input block is wrong only if the measurement or one of the
  couplings of the qubit in this gadget has a fault (`BiasedRep.inGroup`).

## Main definitions

* `BiasedRep.act`: the labels of a gadget used by the location.
* `BiasedRep.Tame`: dephasing faults of a gadget on a fault path.
* `BiasedRep.parGroup`, `BiasedRep.outGroup`, `BiasedRep.inGroup`: the groups of faults.

## Main statements

* `BiasedRep.Tame.blkErr`, `BiasedRep.Tame.exists_pick_parErr`, `BiasedRep.Tame.exists_outErr`,
  `BiasedRep.Tame.exists_inErr`.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section IV; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 15.5.
-/

open Finset

namespace BiasedRep

open CSSTower (Op PF Fault PSt)

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {t u : ℕ}

/-- **The labels of a gadget used by a location** `op` of basis `b`; at the others a spare qubit is
prepared. -/
def act (b : Bool) (op : Op Q) : Lab t u → Bool
  | .fresh _ _ => true
  | .anc _ _ => true
  | .cpl z _ s _ => inc b op z s
  | .read _ _ => true
  | .mx j _ => mxOn b op j
  | .close => false

/-! ### The groups -/

section Groups

variable (l : L) (b : Bool) (op : Op Q)

/-- **The dephasing faults that hit the repetition `k` of the measurement of the parity `z`.** -/
def parGroup (z : Bool) (k : Fin (2 * u + 1)) : Finset ((L × Lab t u) ⊕ (L × Lab t u)) :=
  {.inl (l, .anc z k), .inl (l, .read z k)} ∪
    ((univ.filter fun s => inc b op z s = true) ×ˢ univ).image fun y => .inl (l, .cpl z k y.1 y.2)

/-- **The dephasing faults that make a `Z` error at the qubit `i` of the output block `p`.** -/
def outGroup (p : Bool) (i : Fin (2 * t + 1)) : Finset ((L × Lab t u) ⊕ (L × Lab t u)) :=
  {.inl (l, .fresh p i)} ∪ ((univ.filter fun z => inc b op z (true, p) = true) ×ˢ univ).image
    fun y => .inl (l, .cpl y.1 y.2 (true, p) i)

/-- **The dephasing faults that flip the `X` measurement of the qubit `i` of the input block
`j`.** -/
def inGroup (j : Bool) (i : Fin (2 * t + 1)) : Finset ((L × Lab t u) ⊕ (L × Lab t u)) :=
  {.inl (l, .mx j i)} ∪ ((univ.filter fun z => inc b op z (false, j) = true) ×ˢ univ).image
    fun y => .inl (l, .cpl y.1 y.2 (false, j) i)

end Groups

variable {l : L} {b : Bool} {op : Op Q}

omit [DecidableEq Q] in
theorem mem_parGroup {z : Bool} {k : Fin (2 * u + 1)} {y : (L × Lab t u) ⊕ (L × Lab t u)} :
    y ∈ parGroup l b op z k ↔ y = .inl (l, .anc z k) ∨ y = .inl (l, .read z k) ∨
      ∃ s i, inc b op z s = true ∧ y = .inl (l, .cpl z k s i) := by
  simp only [parGroup, mem_union, mem_insert, mem_singleton, mem_image, mem_product, mem_filter,
    mem_univ, true_and, and_true, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨y, h, rfl⟩
    exact ⟨_, _, h, rfl⟩
  · rintro ⟨s, i, h, rfl⟩
    exact ⟨(s, i), h, rfl⟩

omit [DecidableEq Q] in
theorem mem_outGroup {p : Bool} {i : Fin (2 * t + 1)} {y : (L × Lab t u) ⊕ (L × Lab t u)} :
    y ∈ outGroup l b op p i ↔ y = .inl (l, .fresh p i) ∨
      ∃ z k, inc b op z (true, p) = true ∧ y = .inl (l, .cpl z k (true, p) i) := by
  simp only [outGroup, mem_union, mem_singleton, mem_image, mem_product, mem_filter,
    mem_univ, true_and, and_true]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨y, h, rfl⟩
    exact ⟨_, _, h, rfl⟩
  · rintro ⟨s, i, h, rfl⟩
    exact ⟨(s, i), h, rfl⟩

omit [DecidableEq Q] in
theorem mem_inGroup {j : Bool} {i : Fin (2 * t + 1)} {y : (L × Lab t u) ⊕ (L × Lab t u)} :
    y ∈ inGroup l b op j i ↔ y = .inl (l, .mx j i) ∨
      ∃ z k, inc b op z (false, j) = true ∧ y = .inl (l, .cpl z k (false, j) i) := by
  simp only [inGroup, mem_union, mem_singleton, mem_image, mem_product, mem_filter,
    mem_univ, true_and, and_true]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨y, h, rfl⟩
    exact ⟨_, _, h, rfl⟩
  · rintro ⟨s, i, h, rfl⟩
    exact ⟨(s, i), h, rfl⟩

/-! ### Dephasing faults of a gadget -/

/-- **Dephasing faults of a gadget** on the fault path `Φ`: every fault is at a location of the
first kind in `Φ`, a fault of a coupling has no `X` part on the block and no `Z` part on the
ancilla, and the preparations have no trivial parts. -/
structure Tame (Φ : Finset ((L × Lab t u) ⊕ (L × Lab t u))) (l : L) (b : Bool) (op : Op Q)
    (F : L × Lab t u → Fault) : Prop where
  /-- The places of the faults. -/
  zero : ∀ a, act b op a = true → .inl (l, a) ∉ Φ → F (l, a) = 0
  /-- The couplings. -/
  cpl : ∀ z k s i, inc b op z s = true →
    (F (l, .cpl z k s i)).1.1.1 = 0 ∧ (F (l, .cpl z k s i)).2.1.2 = 0
  /-- The preparations of the blocks. -/
  fresh : ∀ p i, (F (l, .fresh p i)).1 = 0
  /-- The preparations of the ancilla. -/
  anc : ∀ z k, (F (l, .anc z k)).2 = 0

/-- A majority of ones needs more ones than zeros. -/
theorem le_card_of_maj_ne {n : ℕ} {v : Fin (2 * n + 1) → Bool} (h : BitTower.maj n v ≠ 0) :
    n + 1 ≤ #{i | v i ≠ 0} := by
  by_contra hc
  exact h (BitTower.maj_eq_of_subset (W := {i | v i ≠ 0})
    (fun i hi => mem_filter.mpr ⟨mem_univ i, hi⟩) (by omega))

namespace Tame

variable {Φ : Finset ((L × Lab t u) ⊕ (L × Lab t u))} {F : L × Lab t u → Fault}
  (hF : Tame Φ l b op F)

include hF

/-- **Dephasing faults make no logical `X` error of an output block.** -/
theorem blkErr (p : Bool) : blkErr l b op F p = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have h := (runX_gadget (l := l) (b := b) (op := op) (f := fun y => (F y).1) (ω := 0) (u := u)
    (fun z k s i h => (hF.cpl z k s i h).1) 0).1 p i
  refine h.trans ((zero_add _).trans ?_)
  rw [hF.fresh]
  rfl

/-- A wrong measurement of a parity has a fault in its group. -/
theorem exists_read {z : Bool} {k : Fin (2 * u + 1)}
    (h : (errX l b op F).r (l, .read z k) ≠ 0) : ∃ y ∈ parGroup l b op z k, y ∈ Φ := by
  by_contra hc
  push Not at hc
  have h1 : F (l, .anc z k) = 0 := hF.zero _ rfl (hc _ (mem_parGroup.mpr (Or.inl rfl)))
  have h2 : F (l, .read z k) = 0 := hF.zero _ rfl (hc _ (mem_parGroup.mpr (Or.inr (Or.inl rfl))))
  have h3 : ∀ s i, inc b op z s = true → F (l, .cpl z k s i) = 0 := fun s i hs =>
    hF.zero (.cpl z k s i) hs (hc _ (mem_parGroup.mpr (Or.inr (Or.inr ⟨s, i, hs, rfl⟩))))
  refine h ?_
  refine ((runX_gadget (l := l) (b := b) (op := op) (f := fun y => (F y).1) (ω := 0) (u := u)
    (fun z k s i h => (hF.cpl z k s i h).1) 0).2 z k).trans ?_
  rw [h1, h2]
  refine (add_zero _).trans ((zero_add _).trans (sum_eq_zero fun y _ => ?_))
  split_ifs with hs h4
  · rw [h3 _ _ hs, hF.fresh]
    rfl
  · rw [h3 _ _ hs]
    rfl
  · rfl

/-- **A wrong majority of the measurements of a parity** has faults in more than half of the
groups. -/
theorem exists_pick_parErr {z : Bool} (h : parErr l b op F z ≠ 0) :
    ∃ S ∈ FaultGroups.pick (parGroup l b op z) (u + 1), S ⊆ Φ :=
  FaultGroups.exists_pick ((le_card_of_maj_ne h).trans (card_le_card fun k hk =>
    mem_filter.mpr ⟨mem_univ k, hF.exists_read (mem_filter.mp hk).2⟩))

/-- **A `Z` error of a qubit of an output block** has a fault in its group. -/
theorem exists_outErr {p : Bool} {i : Fin (2 * t + 1)} (h : outErr l b op F p i ≠ 0) :
    ∃ y ∈ outGroup l b op p i, y ∈ Φ := by
  by_contra hc
  push Not at hc
  have h1 : F (l, .fresh p i) = 0 := hF.zero _ rfl (hc _ (mem_outGroup.mpr (Or.inl rfl)))
  have h3 : ∀ z k, inc b op z (true, p) = true → F (l, .cpl z k (true, p) i) = 0 := fun z k hs =>
    hF.zero (.cpl z k (true, p) i) hs (hc _ (mem_outGroup.mpr (Or.inr ⟨z, k, hs, rfl⟩)))
  refine h ?_
  refine ((runZ_gadget (l := l) (b := b) (op := op) (f := fun y => (F y).2) (ω := 0) (u := u)
    (fun z k s i h => (hF.cpl z k s i h).2) 0).1 p i).trans ?_
  rw [h1]
  refine (zero_add _).trans (sum_eq_zero fun w _ => ?_)
  split_ifs with hs
  · rw [h3 _ _ hs, hF.anc]
    rfl
  · rfl

/-- **A wrong `X` measurement of a qubit of an input block** has a fault in its group. -/
theorem exists_inErr {j : Bool} (hj : mxOn b op j = true) {i : Fin (2 * t + 1)}
    (h : inErr l b op F j i ≠ 0) : ∃ y ∈ inGroup l b op j i, y ∈ Φ := by
  by_contra hc
  push Not at hc
  have h1 : F (l, .mx j i) = 0 := hF.zero _ hj (hc _ (mem_inGroup.mpr (Or.inl rfl)))
  have h3 : ∀ z k, inc b op z (false, j) = true → F (l, .cpl z k (false, j) i) = 0 := fun z k hs =>
    hF.zero (.cpl z k (false, j) i) hs (hc _ (mem_inGroup.mpr (Or.inr ⟨z, k, hs, rfl⟩)))
  refine h ?_
  refine ((runZ_gadget (l := l) (b := b) (op := op) (f := fun y => (F y).2) (ω := 0) (u := u)
    (fun z k s i h => (hF.cpl z k s i h).2) 0).2 j i hj).trans ?_
  rw [h1]
  refine (add_zero _).trans ((zero_add _).trans (sum_eq_zero fun w _ => ?_))
  split_ifs with hs
  · rw [h3 _ _ hs, hF.anc]
    rfl
  · rfl

end Tame

omit [DecidableEq Q] in
/-- **The tests without errors make no fault.** -/
theorem testFault_eq_zero {s m : Bool → Bool} (hs : ∀ z, s z = 0)
    (hm : ∀ j, mxOn b op j = true → m j = 0) : testFault b op s m = 0 := by
  have h0 := hs false
  have h1 := hs true
  have h2 := hm false
  have h3 := hm true
  cases op <;> cases b <;> simp_all [testFault, mxOn]

end BiasedRep
