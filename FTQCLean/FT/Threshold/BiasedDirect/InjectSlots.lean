/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.DirectEncode
import FTQCLean.FT.Threshold.BiasedDirect.PathDecode

/-!
# The blocks of an injection

A bare qubit in any state is taken into the code at the first wait `l` of a qubit of the encoded
circuit: the qubit is measured jointly with the measured half of the first Bell pair of `l`. The
wait needs no incoming block, so that at the places of `l` the slots of the two parities are free.
The bare qubit is the first qubit of the slot `BiasedDirect.rawSlot` at the first address, where it
shares a parity with the half of the Bell pair. At an address with leading digit `2` or `3` the half
is alone in the other parity, and at one with leading digit `1` it is in no parity
(`BiasedDirect.injHalf`): the parity of the blocks gives the records of the X picture, and the
measurement of the blocks those of the Z picture, each where the decoder of
`FTQCLean.FT.Threshold.BiasedDirect.PathDecode` needs them.

## Main definitions

* `BiasedDirect.FreshWait`: a first location on a qubit that is a wait.
* `BiasedDirect.rawPart`: a bare qubit, with a wait.
* `BiasedDirect.injPart`, `BiasedDirect.injSlot`: the parts of the encoded circuit with injection
  and the slots of their blocks.

## Main statements

* `BiasedDirect.injSlot_injective`: the blocks are in different slots.
* `BiasedDirect.partBits_raw`: the bits of a bare qubit.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V (injection by teleportation); D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Sections 13.4 and 15.5.
-/

open Finset CSSTower

namespace BiasedDirect

open FibonacciScheme

/-! ### Slots -/

/-- **The slot of the bare qubit.** -/
def rawSlot : Slot := (true, (0, true))

/-- **The slot of the measured half of the Bell pair** at the address `a`. -/
def injHalf {j : ℕ} (a : Addr j) : Slot :=
  if lead a = 0 then (true, (1, true)) else if lead a = 1 then (false, (1, false))
    else (true, (1, false))

section Circ

variable {Out : Type} (D : Circuit Out) {j : ℕ}

/-- **The location `l` is a wait, and the first location on its qubit.** -/
def FreshWait (l : D.L) : Prop :=
  ∃ q, (cellAt D l).2.1 = .wait q ∧ (cellAt D l).2.2 q = .inl q

/-- The position of a half of a Bell pair: a measured half, a half that is used, or a half that is
not used. -/
theorem posOf_cases (i : D.L × Bool) (h : Bool) :
    (h = false ∧ posOf D (i, h) = (i.1, (1, i.2))) ∨ (h = true ∧ ∃ l, ∃ q ∈ (cellAt D l).2.1.supp,
      (cellAt D l).2.2 q = Sum.inr (i, true) ∧
        posOf D (i, h) = (l, (0, port (cellAt D l).2.1 q))) ∨
          h = true ∧ posOf D (i, h) = (i.1, (2, i.2)) := by
  cases h
  · exact Or.inl ⟨rfl, posOf_false D i⟩
  · by_cases h : ∃ l, UsedAt D i l
    · obtain ⟨l, q, hq, h⟩ := h
      exact Or.inr (Or.inl ⟨rfl, l, q, hq, h, posOf_of_used D hq h⟩)
    · exact Or.inr (Or.inr ⟨rfl, posOf_of_not_used D h⟩)

/-- **The blocks at a first wait**: the measured half of the first Bell pair, and blocks that are in
no parity. -/
theorem homeOf_freshWait {l : D.L} (hl : FreshWait D l) {v : (D.L × Bool) × Bool} {b : Slot}
    (hv : homeOf D v = (l, b)) :
    v = ((l, false), false) ∧ b = (true, (1, true)) ∨ b.1 = false ∧ b ≠ (false, (1, false)) := by
  obtain ⟨q, hq, hH⟩ := hl
  obtain ⟨⟨k, s⟩, h⟩ := v
  have h1 := Prod.ext_iff.mp hv
  have h2 : slotOf (cellAt D l).2.1 (D.basis l) (posOf D ((k, s), h)).2 = b := by
    refine Eq.trans ?_ h1.2
    exact congrArg (fun k => slotOf (cellAt D k).2.1 (D.basis k) _) h1.1.symm
  have h3 : (posOf D ((k, s), h)).1 = l := h1.1
  rw [hq] at h2
  rcases posOf_cases D (k, s) h with ⟨rfl, hp⟩ | ⟨rfl, l', q', hq', he, hp⟩ | ⟨rfl, hp⟩ <;>
    rw [hp] at h2 h3 <;> simp only at h2 h3 <;> subst h3
  · cases s
    · exact Or.inl ⟨rfl, h2.symm⟩
    · rw [← h2]
      exact Or.inr (by simp [slotOf])
  · rw [hq] at hq'
    rw [List.mem_singleton.mp hq', hH] at he
    exact absurd he Sum.inl_ne_inr
  · rw [← h2]
    cases s <;> exact Or.inr (by simp [slotOf])

/-! ### The parts -/

/-- **A bare qubit**: a wait on the first qubit of a block, whose other qubits are not used. -/
abbrev rawPart (n : ℕ) [NeZero n] : SelectCircuit Unit where
  Q := Fin n
  L := Unit
  prog := [((), .wait 0)]
  nodup := List.nodup_singleton _
  complete _ := List.mem_singleton_self _
  basis _ := false
  readout _ := ()
  sel _ := []

/-- **The bits of a bare qubit** are those of the fault at its wait, so that a fault stands for the
state of the qubit. The bits of the block in the Z picture are those of the first qubit, up to
errors on the others. -/
theorem partBits_raw {n : ℕ} [NeZero n] (F : Unit → Fault) (ω : Unit → Bool) :
    PartBits (rawPart n) (fun x : Unit × Fin n => x.2) F ω (fun m _ => (pic m (F ())).1.1)
      fun _ => (false, fun i => if i = 0 then 0 else (F ()).2.1.1) := by
  constructor
  · intro _
    change ∑ i, Function.update (0 : Fin n → Bool) 0 (0 + (F ()).1.1.1) i = _
    rw [sum_update_of_mem (mem_univ _)]
    refine (congrArg (_ + ·) (sum_eq_zero fun _ _ => rfl)).trans ?_
    rw [add_zero, zero_add]
    rfl
  · intro _ i
    change Function.update (0 : Fin n → Bool) 0 (0 + (F ()).2.1.1) i = (F ()).2.1.1 + _
    by_cases hi : i = 0
    · subst hi
      simp
    · change _ = (F ()).2.1.1 + (if i = 0 then 0 else (F ()).2.1.1)
      rw [Function.update_of_ne hi, ite_eq_right hi]
      exact (CharTwo.add_self_eq_zero _).symm

variable {T : Type} (I : Finset T)

/-- **The parts of an encoded circuit with injection** at the locations `I`: two Bell pairs for
every location, and a bare qubit for every location of `I`. -/
abbrev InjPart : Type := (T × Bool) ⊕ I

variable {I}

/-- The outcomes of the parts. -/
@[reducible]
def InjO (j : ℕ) : InjPart I → Type
  | .inl _ => Bool × Frame j
  | .inr _ => Unit

/-- The blocks of the parts. -/
@[reducible]
def InjY (j : ℕ) : InjPart I → Type
  | .inl _ => Bool × Addr j
  | .inr _ => Unit

instance : ∀ i : InjPart I, Fintype (InjY j i)
  | .inl _ => inferInstanceAs (Fintype (Bool × Addr j))
  | .inr _ => inferInstanceAs (Fintype Unit)

/-- The circuits of the parts. -/
abbrev injPart (t : ℕ) (B : SelectCircuit (Bool × Frame j)) :
    ∀ i : InjPart I, SelectCircuit (InjO j i)
  | .inl _ => B
  | .inr _ => rawPart (2 * t + 1)

/-- The acceptance of an attempt at a part. -/
def injOk : ∀ i : InjPart I, InjO j i → Bool
  | .inl _ => fun o => o.1
  | .inr _ => fun _ => true

/-- The qubits of the blocks of the parts. -/
def injOut {t : ℕ} {B : SelectCircuit (Bool × Frame j)}
    (out : (Bool × Addr j) × Fin (2 * t + 1) → B.Q) :
    ∀ i : InjPart I, InjY j i × Fin (2 * t + 1) → (injPart t B i).Q
  | .inl _ => out
  | .inr _ => fun x => x.2

variable (J : Finset D.L)

/-- **The slots of the blocks**: a bare qubit at the first address of its location, a measured half
of an injection in the slot of its address, and every other block where it is without injection. -/
noncomputable def injSlot : (Σ i : InjPart J, InjY j i) → (Addr j × D.L) × Slot
  | ⟨.inl i, y⟩ => if i.1 ∈ J ∧ i.2 = false ∧ y.1 = false then ((y.2, i.1), injHalf y.2)
      else encSlot D ⟨i, y⟩
  | ⟨.inr l, _⟩ => ((org, l), rawSlot)

variable {J}

theorem injHalf_ne (a : Addr j) : injHalf a ≠ rawSlot ∧
    ((injHalf a).1 = true ∨ injHalf a = (false, (1, false))) := by
  rw [injHalf]
  split_ifs <;> decide

theorem injSlot_injective (hJ : ∀ l ∈ J, FreshWait D l) :
    Function.Injective (injSlot D J (j := j)) := by
  have key : ∀ (i : D.L × Bool) (y : Bool × Addr j) (a : Addr j) (l : D.L) (b : Slot), l ∈ J →
      (b = rawSlot ∨ b = injHalf a) → ¬(i.1 ∈ J ∧ i.2 = false ∧ y.1 = false) →
        encSlot D ⟨i, y⟩ ≠ ((a, l), b) := by
    intro i y a l b hl hb hn he
    have h1 := Prod.ext_iff.mp he
    have h2 : homeOf D (i, y.1) = (l, b) := Prod.ext (Prod.ext_iff.mp h1.1).2 h1.2
    rcases homeOf_freshWait D (hJ l hl) h2 with ⟨h3, -⟩ | ⟨h3, h4⟩
    · obtain ⟨rfl, h5⟩ := Prod.ext_iff.mp h3
      exact hn ⟨hl, rfl, h5⟩
    · rcases hb with rfl | rfl
      · exact Bool.false_ne_true h3.symm
      · rcases (injHalf_ne a).2 with h5 | h5
        · exact Bool.false_ne_true (h3.symm.trans h5)
        · exact h4 h5
  rintro ⟨i | l, y⟩ ⟨i' | l', y'⟩ he
  · by_cases h : i.1 ∈ J ∧ i.2 = false ∧ y.1 = false <;>
      by_cases h' : i'.1 ∈ J ∧ i'.2 = false ∧ y'.1 = false
    · rw [injSlot, injSlot, ite_eq_left h, ite_eq_left h'] at he
      have h1 := Prod.ext_iff.mp (Prod.ext_iff.mp he).1
      obtain rfl : i = i' := Prod.ext h1.2 (h.2.1.trans h'.2.1.symm)
      obtain rfl : y = y' := Prod.ext (h.2.2.trans h'.2.2.symm) h1.1
      rfl
    · rw [injSlot, injSlot, ite_eq_left h, ite_eq_right h'] at he
      exact absurd he.symm (key _ _ _ _ _ h.1 (Or.inr rfl) h')
    · rw [injSlot, injSlot, ite_eq_right h, ite_eq_left h'] at he
      exact absurd he (key _ _ _ _ _ h'.1 (Or.inr rfl) h)
    · rw [injSlot, injSlot, ite_eq_right h, ite_eq_right h'] at he
      have h1 := encSlot_injective D he
      simp only [Sigma.mk.injEq, heq_eq_eq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rfl
  · by_cases h : i.1 ∈ J ∧ i.2 = false ∧ y.1 = false
    · rw [injSlot, injSlot, ite_eq_left h] at he
      exact absurd (Prod.ext_iff.mp he).2 (injHalf_ne _).1
    · rw [injSlot, injSlot, ite_eq_right h] at he
      exact absurd he (key _ _ _ _ _ l'.property (Or.inl rfl) h)
  · by_cases h' : i'.1 ∈ J ∧ i'.2 = false ∧ y'.1 = false
    · rw [injSlot, injSlot, ite_eq_left h'] at he
      exact absurd (Prod.ext_iff.mp he).2.symm (injHalf_ne _).1
    · rw [injSlot, injSlot, ite_eq_right h'] at he
      exact absurd he.symm (key _ _ _ _ _ l.property (Or.inl rfl) h')
  · obtain rfl : l = l' := Subtype.ext (Prod.ext_iff.mp (Prod.ext_iff.mp he).1).2
    rfl

/-! ### The slots of the other locations -/

/-- A block whose place belongs to no injection is where it is without injection. -/
theorem injSlot_of_notMem {i : D.L × Bool} {y : Bool × Addr j} (h : (homeOf D (i, y.1)).1 ∉ J) :
    injSlot D J ⟨.inl i, y⟩ = encSlot D ⟨i, y⟩ := by
  refine ite_eq_right fun hc => h ?_
  rw [hc.2.2, homeOf, posOf_false]
  exact hc.1

/-- **The blocks at a location without injection** are the ones there without injection. -/
theorem exists_of_injSlot {l : D.L} (hl : l ∉ J) {p : Σ i : InjPart J, InjY j i} {a : Addr j}
    {b : Slot} (h : injSlot D J p = ((a, l), b)) :
    ∃ i y, p = ⟨.inl i, y⟩ ∧ encSlot D ⟨i, y⟩ = ((a, l), b) := by
  obtain ⟨i | l', y⟩ := p
  · refine ⟨i, y, rfl, ?_⟩
    by_cases hc : i.1 ∈ J ∧ i.2 = false ∧ y.1 = false
    · rw [injSlot, ite_eq_left hc] at h
      have h1 : i.1 = l := (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2
      exact absurd (h1 ▸ hc.1) hl
    · rwa [injSlot, ite_eq_right hc] at h
  · have h1 : l'.val = l := (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2
    exact absurd (h1 ▸ l'.property) hl

/-- **The first slot of both parities is empty** at an injection. -/
theorem injSlot_ne (hJ : ∀ l ∈ J, FreshWait D l) {l : D.L} (hl : l ∈ J) (a : Addr j) :
    ((a, l), ((true, (0, false)) : Slot)) ∉ Set.range (injSlot D J) := by
  rintro ⟨⟨i | l', y⟩, h⟩
  · by_cases hc : i.1 ∈ J ∧ i.2 = false ∧ y.1 = false
    · rw [injSlot, ite_eq_left hc] at h
      have h1 : injHalf y.2 = (true, (0, false)) := (Prod.ext_iff.mp h).2
      rw [injHalf] at h1
      split_ifs at h1 <;> exact absurd h1 (by decide)
    · rw [injSlot, ite_eq_right hc] at h
      have h1 := Prod.ext_iff.mp h
      have h2 : homeOf D (i, y.1) = (l, (true, (0, false))) :=
        Prod.ext (Prod.ext_iff.mp h1.1).2 h1.2
      rcases homeOf_freshWait D (hJ l hl) h2 with ⟨-, h3⟩ | ⟨h3, -⟩
      · exact absurd h3 (by decide)
      · exact Bool.false_ne_true h3.symm
  · exact absurd (Prod.ext_iff.mp h).2 (by decide : rawSlot ≠ (true, (0, false)))

end Circ

end BiasedDirect
