/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedRep.Rate
import FTQCLean.FT.Threshold.Fibonacci.EncodedNoise

/-!
# The blocks of a location in a fixed circuit of parity measurements

Every location of a circuit `D` of operations on blocks (`FibonacciScheme.cellAt`) records sums of
its blocks. In the repetition code the sums in the X picture are parity measurements and those in
the Z picture come from `X` measurements of the blocks. This file puts the blocks of all locations
on places with the same circuit: every place has slots for blocks (`BiasedDirect.Slot`) and two
parities of slots (`BiasedDirect.cellPar`), and the slots depend on the type and on the basis of the
location (`BiasedDirect.slotOf`). A slot without block holds the value zero.

## Main definitions

* `BiasedDirect.Slot`, `BiasedDirect.slotOf`, `BiasedDirect.cellPar`: slots and parities.
* `BiasedDirect.testPos`: the positions of the blocks of a test.
* `BiasedDirect.homeOf`: the place and the slot of a block.

## Main statements

* `BiasedDirect.sum_cellPar`: a parity is the sum of the blocks of a test.
* `BiasedDirect.sum_testPos_cellPar`: the tests of the other picture have even overlap with the
  parities.
* `BiasedDirect.homeOf_injective`, `BiasedDirect.slot_of_mem_testPos`: the blocks of a test are in
  the slots of its positions.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section III and Appendix D; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset

namespace BiasedDirect

open CSSTower FibonacciScheme

/-! ### Positions and slots -/

section Slots

variable {Q L : Type}

/-- **The positions of the blocks of a location**: the block holding a qubit (`0`), the measured
half of a Bell pair (`1`) and the other half of a pair, if it is not used later (`2`), for each of
the two pairs of the location. -/
abbrev Pos : Type := Fin 3 × Bool

/-- **The slots of a place**: with the flag `true` those of the blocks in parities. -/
abbrev Slot : Type := Bool × Pos

/-- **The slot of a position**, for a location of the type `op` with the basis `b`. -/
def slotOf (op : Op Q) (b : Bool) (p : Pos) : Slot :=
  match op with
  | .cnot _ _ _ => if p.1 = 2 then (false, p) else (true, (p.1, p.2 ^^ b))
  | .wait _ => if p = (0, false) ∨ p = (1, false) then (true, (p.1, true)) else (false, p)
  | .prep _ => if p = (1, false) ∧ b = false then (true, p) else (false, p)
  | .meas _ => if (p = (0, false) ∨ p = (1, false)) ∧ b = false then (true, (1, decide (p.1 = 1)))
      else (false, p)

/-- **The parities of a place**: the blocks holding the two qubits with the second half, and the
first of these blocks with the first half. -/
def cellPar (z : Bool) (s : Slot) : Bool :=
  s.1 && bif z then decide (s.2.1 = 0) || (decide (s.2.1 = 1) && s.2.2)
    else !decide (s.2.1 = 2) && !s.2.2

/-- The parity that a location records as its test `t` in the X picture. -/
def parLab (op : Op Q) (b t : Bool) : Bool :=
  match op with
  | .cnot _ _ _ => t ^^ b
  | .wait _ => true
  | .prep _ => false
  | .meas _ => t

/-- **The positions of the blocks of a test**, in the picture where the basis is `b`. -/
def testPos (op : Op Q) (b t : Bool) : List Pos :=
  match op with
  | .cnot _ _ _ => bif t then (0, true) :: (bif b then [(1, true)] else [(0, false), (1, true)])
      else (0, false) :: (bif b then [(0, true), (1, false)] else [(1, false)])
  | .wait _ => [(0, false), (1, false)]
  | .prep _ => [(1, false)]
  | .meas _ => bif t then [(1, false)] else [(0, false)]

/-- The slots and the tests depend on the type of the location only. -/
theorem exists_kind (op : Op Q) : ∃ k, slotOf op = slotOf (BiasedRep.kinds k) ∧
    parLab op = parLab (BiasedRep.kinds k) ∧ testPos op = testPos (BiasedRep.kinds k) ∧
      active op = active (BiasedRep.kinds k) := by
  cases op
  · exact ⟨0, rfl, rfl, rfl, rfl⟩
  · exact ⟨1, rfl, rfl, rfl, rfl⟩
  · exact ⟨2, rfl, rfl, rfl, rfl⟩
  · exact ⟨3, rfl, rfl, rfl, rfl⟩

theorem slotOf_injective (op : Op Q) (b : Bool) : Function.Injective (slotOf op b) := by
  obtain ⟨k, h, -⟩ := exists_kind op
  rw [h]
  have h1 : ∀ k b p p', slotOf (BiasedRep.kinds k) b p = slotOf (BiasedRep.kinds k) b p' →
      p = p' := by decide
  exact fun p p' => h1 k b p p'

/-- The slots of a parity that can hold a block are those of a test. -/
theorem mem_testPos_slotOf {op : Op Q} {b t : Bool} (h : active op b t = true) :
    ((testPos op b t).map (slotOf op b)).Nodup ∧ ∀ s, s ∈ (testPos op b t).map (slotOf op b) ↔
      cellPar (parLab op b t) s = true ∧ ∃ p, slotOf op b p = s := by
  obtain ⟨k, h1, h2, h3, h4⟩ := exists_kind op
  rw [h1, h2, h3]
  rw [h4] at h
  revert h
  have h5 : ∀ k b t, active (BiasedRep.kinds k) b t = true →
      ((testPos (BiasedRep.kinds k) b t).map (slotOf (BiasedRep.kinds k) b)).Nodup ∧
        ∀ s, s ∈ (testPos (BiasedRep.kinds k) b t).map (slotOf (BiasedRep.kinds k) b) ↔
          cellPar (parLab (BiasedRep.kinds k) b t) s = true ∧
            ∃ p, slotOf (BiasedRep.kinds k) b p = s := by decide +kernel
  exact h5 k b t

/-- **A parity is the sum of the blocks of a test**, if the slots without block hold the value
zero. -/
theorem sum_cellPar {op : Op Q} {b t : Bool} (h : active op b t = true) {X : Slot → Bool}
    (hX : ∀ s, (∀ p, slotOf op b p ≠ s) → X s = 0) :
    ∑ s, cellPar (parLab op b t) s * X s =
      ((testPos op b t).map fun p => X (slotOf op b p)).sum := by
  obtain ⟨h1, h2⟩ := mem_testPos_slotOf h
  have h3 : ((testPos op b t).map fun p => X (slotOf op b p)).sum =
      ∑ s ∈ ((testPos op b t).map (slotOf op b)).toFinset, X s := by
    rw [List.sum_toFinset _ h1, List.map_map]
    rfl
  rw [h3]
  refine (sum_subset_zero_on_sdiff (subset_univ _) (fun s hs => ?_) fun s hs => ?_).symm
  · rw [mem_sdiff, List.mem_toFinset, h2] at hs
    cases hc : cellPar (parLab op b t) s
    · exact zero_mul _
    · rw [hX s fun p hp => hs.2 ⟨hc, p, hp⟩]
      exact mul_zero _
  · rw [((h2 s).mp (List.mem_toFinset.mp hs)).1]
    exact (one_mul _).symm

/-- **Even overlap**: every parity contains an even number of blocks of a test in the other
picture. -/
theorem sum_testPos_cellPar {op : Op Q} {b t : Bool} (h : active op (!b) t = true) (z : Bool) :
    ((testPos op (!b) t).map fun p => cellPar z (slotOf op b p)).sum = 0 := by
  cases op <;> cases b <;> cases t <;> cases z <;> first | rfl | exact absurd h Bool.false_ne_true

/-- **The slots of the blocks in parities.** -/
def actSlots : Finset Slot := {s | s.1 = true ∧ s.2.1 ≠ 2}

theorem cellPar_mem {z : Bool} {s : Slot} : cellPar z s = true → s ∈ actSlots := by
  revert z s
  decide

/-- **The slots that matter for a test in the Z picture**: those of all blocks in parities, or the
single block of a test without parities. -/
def zSlots (op : Op Q) (b t : Bool) : Finset Slot :=
  if active op (!b) t = true then
    if ∀ p ∈ testPos op (!b) t, slotOf op b p ∈ actSlots then actSlots
    else ((testPos op (!b) t).map (slotOf op b)).toFinset
  else ∅

theorem mem_zSlots {op : Op Q} {b t : Bool} {p : Pos} (h : active op (!b) t = true)
    (hp : p ∈ testPos op (!b) t) : slotOf op b p ∈ zSlots op b t ∧
      ∀ z, cellPar z (slotOf op b p) = true → ∀ x, cellPar z x = true → x ∈ zSlots op b t := by
  obtain ⟨k, h1, -, h3, h4⟩ := exists_kind op
  rw [h3] at hp
  rw [zSlots, h1, h3, h4]
  rw [h4] at h
  have h5 : ∀ k b t, active (BiasedRep.kinds k) (!b) t = true →
      ∀ p ∈ testPos (BiasedRep.kinds k) (!b) t,
        slotOf (BiasedRep.kinds k) b p ∈ zSlots (BiasedRep.kinds k) b t ∧
          ∀ z, cellPar z (slotOf (BiasedRep.kinds k) b p) = true → ∀ x, cellPar z x = true →
            x ∈ zSlots (BiasedRep.kinds k) b t := by
    decide +kernel
  exact h5 k b t h p hp

theorem zSlots_cases (op : Op Q) (b t : Bool) : zSlots op b t = ∅ ∨ zSlots op b t = actSlots ∨
    ∃ x, zSlots op b t = {x} ∧ ∀ z, cellPar z x = false := by
  obtain ⟨k, h1, -, h3, h4⟩ := exists_kind op
  rw [zSlots, h1, h3, h4]
  have h5 : ∀ k b t, zSlots (BiasedRep.kinds k) b t = ∅ ∨
      zSlots (BiasedRep.kinds k) b t = actSlots ∨
        ∃ x, zSlots (BiasedRep.kinds k) b t = {x} ∧ ∀ z, cellPar z x = false := by
    decide +kernel
  exact h5 k b t

end Slots

/-! ### The blocks of a circuit -/

section Blocks

variable {Q L : Type}

/-- The qubit at the port `p` of a location. -/
def qubitAt : Op Q → Bool → Q
  | .cnot a c _, p => bif p then c else a
  | .wait q, _ | .prep q, _ | .meas q, _ => q

/-- **The block at a position of a location.** -/
def blkAt (c : Cell Q L) (p : Pos) : Blk Q L :=
  if p.1 = 0 then c.2.2 (qubitAt c.2.1 p.2) else half c.1 p.2 false

theorem testBlk_eq_map (c : Cell Q L) (b t : Bool) :
    testBlk c b t = (testPos c.2.1 b t).map (blkAt c) := by
  obtain ⟨l, op, H⟩ := c
  cases op <;> cases b <;> cases t <;> rfl

/-- The blocks of a test are at the port of a qubit, or measured halves. -/
theorem mem_testPos [DecidableEq Q] {op : Op Q} {b t : Bool} {p : Pos} (h : p ∈ testPos op b t) :
    p.1 = 1 ∨ p.1 = 0 ∧ qubitAt op p.2 ∈ op.supp ∧ port op (qubitAt op p.2) = p.2 := by
  obtain ⟨k, s⟩ := p
  cases op with
  | cnot a c hac =>
    have h1 : k = 1 ∨ k = 0 := by
      cases b <;> cases t <;> simp [testPos] at h <;> grind
    refine h1.imp id fun h1 => ⟨h1, ?_⟩
    cases s <;> simp [qubitAt, Op.supp, port, hac]
  | _ =>
    have h1 : k = 1 ∨ k = 0 ∧ s = false := by
      cases t <;> simp [testPos] at h <;> grind
    refine h1.imp id fun h1 => ⟨h1.1, ?_⟩
    simp [qubitAt, Op.supp, port, h1.2]

variable {Out : Type} (D : Circuit Out)

/-- A location uses the output half of the Bell pair `i`. -/
def UsedAt (i : D.L × Bool) (l : D.L) : Prop :=
  ∃ q ∈ (cellAt D l).2.1.supp, (cellAt D l).2.2 q = Sum.inr (i, true)

open scoped Classical in
/-- **The position of a half of a Bell pair**: a measured half is at its own location, the other one
at the location that uses it, if there is one. -/
noncomputable def posOf (u : (D.L × Bool) × Bool) : D.L × Pos :=
  if u.2 = false then (u.1.1, (1, u.1.2))
  else if h : ∃ l, UsedAt D u.1 l then
    (h.choose, (0, port (cellAt D h.choose).2.1 h.choose_spec.choose))
  else (u.1.1, (2, u.1.2))

theorem posOf_false (i : D.L × Bool) : posOf D (i, false) = (i.1, (1, i.2)) := ite_eq_left rfl

theorem posOf_of_used {i : D.L × Bool} {l : D.L} {q : D.Q} (hq : q ∈ (cellAt D l).2.1.supp)
    (h : (cellAt D l).2.2 q = Sum.inr (i, true)) :
    posOf D (i, true) = (l, (0, port (cellAt D l).2.1 q)) := by
  have hu : ∃ l, UsedAt D i l := ⟨l, q, hq, h⟩
  rw [posOf, ite_eq_right (by simp), dite_eq_left hu]
  have h1 := hu.choose_spec.choose_spec
  have hl : hu.choose = l := by
    by_contra hne
    refine cellBlk_disjoint_of_ne D hne (Sum.inr (i, true))
      (List.mem_append_left _ (List.mem_map.mpr ⟨_, h1.1, h1.2⟩))
        (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, h⟩))
  have h2 : hu.choose_spec.choose = q :=
    (circCells_valid D _ (cellAt_mem D l)).1
      (((congrArg (fun k => (cellAt D k).2.2 _) hl).symm.trans h1.2).trans h.symm)
  exact Prod.ext hl (congrArg (Prod.mk 0) (congrArg₂ (fun k q => port (cellAt D k).2.1 q) hl h2))

theorem posOf_of_not_used {i : D.L × Bool} (h : ¬∃ l, UsedAt D i l) :
    posOf D (i, true) = (i.1, (2, i.2)) := by
  rw [posOf, ite_eq_right (by simp), dite_eq_right h]

theorem posOf_injective : Function.Injective (posOf D) := by
  have key : ∀ i : D.L × Bool, (∃ l q, q ∈ (cellAt D l).2.1.supp ∧
      (cellAt D l).2.2 q = Sum.inr (i, true) ∧
        posOf D (i, true) = (l, (0, port (cellAt D l).2.1 q))) ∨
          posOf D (i, true) = (i.1, (2, i.2)) := fun i => by
    by_cases h : ∃ l, UsedAt D i l
    · obtain ⟨l, q, hq, h⟩ := h
      exact Or.inl ⟨l, q, hq, h, posOf_of_used D hq h⟩
    · exact Or.inr (posOf_of_not_used D h)
  rintro ⟨i, _ | _⟩ ⟨i', _ | _⟩ h
  · rw [posOf_false, posOf_false] at h
    simp only [Prod.mk.injEq, true_and] at h
    rw [Prod.ext h.1 h.2]
  · rw [posOf_false] at h
    rcases key i' with ⟨l, q, -, -, h1⟩ | h1 <;> rw [h1] at h <;> simp at h
  · rw [posOf_false] at h
    rcases key i with ⟨l, q, -, -, h1⟩ | h1 <;> rw [h1] at h <;> simp at h
  · rcases key i with ⟨l, q, hq, h0, h1⟩ | h1 <;>
      rcases key i' with ⟨l', q', hq', h0', h1'⟩ | h1' <;>
        rw [h1, h1'] at h <;> simp only [Prod.mk.injEq, true_and] at h
    · obtain ⟨rfl, hp⟩ := h
      obtain rfl := port_inj hq hq' hp
      exact congrArg (fun i => (i, true)) (Prod.ext_iff.mp (Sum.inr.inj (h0.symm.trans h0'))).1
    · simp at h
    · simp at h
    · rw [Prod.ext h.1 h.2]

/-- **The place and the slot of a half of a Bell pair.** -/
noncomputable def homeOf (u : (D.L × Bool) × Bool) : D.L × Slot :=
  ((posOf D u).1, slotOf (cellAt D (posOf D u).1).2.1 (D.basis (posOf D u).1) (posOf D u).2)

theorem homeOf_injective : Function.Injective (homeOf D) := by
  intro u u' h
  have h1 := Prod.ext_iff.mp h
  refine posOf_injective D (Prod.ext h1.1 (slotOf_injective _ _ (h1.2.trans ?_)))
  exact congrArg (fun l => slotOf (cellAt D l).2.1 (D.basis l) (posOf D u').2) h1.1.symm

/-- **The blocks of a test are in the slots of its positions**: the values `X` of the slots, zero
for a slot without block, are the values of the blocks, zero for the initial blocks. -/
theorem slot_of_mem_testPos {X : D.L × Slot → Bool} (hX : ∀ x, x ∉ Set.range (homeOf D) → X x = 0)
    {l : D.L} {b t : Bool} {p : Pos} (hp : p ∈ testPos (cellAt D l).2.1 b t) :
    X (l, slotOf (cellAt D l).2.1 (D.basis l) p) =
      Sum.elim (fun _ => 0) (fun u => X (homeOf D u)) (blkAt (cellAt D l) p) := by
  obtain ⟨k, s⟩ := p
  rcases mem_testPos hp with h | ⟨h, hq, hs⟩ <;> obtain rfl := h
  · change _ = X (homeOf D (((cellAt D l).1, s), false))
    rw [cellAt_fst, homeOf, posOf_false]
  · change _ = Sum.elim _ _ ((cellAt D l).2.2 (qubitAt (cellAt D l).2.1 s))
    simp only at hs hq
    rcases hH : (cellAt D l).2.2 (qubitAt (cellAt D l).2.1 s) with q | ⟨i, h⟩
    · refine hX _ ?_
      rintro ⟨u, hu⟩
      have h1 := Prod.ext_iff.mp hu
      have h2 : posOf D u = (l, (0, s)) := Prod.ext h1.1 (slotOf_injective (cellAt D l).2.1
        (D.basis l) (Eq.trans (congrArg (fun l' => slotOf (cellAt D l').2.1 (D.basis l')
          (posOf D u).2) h1.1.symm) h1.2))
      obtain ⟨i, _ | _⟩ := u
      · rw [posOf_false] at h2
        simp at h2
      · by_cases hu : ∃ l, UsedAt D i l
        · obtain ⟨l', q', hq', h'⟩ := hu
          rw [posOf_of_used D hq' h'] at h2
          simp only [Prod.mk.injEq, true_and] at h2
          obtain ⟨rfl, hp'⟩ := h2
          obtain rfl := port_inj hq' hq (hp'.trans hs.symm)
          exact Sum.inl_ne_inr (hH.symm.trans h')
        · rw [posOf_of_not_used D hu] at h2
          simp at h2
    · obtain rfl : h = true := ((circCells_valid D _ (cellAt_mem D l)).2 _ _ _ _ hH).1
      change _ = X (homeOf D (i, true))
      rw [homeOf, posOf_of_used D hq hH, hs]

open scoped Classical in
/-- A half of a Bell pair in the slot of a position of a test is the block at this position. -/
theorem blkAt_of_homeOf {l : D.L} {b t : Bool} {p : Pos} (hp : p ∈ testPos (cellAt D l).2.1 b t)
    {v : (D.L × Bool) × Bool}
    (h : homeOf D v = (l, slotOf (cellAt D l).2.1 (D.basis l) p)) :
    blkAt (cellAt D l) p = Sum.inr v := by
  have h1 := slot_of_mem_testPos D (X := fun x => decide (x = homeOf D v))
    (fun x hx => decide_eq_false fun he => hx ⟨v, he.symm⟩) hp
  rw [decide_eq_true h.symm] at h1
  rcases hb : blkAt (cellAt D l) p with q | v'
  · rw [hb] at h1
    exact absurd h1.symm Bool.false_ne_true
  · rw [hb] at h1
    exact congrArg Sum.inr (homeOf_injective D (of_decide_eq_true h1.symm))

end Blocks

end BiasedDirect
