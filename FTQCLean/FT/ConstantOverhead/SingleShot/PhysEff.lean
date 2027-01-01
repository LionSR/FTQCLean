/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Protocol
import FTQCLean.FT.Tower.CSS.Circuits.ExtractionProgramCSS

/-!
# The fault spreads of the counted locations of the single-shot engine

The failure bounds of the protocol (`SingleShotCSS.CSSProtocol.FailBound`,
`SingleShotCSS.CSSProtocol.TowerBound`) hold for every physical extraction circuit whose locations
`Λ` spread their faults onto the error coordinates `ExtLoc` of the engine
(`FTQCLean/FT/ConstantOverhead/Protocol/Circuit.lean`,
`FTQCLean/FT/ConstantOverhead/SingleShot/CircuitGates.lean`) by maps `effX`, `effZ` with spreads of
size at most `sc` and multiplicities at most `K'`. This file gives these maps for the counted
locations `SingleShotSpace.EngineLoc` of the protocol, one location per qubit and time step, with
the extraction slot of `FTQCLean/FT/Tower/CSS/Circuits/ExtractionProgramCSS.lean` (bare ancillas,
the `CNOT`s of the `Z`-type checks `HX` before those of the `X`-type checks `HZ`,
`ExtractionSchedule.XFirst`).

## The effects

Round `t`, block `i` in the slot `σ = slot i`, a slot of `S₀` steps. The engine index of a data
flip after the step `j` of the slot is `σ S₀ + j + 1` (`PhysEff.slotIdx`), and that of a flip
after the gate step is `0`. In the `X` sector (`effX`), with the readers the checks of `HX` and
the writers the checks of `HZ` (the hook errors come from the writers, `CSSTower.ExtProg.flipX`):

* the data location `(q, J)`, `J < s S₀`: the wait of an idle qubit flips `q` at index `J + 1`;
  if `q` is in a `CNOT` at that step the location hosts nothing (`∅`);
* the data location `(q, s S₀)` (the gate step): the wait of a block without transversal `CNOT`
  flips `q` at index `0`; the control of a transversal `CNOT` onto block `i'` flips `q` in `i`
  and in `i'` at index `0`; the target of a transversal `CNOT` hosts nothing (`∅`);
* the reader ancilla `(c, j)` (preparation, `CNOT`, wait or measurement): the outcome of `c`, and
  the data qubit of its `CNOT` at step `j` (index `σ S₀ + j + 1`);
* the writer ancilla `(c', j)`: the data qubits `q` of `c'` with `j ≤ τ c' q`, at the index
  `σ S₀ + τ c' q + 1` of their `CNOT` (the hook errors, and the `CNOT` at step `j` itself);

and every location of a block that is not live in its round has the empty effect. The `Z`
sector (`effZ`) is the same with the roles of readers and writers exchanged
(`CSSTower.ExtProg.flipZ`). Both are one map `PhysEff.eff` with the readers and the writers as
parameters.

## Main definitions

* `PhysEff.eff`, `PhysEff.effX`, `PhysEff.effZ`: the effects of the counted locations.
* `PhysEff.Compat`: the conditions on the two in-slot schedules used by the bounds, implied by
  `ExtractionSchedule.XFirst` in both sectors.
* `SingleShotCSS.CSSProtocol.protocolLocEquiv`: the locations of the noise model of the tower
  bound (towers, engine, read-out) are the counted locations of the protocol.

## Main statements

* `PhysEff.card_effX_le`, `PhysEff.card_effZ_le`: spreads of size at most `max 2 r`, `r` the row
  weight of the checks of the other sector.
* `PhysEff.mult_effX_le`, `PhysEff.mult_effZ_le`: multiplicities at most `S₀`, independent of the
  stagger period `s`.
* `PhysEff.effX_live`, `PhysEff.effZ_live`: the effects reach only live blocks.
* `PhysEff.exists_hgp_eff`: for `hgp H H` with degrees at most `D`, an `XFirst` slot of
  `S₀ = 2 (3 D - 1) + 2` steps whose effects have spreads at most `2 D` and multiplicities at
  most `S₀`.
* `SingleShotCSS.CSSProtocol.isLocalStochastic_protocolLoc`: a local stochastic law on the
  counted locations is a local stochastic law on the locations of the noise model.

**Scope restriction (bare ancillas, `X`-sector first):** the effects are those of one bare
ancilla per check with its hook errors, in a slot where every `CNOT` of `HX` precedes every
`CNOT` of `HZ`, not those of the Shor ancillas of Gottesman (`arXiv:1310.2984v3`, Section 5). See
`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5 and 7.
-/

open Finset ExtractionSchedule ConstantOverheadCircuit SingleShotSpace

namespace PhysEff

/-! ### The effects -/

section Eff

variable {Q CR CW A : Type} [Fintype Q] [DecidableEq Q] [Fintype CR] [DecidableEq CR]
  [Fintype CW] [DecidableEq CW] {B T S₀ s : ℕ}

/-- **The engine index of a data flip after the step `j` of the slot of block `i`**: the
`σ S₀ + j + 1`-th flip of the round, `σ = slot i` (index `0` is the flip after the gate
step). -/
def slotIdx (slot : Fin B → Fin s) (i : Fin B) (j : Fin S₀) : Fin (s * S₀ + 1) :=
  ⟨slot i * S₀ + j + 1, by have := slot_mul_add_lt (slot i).isLt j.isLt; omega⟩

@[simp] theorem slotIdx_val (slot : Fin B → Fin s) (i : Fin B) (j : Fin S₀) :
    (slotIdx slot i j : ℕ) = slot i * S₀ + j + 1 := rfl

variable (HR : Matrix CR Q F2) (HW : Matrix CW Q F2) (τR : CR → Q → Fin S₀)
  (τW : CW → Q → Fin S₀) (slot : Fin B → Fin s)

/-- **The data qubit `q` of block `i` is in a `CNOT` at the step `J` of the round**: a check of
either kind on `q` has its `CNOT` with `q` at the step `J - slot i · S₀` of the slot. -/
def BusyAt (i : Fin B) (J : ℕ) (q : Q) : Prop :=
  (∃ c, HR c q ≠ 0 ∧ (slot i : ℕ) * S₀ + τR c q = J) ∨
    ∃ c, HW c q ≠ 0 ∧ (slot i : ℕ) * S₀ + τW c q = J

instance instDecidableBusyAt (i : Fin B) (J : ℕ) (q : Q) :
    Decidable (BusyAt HR HW τR τW slot i J q) := by
  unfold BusyAt
  infer_instance

omit [Fintype Q] [DecidableEq Q] [Fintype CR] [DecidableEq CR] [Fintype CW] [DecidableEq CW] in
theorem busyAt_comm (i : Fin B) (J : ℕ) (q : Q) :
    BusyAt HR HW τR τW slot i J q ↔ BusyAt HW HR τW τR slot i J q :=
  or_comm

/-- **The ancilla `a` acts on the data qubit `q` at the step `m`**, as a reader (`side a = inl c`)
or as a writer (`side a = inr c`). -/
def Acts (side : A → CR ⊕ CW) (a : A) (q : Q) (m : Fin S₀) : Prop :=
  (∃ c, side a = .inl c ∧ HR c q ≠ 0 ∧ τR c q = m) ∨
    ∃ c, side a = .inr c ∧ HW c q ≠ 0 ∧ τW c q = m

variable (partner : Fin T → Fin B → Option (Fin B)) (isTgt : Fin T → Fin B → Bool)
  (live : Fin T → Fin B → Bool)

/-- **The effect of the gate-step location of the data qubit `q` of block `i` in round `t`**:
the control of a transversal `CNOT` onto `partner t i = some i'` flips both qubits after the gate,
the target hosts nothing (`isTgt`), and an idle qubit waits. -/
def gateEff {C : Type} [DecidableEq C] (t : Fin T) (i : Fin B) (q : Q) :
    Finset (ExtLoc (Fin B × Q) (Fin B × C) (s * S₀) T) :=
  match partner t i with
  | some i' => {.inl ((i, q), 0, t), .inl ((i', q), 0, t)}
  | none => if isTgt t i then ∅ else {.inl ((i, q), 0, t)}

/-- **The effect of the location of an ancilla of block `i` at the step `j` of its slot**: a
reader flips its outcome and, at its `CNOT`, the data qubit after it; a writer flips the data
qubits of its check after their `CNOT`s at the steps from `j` on (hook errors). -/
def ancEff (t : Fin T) (i : Fin B) :
    CR ⊕ CW → Fin S₀ → Finset (ExtLoc (Fin B × Q) (Fin B × CR) (s * S₀) T)
  | .inl c, j => insert (.inr (.inl ((i, c), t)))
      ((univ.filter fun q => HR c q ≠ 0 ∧ τR c q = j).image
        fun q => .inl ((i, q), slotIdx slot i j, t))
  | .inr c, j => (univ.filter fun q => HW c q ≠ 0 ∧ j ≤ τW c q).image
      fun q => .inl ((i, q), slotIdx slot i (τW c q), t)

/-- **The effects of the counted locations of the engine** in the sector whose checks `HR` are
read by the ancillas with `side a = inl _` (see the module docstring). The locations of a block
that is not live in its round have no effect. -/
def eff (side : A → CR ⊕ CW) :
    EngineLoc Q A B T S₀ s → Finset (ExtLoc (Fin B × Q) (Fin B × CR) (s * S₀) T)
  | (t, i, .inl (q, J)) =>
    if live t i then
      if hJ : (J : ℕ) < s * S₀ then
        if BusyAt HR HW τR τW slot i J q then ∅ else {.inl ((i, q), ⟨J + 1, by omega⟩, t)}
      else gateEff partner isTgt t i q
    else ∅
  | (t, i, .inr (a, j)) => if live t i then ancEff HR HW τR τW slot t i (side a) j else ∅

/-- **The conditions on the two schedules of a slot** used by the bounds: a preparation step and
a distinct measurement step, every `CNOT` before the measurement, two valid schedules, and no
`CNOT`s of the two kinds on one data qubit at one step. -/
structure Compat : Prop where
  two_le : 2 ≤ S₀
  lastR : ∀ c q, (τR c q : ℕ) + 1 < S₀
  lastW : ∀ c q, (τW c q : ℕ) + 1 < S₀
  validR : Valid HR τR
  validW : Valid HW τW
  cross : ∀ c c' q, HR c q ≠ 0 → HW c' q ≠ 0 → τR c q ≠ τW c' q

variable {HR HW τR τW slot partner isTgt live}

/-! ### Spreads -/

omit [Fintype Q] in
theorem card_gateEff_le {C : Type} [DecidableEq C] (t : Fin T) (i : Fin B) (q : Q) :
    #(gateEff (S₀ := S₀) (s := s) (C := C) partner isTgt t i q) ≤ 2 := by
  unfold gateEff
  split
  · exact card_le_two
  · split_ifs <;> simp

omit [Fintype CR] [Fintype CW] [DecidableEq CW] in
theorem card_ancEff_le (hv : Valid HR τR) {r : ℕ} (hr : ∀ c, #(univ.filter fun q => HW c q ≠ 0) ≤ r)
    (t : Fin T) (i : Fin B) (a : CR ⊕ CW) (j : Fin S₀) :
    #(ancEff HR HW τR τW slot t i a j) ≤ max 2 r := by
  rcases a with c | c
  · refine (card_insert_le _ _).trans ((Nat.succ_le_succ (card_image_le.trans ?_)).trans
      (le_max_left _ _))
    refine card_le_one.2 fun q hq q' hq' => by_contra fun hne => ?_
    simp only [mem_filter, mem_univ, true_and] at hq hq'
    exact hv.1 c q q' hq.1 hq'.1 hne (hq.2.trans hq'.2.symm)
  · refine card_image_le.trans ((card_le_card fun q hq => ?_).trans ((hr c).trans
      (le_max_right _ _)))
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    exact hq.1

omit [DecidableEq CW] in
/-- **The spreads of the effects** have at most `max 2 r` elements, `r` the row weight of the
writers. -/
theorem card_eff_le (hv : Valid HR τR) {r : ℕ}
    (hr : ∀ c, #(univ.filter fun q => HW c q ≠ 0) ≤ r) (side : A → CR ⊕ CW)
    (l : EngineLoc Q A B T S₀ s) :
    #(eff HR HW τR τW slot partner isTgt live side l) ≤ max 2 r := by
  obtain ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩ := l
  · simp only [eff]
    split_ifs
    · simp
    · simp
    · exact (card_gateEff_le t i q).trans (le_max_left _ _)
    · simp
  · simp only [eff]
    split_ifs
    · exact card_ancEff_le hv hr t i _ j
    · simp

/-! ### Membership -/

omit [DecidableEq CW] in
/-- **The locations whose effect contains a data flip**: the wait of an idle data qubit, the
gate step of its block or of the control of a `CNOT` onto it (index `0`), or an ancilla acting
on it at a step `m` of the slot, at a step `j ≤ m` (index `σ S₀ + m + 1`). -/
theorem mem_eff_data {side : A → CR ⊕ CW} {l : EngineLoc Q A B T S₀ s} {i₀ : Fin B} {q₀ : Q}
    {k : Fin (s * S₀ + 1)} {t₀ : Fin T}
    (h : (.inl ((i₀, q₀), k, t₀) : ExtLoc (Fin B × Q) (Fin B × CR) (s * S₀) T) ∈
      eff HR HW τR τW slot partner isTgt live side l) :
    (live t₀ i₀ = true ∧ ∃ J : Fin (s * S₀ + 1), (J : ℕ) < s * S₀ ∧
        l = (t₀, i₀, .inl (q₀, J)) ∧ (k : ℕ) = J + 1) ∨
      (∃ i, live t₀ i = true ∧ l = (t₀, i, .inl (q₀, Fin.last _)) ∧ (k : ℕ) = 0 ∧
        (i = i₀ ∨ partner t₀ i = some i₀)) ∨
      (live t₀ i₀ = true ∧ ∃ a j m, l = (t₀, i₀, .inr (a, j)) ∧ Acts HR HW τR τW side a q₀ m ∧
        j ≤ m ∧ (k : ℕ) = slot i₀ * S₀ + m + 1) := by
  obtain ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩ := l
  · simp only [eff] at h
    split_ifs at h with hl hJ hb
    · simp at h
    · simp only [mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
      exact Or.inl ⟨hl, J, hJ, rfl, rfl⟩
    · have hJl : J = Fin.last _ := Fin.ext (by have := J.isLt; simp only [Fin.val_last]; omega)
      subst hJl
      refine Or.inr (Or.inl ?_)
      unfold gateEff at h
      split at h
      · rename_i i' hp
        simp only [mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        · exact ⟨_, hl, rfl, rfl, Or.inl rfl⟩
        · exact ⟨_, hl, rfl, rfl, Or.inr hp⟩
      · split_ifs at h
        · simp at h
        · simp only [mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
          exact ⟨_, hl, rfl, rfl, Or.inl rfl⟩
    · simp at h
  · simp only [eff] at h
    split_ifs at h with hl
    · refine Or.inr (Or.inr ?_)
      rcases hs : side a with c | c <;> rw [hs] at h <;> simp only [ancEff] at h
      · simp only [mem_insert, reduceCtorEq, mem_image, mem_filter, mem_univ, true_and,
          false_or, Sum.inl.injEq, Prod.mk.injEq] at h
        obtain ⟨q, ⟨hq, hτ⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
        exact ⟨hl, a, j, j, rfl, Or.inl ⟨c, hs, hq, hτ⟩, le_rfl, rfl⟩
      · simp only [mem_image, mem_filter, mem_univ, true_and, Sum.inl.injEq,
          Prod.mk.injEq] at h
        obtain ⟨q, ⟨hq, hj⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
        exact ⟨hl, a, j, τW c q, rfl, Or.inr ⟨c, hs, hq, rfl⟩, hj, rfl⟩
    · simp at h

omit [DecidableEq CW] in
/-- **The locations whose effect contains an outcome flip** are the locations of the reader
ancilla of that check. -/
theorem mem_eff_outcome {side : A → CR ⊕ CW} {l : EngineLoc Q A B T S₀ s} {i₀ : Fin B} {c₀ : CR}
    {t₀ : Fin T}
    (h : (.inr (.inl ((i₀, c₀), t₀)) : ExtLoc (Fin B × Q) (Fin B × CR) (s * S₀) T) ∈
      eff HR HW τR τW slot partner isTgt live side l) :
    live t₀ i₀ = true ∧ ∃ a j, l = (t₀, i₀, .inr (a, j)) ∧ side a = .inl c₀ := by
  obtain ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩ := l
  · simp only [eff] at h
    split_ifs at h
    · simp at h
    · simp at h
    · unfold gateEff at h
      split at h
      · simp at h
      · split_ifs at h <;> simp at h
    · simp at h
  · simp only [eff] at h
    split_ifs at h with hl
    · rcases hs : side a with c | c <;> rw [hs] at h <;> simp only [ancEff] at h
      · simp only [mem_insert, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, mem_image,
          reduceCtorEq, and_false, exists_false, or_false] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨hl, a, j, rfl, hs⟩
      · simp at h
    · simp at h

omit [DecidableEq CW] in
/-- No counted location of the engine flips a read-out bit: those are the read-out locations. -/
theorem not_mem_eff_readout (side : A → CR ⊕ CW) (l : EngineLoc Q A B T S₀ s) (q : Fin B × Q) :
    (.inr (.inr q) : ExtLoc (Fin B × Q) (Fin B × CR) (s * S₀) T) ∉
      eff HR HW τR τW slot partner isTgt live side l := by
  intro h
  obtain ⟨t, i, ⟨q', J⟩ | ⟨a, j⟩⟩ := l
  · simp only [eff] at h
    split_ifs at h
    · simp at h
    · simp at h
    · unfold gateEff at h
      split at h
      · simp at h
      · split_ifs at h <;> simp at h
    · simp at h
  · simp only [eff] at h
    split_ifs at h
    · rcases hs : side a with c | c <;> rw [hs] at h <;> simp [ancEff] at h
    · simp at h

/-! ### Multiplicities -/

omit [Fintype Q] [DecidableEq Q] [Fintype CR] [DecidableEq CR] [Fintype CW] [DecidableEq CW] in
/-- Two ancillas acting on one data qubit at one step are equal. -/
theorem Acts.unique (hc : Compat HR HW τR τW) {side : A → CR ⊕ CW}
    (hside : Function.Injective side) {a₁ a₂ : A} {q : Q} {m : Fin S₀}
    (h₁ : Acts HR HW τR τW side a₁ q m) (h₂ : Acts HR HW τR τW side a₂ q m) : a₁ = a₂ := by
  classical
  refine hside ?_
  rcases h₁ with ⟨c₁, hs₁, hq₁, hτ₁⟩ | ⟨c₁, hs₁, hq₁, hτ₁⟩ <;>
    rcases h₂ with ⟨c₂, hs₂, hq₂, hτ₂⟩ | ⟨c₂, hs₂, hq₂, hτ₂⟩ <;> rw [hs₁, hs₂]
  · by_contra hne
    exact hc.validR.2 c₁ c₂ q hq₁ hq₂ (fun e => hne (e ▸ rfl)) (hτ₁.trans hτ₂.symm)
  · exact absurd (hτ₁.trans hτ₂.symm) (hc.cross c₁ c₂ q hq₁ hq₂)
  · exact absurd (hτ₂.trans hτ₁.symm) (hc.cross c₂ c₁ q hq₂ hq₁)
  · by_contra hne
    exact hc.validW.2 c₁ c₂ q hq₁ hq₂ (fun e => hne (e ▸ rfl)) (hτ₁.trans hτ₂.symm)

omit [Fintype Q] [DecidableEq Q] [Fintype CR] [DecidableEq CR] [Fintype CW] [DecidableEq CW] in
/-- An ancilla acts on a data qubit only before the measurement step. -/
theorem Acts.lt (hc : Compat HR HW τR τW) {side : A → CR ⊕ CW} {a : A} {q : Q} {m : Fin S₀}
    (h : Acts HR HW τR τW side a q m) : (m : ℕ) + 1 < S₀ := by
  rcases h with ⟨c, -, -, rfl⟩ | ⟨c, -, -, rfl⟩
  · exact hc.lastR c q
  · exact hc.lastW c q

set_option synthInstance.maxSize 4096 in
omit [DecidableEq CW] in
/-- **The multiplicities of the effects are at most `S₀`**, whatever the stagger period `s`: an
outcome flip is reached from the `S₀` locations of its ancilla; a data flip after a step of the
slot from the wait of the qubit or from the locations at the steps `j ≤ m` of the one ancilla
acting on it at that step `m ≤ S₀ - 2`; a data flip after the gate step from the gate step of its
block and that of the one control of a `CNOT` onto it (`hp`). -/
theorem mult_eff_le [Fintype A] (hc : Compat HR HW τR τW) {side : A → CR ⊕ CW}
    (hside : Function.Injective side)
    (hp : ∀ t i₁ i₂ i', partner t i₁ = some i' → partner t i₂ = some i' → i₁ = i₂)
    (e : ExtLoc (Fin B × Q) (Fin B × CR) (s * S₀) T) :
    #(univ.filter fun l : EngineLoc Q A B T S₀ s =>
      e ∈ eff HR HW τR τW slot partner isTgt live side l) ≤ S₀ := by
  classical
  have h2 := hc.two_le
  let z : Fin S₀ := ⟨0, by omega⟩
  let o : Fin S₀ := ⟨1, by omega⟩
  let la : Fin S₀ := ⟨S₀ - 1, by omega⟩
  rcases e with ⟨⟨i₀, q₀⟩, k, t₀⟩ | ⟨⟨i₀, c₀⟩, t₀⟩ | q₀
  · let g : EngineLoc Q A B T S₀ s → Fin S₀ := fun l =>
      Sum.elim (fun x => if (x.2 : ℕ) < s * S₀ then la else if l.2.1 = i₀ then z else o)
        (fun y => y.2) l.2.2
    refine (card_le_card_of_injOn g (fun _ _ => mem_coe.2 (mem_univ _)) ?_).trans
      (by simp)
    intro l₁ h₁ l₂ h₂ hg
    rw [mem_coe, mem_filter] at h₁ h₂
    rcases mem_eff_data h₁.2 with ⟨-, J₁, hJ₁, rfl, hk₁⟩ | ⟨i₁, -, rfl, hk₁, hi₁⟩ |
      ⟨-, a₁, j₁, m₁, rfl, ha₁, hj₁, hk₁⟩ <;>
    rcases mem_eff_data h₂.2 with ⟨-, J₂, hJ₂, rfl, hk₂⟩ | ⟨i₂, -, rfl, hk₂, hi₂⟩ |
      ⟨-, a₂, j₂, m₂, rfl, ha₂, hj₂, hk₂⟩
    · obtain rfl : J₁ = J₂ := Fin.ext (by omega)
      rfl
    · omega
    · have := congrArg Fin.val hg
      have hl := ha₂.lt hc
      simp only [g, hJ₁, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, la] at this
      have := Fin.le_iff_val_le_val.1 hj₂
      omega
    · omega
    · have hlast : ¬ ((Fin.last (s * S₀) : ℕ) < s * S₀) := by simp
      by_cases e₁ : i₁ = i₀ <;> by_cases e₂ : i₂ = i₀
      · rw [e₁, e₂]
      · have := congrArg Fin.val hg
        simp only [g, hlast, e₁, e₂, ↓reduceIte, Sum.elim_inl, z, o] at this
        omega
      · have := congrArg Fin.val hg
        simp only [g, hlast, e₁, e₂, ↓reduceIte, Sum.elim_inl, z, o] at this
        omega
      · rw [hp t₀ i₁ i₂ i₀ (hi₁.resolve_left e₁) (hi₂.resolve_left e₂)]
    · omega
    · have := congrArg Fin.val hg
      have hl := ha₁.lt hc
      simp only [g, hJ₂, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, la] at this
      have := Fin.le_iff_val_le_val.1 hj₁
      omega
    · omega
    · have hj : j₁ = j₂ := hg
      obtain rfl : m₁ = m₂ := Fin.ext (by omega)
      obtain rfl := ha₁.unique hc hside ha₂
      rw [hj]
  · let g : EngineLoc Q A B T S₀ s → Fin S₀ := fun l => Sum.elim (fun _ => z) (fun y => y.2) l.2.2
    refine (card_le_card_of_injOn g (fun _ _ => mem_coe.2 (mem_univ _)) ?_).trans
      (by simp)
    intro l₁ h₁ l₂ h₂ hg
    rw [mem_coe, mem_filter] at h₁ h₂
    obtain ⟨-, a₁, j₁, rfl, ha₁⟩ := mem_eff_outcome h₁.2
    obtain ⟨-, a₂, j₂, rfl, ha₂⟩ := mem_eff_outcome h₂.2
    have hj : j₁ = j₂ := hg
    rw [hside (ha₁.trans ha₂.symm), hj]
  · rw [filter_false_of_mem fun l _ => not_mem_eff_readout side l q₀]
    simp

set_option synthInstance.maxSize 4096 in
omit [DecidableEq CW] in
/-- **The data flips at the last index `s S₀` of a round are reached from at most one location**:
the wait at the last step of the round. A gate step reaches index `0 < s S₀` only, an ancilla
reaches an index inside its slot, before its measurement step. -/
theorem card_eff_last_le_one [Fintype A] (hc : Compat HR HW τR τW) (side : A → CR ⊕ CW)
    (i₀ : Fin B) (q₀ : Q) (t₀ : Fin T) :
    #(univ.filter fun l : EngineLoc Q A B T S₀ s =>
      (.inl ((i₀, q₀), Fin.last _, t₀) : ExtLoc (Fin B × Q) (Fin B × CR) (s * S₀) T) ∈
        eff HR HW τR τW slot partner isTgt live side l) ≤ 1 := by
  have h2 := hc.two_le
  have hlt : ∀ m : Fin S₀, (m : ℕ) + 1 < S₀ → ¬ (slot i₀ : ℕ) * S₀ + m + 1 = s * S₀ := by
    intro m hm h
    have := slot_mul_add_lt (slot i₀).isLt (show (m : ℕ) + 1 < S₀ from hm)
    omega
  have key : ∀ l, (.inl ((i₀, q₀), Fin.last _, t₀) : ExtLoc (Fin B × Q) (Fin B × CR) (s * S₀) T) ∈
      eff HR HW τR τW slot partner isTgt live side l →
      ∃ J : Fin (s * S₀ + 1), (J : ℕ) + 1 = s * S₀ ∧ l = (t₀, i₀, .inl (q₀, J)) := by
    intro l h
    rcases mem_eff_data h with ⟨-, J, -, rfl, hk⟩ | ⟨i, -, -, hk, -⟩ | ⟨-, a, j, m, -, ha, -, hk⟩
    · exact ⟨J, by simpa using hk.symm, rfl⟩
    · have hs : s = 0 := by
        rw [Fin.val_last] at hk
        rcases Nat.mul_eq_zero.1 hk with h | h
        · exact h
        · omega
      subst hs
      exact (slot i).elim0
    · rw [Fin.val_last] at hk
      exact absurd hk.symm (hlt m (ha.lt hc))
  refine card_le_one.2 fun l₁ h₁ l₂ h₂ => ?_
  obtain ⟨J₁, hJ₁, rfl⟩ := key l₁ (mem_filter.1 h₁).2
  obtain ⟨J₂, hJ₂, rfl⟩ := key l₂ (mem_filter.1 h₂).2
  obtain rfl : J₁ = J₂ := Fin.ext (by omega)
  rfl

/-! ### Liveness -/

/-- The blocks and rounds of the error coordinates: a data or outcome flip of block `i` in round
`t` is live when `live t i`; a read-out flip is not reached by the engine. -/
def ExtLive {C : Type} (live : Fin T → Fin B → Bool) :
    ExtLoc (Fin B × Q) (Fin B × C) (s * S₀) T → Prop
  | .inl ((i, _), _, t) => live t i = true
  | .inr (.inl ((i, _), t)) => live t i = true
  | .inr (.inr _) => False

omit [DecidableEq CW] in
/-- **The effects reach only live blocks**, when every control of a transversal `CNOT` has a live
target. -/
theorem eff_live (hpl : ∀ t i i', partner t i = some i' → live t i' = true)
    (side : A → CR ⊕ CW) (l : EngineLoc Q A B T S₀ s)
    {e : ExtLoc (Fin B × Q) (Fin B × CR) (s * S₀) T}
    (he : e ∈ eff HR HW τR τW slot partner isTgt live side l) : ExtLive live e := by
  rcases e with ⟨⟨i₀, q₀⟩, k, t₀⟩ | ⟨⟨i₀, c₀⟩, t₀⟩ | q₀
  · rcases mem_eff_data he with ⟨hl, -⟩ | ⟨i, hl, -, -, rfl | hi⟩ | ⟨hl, -⟩
    · exact hl
    · exact hl
    · exact hpl _ _ _ hi
    · exact hl
  · exact (mem_eff_outcome he).1
  · exact not_mem_eff_readout side l q₀ he

end Eff

/-! ### The two sectors of a CSS code -/

section CSS

variable {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX] [DecidableEq CX]
  [Fintype CZ] [DecidableEq CZ] {B T S₀ s : ℕ}
  (HX : Matrix CX Q F2) (HZ : Matrix CZ Q F2) (τX : CX → Q → Fin S₀) (τZ : CZ → Q → Fin S₀)
  (slot : Fin B → Fin s) (live : Fin T → Fin B → Bool)
  (partner : Fin T → Fin B → Option (Fin B)) (isTgt : Fin T → Fin B → Bool)

/-- **The `X` effects of the counted locations** (`CSSTower.ExtProg.flipX`): the ancillas of the
checks `HX` read, those of `HZ` write. -/
abbrev effX :
    EngineLoc Q (CX ⊕ CZ) B T S₀ s → Finset (ExtLoc (Fin B × Q) (Fin B × CX) (s * S₀) T) :=
  eff HX HZ τX τZ slot partner isTgt live id

/-- **The `Z` effects of the counted locations** (`CSSTower.ExtProg.flipZ`): the ancillas of the
checks `HZ` read, those of `HX` write. -/
abbrev effZ :
    EngineLoc Q (CX ⊕ CZ) B T S₀ s → Finset (ExtLoc (Fin B × Q) (Fin B × CZ) (s * S₀) T) :=
  eff HZ HX τZ τX slot partner isTgt live Sum.swap

variable {HX HZ τX τZ}

omit [Fintype Q] [DecidableEq Q] [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- In the slot of block `i`, a data qubit is in a `CNOT` of the counted locations exactly when it
is in a `CNOT` of the slot program (`CSSTower.ExtProg.Busy`). -/
theorem busyAt_iff_busy (i : Fin B) (j : Fin S₀) (q : Q) :
    BusyAt HX HZ τX τZ slot i (slot i * S₀ + j) q ↔
      CSSTower.ExtProg.Busy (CSSTower.ExtProg.cssH HX HZ) (CSSTower.ExtProg.cssτ τX τZ) j q := by
  unfold BusyAt CSSTower.ExtProg.Busy
  constructor
  · rintro (⟨c, hc, he⟩ | ⟨c, hc, he⟩)
    · exact ⟨.inl c, hc, Fin.ext (by simp only [CSSTower.ExtProg.cssτ_inl]; omega)⟩
    · exact ⟨.inr c, hc, Fin.ext (by simp only [CSSTower.ExtProg.cssτ_inr]; omega)⟩
  · rintro ⟨c | c, hc, rfl⟩
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr ⟨c, hc, rfl⟩

omit [Fintype Q] [DecidableEq Q] [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- `XFirst` gives the conditions of the bounds in the `X` sector. -/
theorem _root_.ExtractionSchedule.XFirst.compatX (h : XFirst HX HZ τX τZ) :
    Compat HX HZ τX τZ :=
  ⟨h.two_le, h.lastX, h.lastZ, h.validX, h.validZ,
    fun c c' q _ _ he => (h.lt c q c' q).ne (congrArg Fin.val he)⟩

omit [Fintype Q] [DecidableEq Q] [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- `XFirst` gives the conditions of the bounds in the `Z` sector. -/
theorem _root_.ExtractionSchedule.XFirst.compatZ (h : XFirst HX HZ τX τZ) :
    Compat HZ HX τZ τX :=
  ⟨h.two_le, h.lastZ, h.lastX, h.validZ, h.validX,
    fun c c' q _ _ he => (h.lt c' q c q).ne' (congrArg Fin.val he)⟩

variable {slot live partner isTgt}

omit [DecidableEq CZ] in
/-- **The `X` spreads** have at most `max 2 r` elements, `r` the row weight of `HZ`. -/
theorem card_effX_le (h : XFirst HX HZ τX τZ) {r : ℕ}
    (hr : ∀ c, #(univ.filter fun q => HZ c q ≠ 0) ≤ r) (l : EngineLoc Q (CX ⊕ CZ) B T S₀ s) :
    #(effX HX HZ τX τZ slot live partner isTgt l) ≤ max 2 r :=
  card_eff_le h.validX hr id l

omit [DecidableEq CX] in
/-- **The `Z` spreads** have at most `max 2 r` elements, `r` the row weight of `HX`. -/
theorem card_effZ_le (h : XFirst HX HZ τX τZ) {r : ℕ}
    (hr : ∀ c, #(univ.filter fun q => HX c q ≠ 0) ≤ r) (l : EngineLoc Q (CX ⊕ CZ) B T S₀ s) :
    #(effZ HX HZ τX τZ slot live partner isTgt l) ≤ max 2 r :=
  card_eff_le h.validZ hr Sum.swap l

set_option synthInstance.maxSize 4096 in
omit [DecidableEq CZ] in
/-- **The `X` multiplicities** are at most `S₀`. -/
theorem mult_effX_le (h : XFirst HX HZ τX τZ)
    (hp : ∀ t i₁ i₂ i', partner t i₁ = some i' → partner t i₂ = some i' → i₁ = i₂)
    (e : ExtLoc (Fin B × Q) (Fin B × CX) (s * S₀) T) :
    #(univ.filter fun l : EngineLoc Q (CX ⊕ CZ) B T S₀ s =>
      e ∈ effX HX HZ τX τZ slot live partner isTgt l) ≤ S₀ :=
  mult_eff_le h.compatX Function.injective_id hp e

set_option synthInstance.maxSize 4096 in
omit [DecidableEq CX] in
/-- **The `Z` multiplicities** are at most `S₀`. -/
theorem mult_effZ_le (h : XFirst HX HZ τX τZ)
    (hp : ∀ t i₁ i₂ i', partner t i₁ = some i' → partner t i₂ = some i' → i₁ = i₂)
    (e : ExtLoc (Fin B × Q) (Fin B × CZ) (s * S₀) T) :
    #(univ.filter fun l : EngineLoc Q (CX ⊕ CZ) B T S₀ s =>
      e ∈ effZ HX HZ τX τZ slot live partner isTgt l) ≤ S₀ :=
  mult_eff_le h.compatZ Sum.swap_leftInverse.injective hp e

omit [DecidableEq CZ] in
/-- **The `X` effects reach only live blocks.** -/
theorem effX_live (hpl : ∀ t i i', partner t i = some i' → live t i' = true)
    (l : EngineLoc Q (CX ⊕ CZ) B T S₀ s) {e : ExtLoc (Fin B × Q) (Fin B × CX) (s * S₀) T}
    (he : e ∈ effX HX HZ τX τZ slot live partner isTgt l) : ExtLive live e :=
  eff_live hpl id l he

omit [DecidableEq CX] in
/-- **The `Z` effects reach only live blocks.** -/
theorem effZ_live (hpl : ∀ t i i', partner t i = some i' → live t i' = true)
    (l : EngineLoc Q (CX ⊕ CZ) B T S₀ s) {e : ExtLoc (Fin B × Q) (Fin B × CZ) (s * S₀) T}
    (he : e ∈ effZ HX HZ τX τZ slot live partner isTgt l) : ExtLive live e :=
  eff_live hpl Sum.swap l he

end CSS

/-! ### The hypergraph product -/

section HGP

open HGPSSF SmallSetFlip

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **The row weight of the `X`-type checks of `hgp H H`** is at most `2 D`. -/
theorem card_row_hgpHZ_le {H : Matrix κ ι F2} {D : ℕ} (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) (c : ι × κ) : #(univ.filter (hgpHZ H H c · ≠ 0)) ≤ D + D := by
  refine (card_le_card_of_injOn (hgpSwapEquiv κ ι κ ι) (fun q hq => ?_)
    (hgpSwapEquiv κ ι κ ι).injective.injOn).trans (card_row_hgpHX_le hcn hrn c.swap)
  rw [mem_coe, mem_filter] at hq ⊢
  rw [hgpHZ_eq_submatrix_hgpHX] at hq
  exact ⟨mem_univ _, hq.2⟩

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **The effects of the counted locations for `hgp H H`** (Gottesman `arXiv:1310.2984v3`,
Sections 5 and 7). If every bit and every check of `H` has degree at most `D ≥ 1`, there is an
`XFirst` slot of `S₀ = 2 (3 D - 1) + 2` steps for the checks of `hgp H H` such that for every
assignment of slots, live blocks and transversal `CNOT`s (with at most one control per target),
the `X` and `Z` effects of the counted locations have spreads of size at most `sc = 2 D` and
multiplicities at most `K' = S₀`, the constants of `CSSProtocol.FailBound` and
`CSSProtocol.TowerBound`. -/
theorem exists_hgp_eff {H : Matrix κ ι F2} {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(FlipDecoder.nbr H j)
    ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) :
    ∃ (τX : κ × ι → Qb κ ι → Fin (2 * (D + D + D - 1) + 2))
      (τZ : ι × κ → Qb κ ι → Fin (2 * (D + D + D - 1) + 2)),
      XFirst (hgpHX H H) (hgpHZ H H) τX τZ ∧
      ∀ {B T s : ℕ} (slot : Fin B → Fin s) (live : Fin T → Fin B → Bool)
        (partner : Fin T → Fin B → Option (Fin B)) (isTgt : Fin T → Fin B → Bool),
        (∀ t i₁ i₂ i', partner t i₁ = some i' → partner t i₂ = some i' → i₁ = i₂) →
        (∀ l, #(effX (hgpHX H H) (hgpHZ H H) τX τZ slot live partner isTgt l) ≤ 2 * D) ∧
        (∀ l, #(effZ (hgpHX H H) (hgpHZ H H) τX τZ slot live partner isTgt l) ≤ 2 * D) ∧
        (∀ e : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) (s * (2 * (D + D + D - 1) + 2)) T,
          #(univ.filter fun l : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B T
              (2 * (D + D + D - 1) + 2) s =>
              e ∈ effX (hgpHX H H) (hgpHZ H H) τX τZ slot live partner isTgt l) ≤
            2 * (D + D + D - 1) + 2) ∧
        (∀ e : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) (s * (2 * (D + D + D - 1) + 2)) T,
          #(univ.filter fun l : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B T
              (2 * (D + D + D - 1) + 2) s =>
            e ∈ effZ (hgpHX H H) (hgpHZ H H) τX τZ slot live partner isTgt l) ≤
            2 * (D + D + D - 1) + 2) := by
  obtain ⟨τX, τZ, -, -, h⟩ := exists_xfirst_hgp hD hcn hrn
  have h2 : max 2 (D + D) = 2 * D := by omega
  refine ⟨_, _, h, fun slot live partner isTgt hp => ⟨fun l => ?_, fun l => ?_,
    mult_effX_le h hp, mult_effZ_le h hp⟩⟩
  · exact h2 ▸ card_effX_le h (card_row_hgpHZ_le hcn hrn) l
  · exact h2 ▸ card_effZ_le h (card_row_hgpHX_le hcn hrn) l

end HGP

end PhysEff

/-! ### The locations of the noise model are the counted locations -/

namespace SingleShotSpace

open ConstantOverheadJointNoise FTQCLean.Tower

/-- **The joint locations of `N` circuits and of `α ⊕ β`**, the circuits listed along `e`: the
locations `α`, then `β`, then those of the circuits. -/
def jointLocEquiv {N : ℕ} {Out : Type} (Y : Fin N → Circ Out) {ιT : Type} (e : ιT ≃ Fin N)
    (α β : Type*) : JointLoc Y (α ⊕ β) ≃ α ⊕ β ⊕ Σ c : ιT, (Y (e c)).Loc :=
  (Equiv.sumAssoc α β _).trans (Equiv.sumCongr (Equiv.refl α)
    (Equiv.sumCongr (Equiv.refl β) (Equiv.sigmaCongrLeft (β := fun k => (Y k).Loc) e).symm))

end SingleShotSpace

namespace SingleShotCSS.CSSProtocol

open ConstantOverheadJointNoise FTQCLean.Tower SingleShotCirc SingleShotSpace HGPSSF

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-- **The locations of the noise model of the tower bound are the counted locations** of the
protocol: the joint locations of the `Nt + Ni` towers of the preparations `Pr.prep` (the ancilla
pairs of the gates, then the initial pairs) and of the engine and the read-out, as in
`TowerBound`, are the counted locations `Pr.Loc`, whose towers run in the order of the clock
(`finAddFlip`: the initial pairs first). -/
noncomputable def protocolLocEquiv :
    JointLoc (steaneTowers (fun k => (Pr.prep k).X) fun _ => Pr.level)
      (EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕
        RLoc (Fin B) (Qb κ ι) Pr.rounds) ≃ Pr.Loc :=
  jointLocEquiv _ finAddFlip _ _

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **A local stochastic law on the counted locations** is, read along `protocolLocEquiv`, a
local stochastic law of the same rate on the locations of the noise model of `TowerBound`. -/
theorem isLocalStochastic_protocolLoc {w : Finset Pr.Loc → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) :
    IsLocalStochastic (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ)) fun _ => p :=
  isLocalStochastic_equiv hw Pr.protocolLocEquiv.symm

end SingleShotCSS.CSSProtocol
