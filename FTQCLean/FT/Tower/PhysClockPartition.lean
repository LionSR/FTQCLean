/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysClockCells
import FTQCLean.FT.Tower.PhysEngineNames

/-!
# The partition of the counted cells of the engine

Gottesman (`arXiv:1310.2984v3`, line 95 of the source) works in the basic model in which the
gates of one time step act in parallel on disjoint qubits and a qubit that is not acted on waits,
the wait being a location. The clocks of the protocol (`SingleShotSpace.clockLayout`) count one
cell per data qubit and round step and one cell per syndrome ancilla and slot step (the engine
cells), and one read-out cell per data qubit and round boundary. This file sorts these counted
cells against the program `Spec.progJ` of the engine.

Every counted cell is exactly one of the following (`Spec.cell_trichotomy`).

* **An operation cell** (`Spec.OpCell`): the label of exactly one operation of `Spec.progJ`
  (`Spec.inl_mem_labsJ_iff`, `Spec.existsUnique_progJ_of_opCell`). These are the cells of live
  blocks, except the gate-step cells of the target block of a transversal `CNOT` and the cells of a
  data qubit at a step of its slot at which a check acts on it, and the read-outs that are
  performed.
* **A partner cell** (`Spec.PartnerCell`): not a label, and acted on by exactly one counted
  operation at its time step, a `CNOT` labelled by another cell
  (`Spec.existsUnique_progJ_of_partnerCell`): the gate-step cells of the target block of a
  transversal `CNOT` (of a gate or of a link), and the cells of a data qubit at a step of its slot
  at which a check acts on it.
* **An idle cell** (`Spec.IdleCell`): not a label, and no counted operation at its time step acts
  on its qubit (`Spec.not_mem_supp_of_idleCell`). These are all cells of a block in a round in
  which it is not live, and the read-outs that are not performed.

A cell is determined by its qubit and its time step (`Spec.cell_eq_of_cellQ_clockTime`).

## The read-out time step of a block waiting across a boundary

The read-out cells at the round boundary `b` (offset `0` of round `b`) of a block that holds a
code block across the boundary and is not measured there are idle cells
(`Spec.BoundaryWaitCell`, `Spec.idleCell_of_boundaryWaitCell`). They occur for every block that
is live in round `b - 1`, is neither measured nor given a new pair at the boundary `b`, with
`0 < b < T` (`Spec.boundaryWaitCell_iff`), and the qubit then holds one lifetime across that time
step: one name of the qubit is acted on by a counted operation at the gate step of round `b - 1`
(`s S₀ + 1` time steps before the read-out time step of the boundary) and by a counted operation
at the gate step of round `b` (the next time step), while no counted operation acts on the qubit
at the read-out time step itself (`Spec.exists_progJ_of_boundaryWaitCell`).

They are not rare: at every boundary inside a step of a gate other than the boundary of the
transversal measurements, every live block waits across it (`Spec.boundaryWaitCell_of_mul_add`),
the data block of every gate among them (`Spec.boundaryWaitCell_gate_data`). Only for the
receiving blocks at the boundary of an injection round is the read-out cell a mere over-count of
cells: for a well-formed schedule those blocks are not live before it.

At such a time step the program has no location on the qubit, so a fault counted at the cell has
no effect on the run. The source counts a wait as a location (Gottesman `arXiv:1310.2984v3`,
line 95), subject to the noise of every location; at these time steps the noise of the program is
weaker than the model of the source. This deviation is in the protocol's favour and is not
repaired here (`docs/paper-gaps/gottesman_unencoding.tex`).

The condition that no pair is injected at `b` is needed only for schedules that are not well
formed. In general a gate may receive its ancilla pair on a block that is still live: the engine
then prepares the block afresh by the encoding network of the pair, as the chain resets the
ancilla blocks of a gate (`SingleShotBlocks.TeleGate.stepMat`), without measuring the old code
block (a measurement boundary is the third round of a step, an injection its first), so the old
lifetime ends in round `b - 1` and nothing waits at the read-out time step. For a well-formed
schedule (`SingleShotBlocks.IsWellScheduled`, a conclusion of the headline) this never happens
(`Spec.liveN_pred_eq_false_of_bornAt`, `Spec.boundaryWaitCell_iff_of_isWellScheduled`).

## Main statements

* `SingleShotBlocks.Phys.Spec.cell_trichotomy`: every counted cell is exactly one of an
  operation cell, a partner cell and an idle cell.
* `SingleShotBlocks.Phys.Spec.inl_mem_labsJ_iff`: the operation cells are the counted labels of
  `Spec.progJ`.
* `SingleShotBlocks.Phys.Spec.existsUnique_progJ_of_partnerCell`,
  `SingleShotBlocks.Phys.Spec.not_mem_supp_of_idleCell`: the partner and the idle cells.
* `SingleShotBlocks.Phys.Spec.exists_progJ_of_boundaryWaitCell`: a qubit waiting across a
  boundary; `Spec.boundaryWaitCell_of_mul_add`, `Spec.boundaryWaitCell_gate_data`: such cells
  occur in every step of a gate.
* `SingleShotBlocks.Phys.Spec.liveN_pred_eq_false_of_bornAt`: for a well-formed schedule no pair
  is injected into a live block.
* `SingleShotCSS.CSSProtocol.menu_opCell_iff`, `SingleShotCSS.CSSProtocol.menu_partnerCell`,
  `SingleShotCSS.CSSProtocol.menu_idleCell`: the partition on the clock of a menu.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 95 (the basic model: gates
of one time step in parallel on disjoint qubits; a wait is a location) and Sections 5–7.
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotCirc
  SingleShotSpace

namespace CSSTower

variable {Q L : Type} [DecidableEq Q]

/-- **Every location of a program is a location of its unfolding**, on renamed qubits. -/
theorem exists_tagged_mem_unfoldFrom {P : List (L × Op Q)} {x : L × Op Q} (hx : x ∈ P)
    (cur : Q → Option L) : ∃ g : Q → Option L, (x.1, x.2.tagged g) ∈ unfoldFrom cur P := by
  induction P generalizing cur with
  | nil => simp at hx
  | cons y P ih =>
    rw [unfoldFrom_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨g, hg⟩ := ih hx (nextCur cur y.1 y.2)
      exact ⟨g, List.mem_cons_of_mem _ hg⟩

end CSSTower

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### The three kinds of cells -/

/-- **A cell hosting an operation**: a data cell of a live block, except the gate-step cell of the
target block of a transversal `CNOT` (`Spec.isTgt`) and the cell of a data qubit at a step `j` of
its slot at which a check acts on it (`CSSTower.ExtProg.Busy`); an ancilla cell of a live block;
a read-out at a boundary `b < T` of a block measured there (`Spec.ReadAt`) or of a block that
carries a code block across it (`Spec.WaitAt`, the boundary wait), or a final read-out of a block
live at the end (`Spec.EndLive`). -/
def OpCell : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T → Prop
  | .inl (t, i, .inl (q, J)) => E.live t i = true ∧
      ((J : ℕ) = E.s * E.S₀ → E.isTgt t i = false) ∧
      ∀ j : Fin E.S₀, (J : ℕ) = E.slot i * E.S₀ + j →
        ¬ Busy (cssH E.HX E.HZ) (cssτ E.τX E.τZ) j q
  | .inl (t, i, .inr _) => E.live t i = true
  | .inr (b, i, _) => ((b : ℕ) < T ∧ E.ReadAt b i) ∨ ((b : ℕ) < T ∧ E.WaitAt b i) ∨
      ((b : ℕ) = T ∧ E.EndLive i)

/-- **A partner cell**: the gate-step cell of a data qubit of the target block of a transversal
`CNOT` (the first ancilla block of a gate, the target block of a link), or the cell of a data
qubit of a live block at a step `j` of its slot at which a check acts on it. -/
def PartnerCell : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T → Prop
  | .inl (t, i, .inl (q, J)) => E.live t i = true ∧
      (((J : ℕ) = E.s * E.S₀ ∧ E.isTgt t i = true) ∨
        ∃ j : Fin E.S₀, (J : ℕ) = E.slot i * E.S₀ + j ∧
          Busy (cssH E.HX E.HZ) (cssτ E.τX E.τZ) j q)
  | _ => False

/-- **A cell without operation**: a cell of a block in a round in which it is not live, or a
read-out without operation (at a boundary `b < T` of a block neither measured there nor carrying
a code block across it, or at the end for a block not live at the end). -/
def IdleCell : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T → Prop
  | .inl (t, i, _) => E.live t i = false
  | .inr (b, i, _) => ((b : ℕ) < T → ¬ E.ReadAt b i) ∧ ((b : ℕ) < T → ¬ E.WaitAt b i) ∧
      ((b : ℕ) = T → ¬ E.EndLive i)

/-- **A read-out cell of a block waiting across a boundary**: the read-out of a data qubit of
block `i` at a boundary `0 < b < T` such that block `i` is live in round `b - 1` and in round
`b`, receives no new pair at `b`, and is not measured at `b`. The qubit holds a code block at that
time step, and the program has a noisy wait on it there, labelled by the cell (Gottesman
`arXiv:1310.2984v3`, line 95; `Spec.opCell_of_boundaryWaitCell`). The condition on new pairs
matters only for a schedule that is not well formed
(`Spec.boundaryWaitCell_iff_of_isWellScheduled`). -/
def BoundaryWaitCell : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T → Prop
  | .inr (b, i, _) => 0 < (b : ℕ) ∧ (b : ℕ) < T ∧ E.liveN (b - 1) i = true ∧
      E.liveN b i = true ∧ ¬ E.BornAt b i ∧ ¬ E.ReadAt b i
  | .inl _ => False

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **Every counted cell is exactly one of an operation cell, a partner cell and an idle
cell.** -/
theorem cell_trichotomy (c : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T) :
    (E.OpCell c ∧ ¬ E.PartnerCell c ∧ ¬ E.IdleCell c) ∨
      (¬ E.OpCell c ∧ E.PartnerCell c ∧ ¬ E.IdleCell c) ∨
      (¬ E.OpCell c ∧ ¬ E.PartnerCell c ∧ E.IdleCell c) := by
  rcases c with ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩ | ⟨b, i, q⟩
  · simp only [OpCell, PartnerCell, IdleCell]
    cases E.live t i
    · simp
    · by_cases hb : ∃ j : Fin E.S₀, (J : ℕ) = E.slot i * E.S₀ + j ∧
          Busy (cssH E.HX E.HZ) (cssτ E.τX E.τZ) j q
      · obtain ⟨j, hj, hbj⟩ := hb
        exact Or.inr (Or.inl ⟨fun h => h.2.2 j hj hbj, ⟨rfl, Or.inr ⟨j, hj, hbj⟩⟩, by simp⟩)
      · have hb' : ∀ j : Fin E.S₀, (J : ℕ) = E.slot i * E.S₀ + j →
            ¬ Busy (cssH E.HX E.HZ) (cssτ E.τX E.τZ) j q := fun j hj hbj => hb ⟨j, hj, hbj⟩
        by_cases hJ : (J : ℕ) = E.s * E.S₀ ∧ E.isTgt t i = true
        · exact Or.inr (Or.inl ⟨fun h => by simp [h.2.1 hJ.1] at hJ, ⟨rfl, Or.inl hJ⟩,
            by simp⟩)
        · refine Or.inl ⟨⟨rfl, fun h => by simpa [h] using hJ, hb'⟩, ?_, by simp⟩
          rintro ⟨-, h | h⟩
          exacts [hJ h, hb h]
  · simp only [OpCell, PartnerCell, IdleCell]
    cases E.live t i <;> simp
  · simp only [OpCell, PartnerCell, IdleCell]
    by_cases hA : ((b : ℕ) < T ∧ E.ReadAt b i) ∨ ((b : ℕ) < T ∧ E.WaitAt b i) ∨
        ((b : ℕ) = T ∧ E.EndLive i)
    · refine Or.inl ⟨hA, not_false, fun hI => ?_⟩
      rcases hA with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [hI.1 h₁ h₂, hI.2.1 h₁ h₂, hI.2.2 h₁ h₂]
    · exact Or.inr (Or.inr ⟨hA, not_false, fun h₁ h₂ => hA (Or.inl ⟨h₁, h₂⟩),
        fun h₁ h₂ => hA (Or.inr (Or.inl ⟨h₁, h₂⟩)), fun h₁ h₂ => hA (Or.inr (Or.inr ⟨h₁, h₂⟩))⟩)

/-! ### Locations of the program -/

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The locations of a round are locations of the program. -/
theorem mem_prog_of_mem_roundProg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.roundProg t) : x ∈ E.prog :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨t, List.mem_range.2 t.isLt, by rw [dite_eq_left t.isLt]; exact hx⟩))

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The transversal `CNOT` of gate `k` on qubit `q`, labelled by the gate-step cell of its data
block. -/
theorem exists_cnot_mem_prog {t : Fin T} {k : Fin Nt} (hk : E.CnotAt t k) (q : Q) :
    ∃ h, (E.cellD t (E.chain.gate k).data q E.gateJ,
      Op.cnot (.inl ((E.chain.gate k).data, q) : Qubit B T Q CX CZ)
        (.inl ((E.chain.gate k).anc₁, q)) h) ∈ E.prog := by
  refine ⟨fun h => (E.chain.gate k).data_ne_anc₁ (Prod.mk.inj (Sum.inl.inj h)).1,
    E.mem_prog_of_mem_roundProg (t := t) ?_⟩
  simp only [roundProg, List.mem_append]
  refine Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨k, List.mem_finRange k, ?_⟩))))
  rw [ite_eq_left hk]
  exact List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The transversal `CNOT` of the link `e` on qubit `q`, labelled by the gate-step cell of its
control block. -/
theorem exists_link_mem_prog {t : Fin T} {k : Fin Nt} {e : Fin B × Fin B} (he : E.LinkAt t k e)
    (q : Q) :
    ∃ h, (E.cellD t e.1 q E.gateJ,
      Op.cnot (.inl (e.1, q) : Qubit B T Q CX CZ) (.inl (e.2, q)) h) ∈ E.prog := by
  refine ⟨fun h => E.chain.link_ne k e he.2.1 (Prod.mk.inj (Sum.inl.inj h)).1,
    E.mem_prog_of_mem_roundProg (t := t) ?_⟩
  simp only [roundProg, List.mem_append]
  refine Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨k, List.mem_finRange k,
    List.mem_flatMap.2 ⟨e, mem_toList.2 (mem_univ e), ?_⟩⟩)))
  rw [dite_eq_left he]
  exact List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The wait of the gate step on a data qubit of a live block outside the transversal
`CNOT`s. -/
theorem gwait_mem_prog {t : Fin T} {i : Fin B} (hi : E.live t i = true) (hc : ¬ E.InCnot t i)
    (hl : ¬ E.InLink t i) (q : Q) :
    (E.cellD t i q E.gateJ, Op.wait (.inl (i, q) : Qubit B T Q CX CZ)) ∈ E.prog := by
  refine E.mem_prog_of_mem_roundProg (t := t) ?_
  simp only [roundProg, List.mem_append]
  refine Or.inl (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  rw [ite_eq_left ⟨hi, hc, hl⟩]
  exact List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The boundary wait on a data qubit of a block that carries a code block across the boundary
`b < T`, labelled by the read-out location of the qubit at `b`. -/
theorem bwait_mem_prog {b : ℕ} (hbT : b < T) {i : Fin B} (hw : E.WaitAt b i) (q : Q) :
    (E.lR (Fin.castSucc ⟨b, hbT⟩) i q, Op.wait (.inl (i, q) : Qubit B T Q CX CZ)) ∈ E.prog := by
  refine E.mem_prog_of_mem_roundProg (t := ⟨b, hbT⟩) ?_
  simp only [roundProg, readSeg, List.mem_append]
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))))))
  rw [ite_eq_left hw]
  exact List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The extraction of a live block is part of the program. -/
theorem mem_prog_of_mem_extBlk {t : Fin T} {i : Fin B} (hi : E.live t i = true)
    {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.extBlk t i) : x ∈ E.prog := by
  refine E.mem_prog_of_mem_roundProg (t := t) ?_
  simp only [roundProg, List.mem_append]
  refine Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩)
  rw [ite_eq_left hi]
  exact hx

omit [DecidableEq CX] [DecidableEq CZ] in
/-- A step of the slot of block `i` is part of its extraction. -/
theorem mem_extBlk_of_mem_layer {t : Fin T} {i : Fin B} {j : Fin E.S₀}
    {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ layer (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i) (slotQubits t i) j) :
    x ∈ E.extBlk t i :=
  List.mem_append_left _ (List.mem_append_right _
    (mem_progUpTo_of_mem_layer j.isLt hx))

/-- **A counted location of the program lifts to `Spec.progJ`**, with the same label, on the names
of its qubits. -/
theorem exists_tagged_mem_progJ {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.prog)
    (hc : E.Counted x.1) : ∃ g, (x.1, x.2.tagged g) ∈ E.progJ := by
  obtain ⟨g, hg⟩ := exists_tagged_mem_unfoldFrom hx (fun _ => none)
  obtain ⟨c, hc⟩ := hc
  refine ⟨g, List.mem_filter.2 ⟨hg, ?_⟩⟩
  simp [hc, isPair]

/-! ### The operation cells -/

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The label of a counted location is an operation cell**, and the location acts on the qubit
of its cell only, or it is a `CNOT` acting on the qubit of its cell and on the qubit of a partner
cell at the same time step of the clock. -/
theorem opCell_of_mem_prog {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.prog)
    {c : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T} (hc : x.1 = .inl c) :
    E.OpCell c ∧ (x.2.supp = [E.cellQ c] ∨ ∃ c', E.PartnerCell c' ∧
      x.2.supp = [E.cellQ c, E.cellQ c'] ∧
      ∀ P₀, E.clockTime P₀ (.inl c') = E.clockTime P₀ (.inl c)) := by
  have hgate : ((E.gateJ : Fin (E.s * E.S₀ + 1)) : ℕ) = E.s * E.S₀ := rfl
  have hprog : E.prog = E.initSeg ++ (E.roundsUpTo T ++ E.finalSeg) := List.append_assoc _ _ _
  rw [hprog, List.mem_append, List.mem_append] at hx
  rcases hx with hx | hx | hx
  · obtain ⟨iq, -, rfl⟩ := List.mem_map.1 hx
    cases hc
  · obtain ⟨t, -, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx with ht
    · simp only [roundProg, List.mem_append] at hx
      rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
      · obtain ⟨i, q, ⟨hr, rfl⟩ | ⟨hr, rfl⟩⟩ := E.mem_readSeg hx
        · obtain rfl := Sum.inl_injective hc
          exact ⟨Or.inl ⟨ht, hr⟩, Or.inl rfl⟩
        · obtain rfl := Sum.inl_injective hc
          exact ⟨Or.inr (Or.inl ⟨ht, hr⟩), Or.inl rfl⟩
      · have hp := isPair_of_mem_injSeg hx
        rw [hc] at hp
        cases hp
      · obtain ⟨k, q, hk, hl, hs⟩ := E.eq_of_mem_cnotSeg hx
        rw [hl] at hc
        obtain rfl := Sum.inl_injective hc
        refine ⟨⟨hk.2.1, fun _ => decide_eq_false ?_, fun j hj => ?_⟩,
          Or.inr ⟨.inl (⟨t, ht⟩, (E.chain.gate k).anc₁, .inl (q, E.gateJ)),
            ⟨hk.2.2, Or.inl ⟨hgate, decide_eq_true (Or.inl ⟨k, hk, rfl⟩)⟩⟩, hs, fun _ => rfl⟩⟩
        · rintro (⟨k', hk', h⟩ | ⟨k', e, he, -⟩)
          · rw [E.cnotAt_unique hk' hk] at h
            exact (E.chain.gate k).data_ne_anc₁ h.symm
          · exact E.not_linkAt_of_cnotAt hk he
        · have := slot_mul_add_lt (E.slot (E.chain.gate k).data).isLt j.isLt
          omega
      · obtain ⟨k, e, q, he, hl, hs⟩ := E.eq_of_mem_linkSeg hx
        rw [hl] at hc
        obtain rfl := Sum.inl_injective hc
        refine ⟨⟨he.2.2.1, fun _ => decide_eq_false ?_, fun j hj => ?_⟩,
          Or.inr ⟨.inl (⟨t, ht⟩, e.2, .inl (q, E.gateJ)),
            ⟨he.2.2.2, Or.inl ⟨hgate, decide_eq_true (Or.inr ⟨k, e, he, rfl⟩)⟩⟩, hs,
            fun _ => rfl⟩⟩
        · rintro (⟨k', hk', -⟩ | ⟨k', e', he', h⟩)
          · exact E.not_linkAt_of_cnotAt hk' he
          · rw [(E.linkAt_unique he' he).2] at h
            exact E.chain.link_ne k e he.2.1 h.symm
        · have := slot_mul_add_lt (E.slot e.1).isLt j.isLt
          omega
      · simp only [gwaitSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
        obtain ⟨i, hx⟩ := hx
        split_ifs at hx with hw
        · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
          obtain rfl := Sum.inl_injective hc
          refine ⟨⟨hw.1, fun _ => E.isTgt_eq_false hw.2.1 hw.2.2, fun j hj => ?_⟩, Or.inl rfl⟩
          have := slot_mul_add_lt (E.slot i).isLt j.isLt
          omega
        · simp at hx
      · obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
        split_ifs at hx with hi
        · have hsl : ((E.slot i : ℕ) + 1) * E.S₀ = E.slot i * E.S₀ + E.S₀ := add_one_mul _ _
          rw [extBlk, List.mem_append, List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · obtain ⟨J, hJ, hx⟩ := List.mem_flatMap.1 hx
            obtain ⟨q, hJ', rfl⟩ := E.eq_of_mem_idleStep hx
            obtain rfl := Sum.inl_injective hc
            rw [List.mem_range] at hJ
            refine ⟨⟨hi, fun h => by simp only at h; omega, fun j hj => ?_⟩, Or.inl rfl⟩
            simp only at hj
            omega
          · obtain ⟨j, -, hj⟩ := mem_progUpTo _ _ _ _ hx
            rcases mem_layer _ _ _ _ hj with
              ⟨a, q, ha, hτ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨q, hq, rfl⟩
            · obtain rfl := Sum.inl_injective hc
              exact ⟨hi, Or.inr ⟨.inl (⟨t, ht⟩, i, .inl (q, ⟨E.slot i * E.S₀ + j,
                Nat.lt_succ_of_lt (slot_mul_add_lt (E.slot i).isLt j.isLt)⟩)),
                ⟨hi, Or.inr ⟨j, rfl, a, ha, hτ⟩⟩, rfl, fun P₀ =>
                (E.clockTime_slotLab P₀ ⟨t, ht⟩ i (.dat q j)).trans
                  (E.clockTime_slotLab P₀ ⟨t, ht⟩ i (.anc a j)).symm⟩⟩
            · obtain rfl := Sum.inl_injective hc
              exact ⟨hi, Or.inl (supp_ancOp _ _ _)⟩
            · obtain rfl := Sum.inl_injective hc
              refine ⟨⟨hi, fun h => ?_, fun j' hj' => ?_⟩, Or.inl rfl⟩
              · have := slot_mul_add_lt (E.slot i).isLt j.isLt
                simp only at h
                omega
              · obtain rfl : j = j' := Fin.ext (by simp only at hj'; omega)
                exact hq
          · obtain ⟨J, -, hx⟩ := List.mem_flatMap.1 hx
            obtain ⟨q, hJ', rfl⟩ := E.eq_of_mem_idleStep hx
            obtain rfl := Sum.inl_injective hc
            refine ⟨⟨hi, fun h => by simp only at h; omega, fun j hj => ?_⟩, Or.inl rfl⟩
            simp only at hj
            omega
        · simp at hx
    · simp at hx
  · obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx with hend
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      obtain rfl := Sum.inl_injective hc
      exact ⟨Or.inr (Or.inr ⟨rfl, hend⟩), Or.inl rfl⟩
    · simp at hx

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **Every operation cell labels a location of the program.** -/
theorem exists_mem_prog_of_opCell {c : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T}
    (h : E.OpCell c) : ∃ x ∈ E.prog, x.1 = .inl c := by
  rcases c with ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩ | ⟨b, i, q⟩
  · obtain ⟨hi, htg, hbusy⟩ := h
    by_cases hJ : (J : ℕ) = E.s * E.S₀
    · obtain rfl : J = E.gateJ := Fin.ext hJ
      have htg := htg hJ
      by_cases hc : E.InCnot t i
      · obtain ⟨k, hk, hd | ha⟩ := hc
        · subst hd
          obtain ⟨_, hm⟩ := E.exists_cnot_mem_prog hk q
          exact ⟨_, hm, rfl⟩
        · have h' : E.isTgt t i = true := decide_eq_true (Or.inl ⟨k, hk, ha⟩)
          rw [htg] at h'
          cases h'
      by_cases hl : E.InLink t i
      · obtain ⟨k, e, he, h1 | h2⟩ := hl
        · subst h1
          obtain ⟨_, hm⟩ := E.exists_link_mem_prog he q
          exact ⟨_, hm, rfl⟩
        · have h' : E.isTgt t i = true := decide_eq_true (Or.inr ⟨k, e, he, h2⟩)
          rw [htg] at h'
          cases h'
      exact ⟨_, E.gwait_mem_prog hi hc hl q, rfl⟩
    · have hJs : (J : ℕ) < E.s * E.S₀ := by omega
      have hsl : ((E.slot i : ℕ) + 1) * E.S₀ = E.slot i * E.S₀ + E.S₀ := add_one_mul _ _
      have hsl' : ((E.slot i : ℕ) + 1) * E.S₀ ≤ E.s * E.S₀ :=
        Nat.mul_le_mul_right _ (E.slot i).isLt
      refine ⟨(E.cellD t i q J, Op.wait (.inl (i, q))), ?_, rfl⟩
      by_cases h₁ : (J : ℕ) < E.slot i * E.S₀
      · refine E.mem_prog_of_mem_extBlk hi (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨J, List.mem_range.2 h₁, ?_⟩)))
        rw [idleStep, dite_eq_left hJs]
        exact List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩
      by_cases h₂ : ((E.slot i : ℕ) + 1) * E.S₀ ≤ J
      · obtain ⟨J', hJ'⟩ : ∃ J', (J : ℕ) = ((E.slot i : ℕ) + 1) * E.S₀ + J' :=
          ⟨J - ((E.slot i : ℕ) + 1) * E.S₀, by omega⟩
        have hJ's : ((E.slot i : ℕ) + 1) * E.S₀ + J' < E.s * E.S₀ := by omega
        refine E.mem_prog_of_mem_extBlk hi (List.mem_append_right _
          (List.mem_flatMap.2 ⟨J', List.mem_range.2 (by omega), ?_⟩))
        rw [idleStep, dite_eq_left hJ's]
        have hF : (⟨((E.slot i : ℕ) + 1) * E.S₀ + J', by omega⟩ : Fin (E.s * E.S₀ + 1)) = J :=
          Fin.ext hJ'.symm
        rw [← hF]
        exact List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩
      · obtain ⟨j, hj⟩ : ∃ j : Fin E.S₀, (J : ℕ) = E.slot i * E.S₀ + j :=
          ⟨⟨J - E.slot i * E.S₀, by omega⟩, by simp only; omega⟩
        have hm := mem_layer_dat (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i)
          (slotQubits t i) (hbusy j hj)
        have hF : (⟨E.slot i * E.S₀ + j, Nat.lt_succ_of_lt
            (slot_mul_add_lt (E.slot i).isLt j.isLt)⟩ : Fin (E.s * E.S₀ + 1)) = J :=
          Fin.ext hj.symm
        rw [← hF]
        exact E.mem_prog_of_mem_extBlk hi (E.mem_extBlk_of_mem_layer hm)
  · by_cases hb : AncBusy (cssH E.HX E.HZ) (cssτ E.τX E.τZ) j a
    · obtain ⟨q, ha, hτ⟩ := hb
      exact ⟨_, E.mem_prog_of_mem_extBlk h (E.mem_extBlk_of_mem_layer
        (mem_layer_cnot _ _ (E.slotLab t i) (slotQubits t i) ha hτ)), rfl⟩
    · exact ⟨_, E.mem_prog_of_mem_extBlk h (E.mem_extBlk_of_mem_layer
        (mem_layer_anc _ _ (E.slotLab t i) (slotQubits t i) hb)), rfl⟩
  · rcases h with ⟨hbT, hr⟩ | ⟨hbT, hw⟩ | ⟨hbT, hend⟩
    · refine ⟨(E.lR (Fin.castSucc ⟨b, hbT⟩) i q, .meas (.inl (i, q))), ?_, rfl⟩
      refine E.mem_prog_of_mem_roundProg (t := ⟨b, hbT⟩) ?_
      simp only [roundProg, readSeg, List.mem_append]
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))))))
      rw [ite_eq_left hr]
      exact List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩
    · exact ⟨_, E.bwait_mem_prog hbT hw q, rfl⟩
    · obtain rfl : b = Fin.last T := Fin.ext hbT
      refine ⟨(E.lR (Fin.last T) i q, .meas (.inl (i, q))), List.mem_append_right _
        (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩), rfl⟩
      rw [ite_eq_left hend]
      exact List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩

/-- **The operation cells are the counted labels of `Spec.progJ`**: a counted cell is the label of
an operation of the engine exactly when it is an operation cell. -/
theorem inl_mem_labsJ_iff (c : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T) :
    (.inl c : E.Lab) ∈ E.labsJ ↔ E.OpCell c := by
  constructor
  · intro h
    obtain ⟨y, hy, hyc⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    obtain ⟨x₀, hx₀, g, rfl⟩ := mem_unfoldL (List.mem_filter.1 hy).1
    exact (E.opCell_of_mem_prog hx₀ hyc).1
  · intro h
    obtain ⟨x₀, hx₀, hc⟩ := E.exists_mem_prog_of_opCell h
    obtain ⟨g, hg⟩ := E.exists_tagged_mem_progJ hx₀ ⟨c, hc⟩
    exact hc ▸ E.mem_labsJ hg

/-- **An operation cell labels exactly one operation of `Spec.progJ`.** -/
theorem existsUnique_progJ_of_opCell
    {c : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T} (h : E.OpCell c) :
    ∃! x, x ∈ E.progJ ∧ x.1 = .inl c := by
  obtain ⟨y, hy, hyc⟩ := List.mem_map.1 (List.mem_toFinset.1 ((E.inl_mem_labsJ_iff c).2 h))
  exact ⟨y, ⟨hy, hyc⟩, fun x hx =>
    List.inj_on_of_nodup_map E.nodup_progJ hx.1 hy (hx.2.trans hyc.symm)⟩

/-! ### A cell is determined by its qubit and its time step -/

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **A counted cell is determined by its qubit and its time step on the clock.** -/
theorem cell_eq_of_cellQ_clockTime (P₀ : ℕ)
    {c c' : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T}
    (hq : E.cellQ c = E.cellQ c') (ht : E.clockTime P₀ (.inl c) = E.clockTime P₀ (.inl c')) :
    c = c' := by
  have key : ∀ {a a' o o' : ℕ}, o < E.s * E.S₀ + 2 → o' < E.s * E.S₀ + 2 →
      a * (E.s * E.S₀ + 2) + o = a' * (E.s * E.S₀ + 2) + o' → a = a' ∧ o = o' := by
    intro a a' o o' ho ho' h
    have h₁ := (Nat.div_mod_unique (a := a * (E.s * E.S₀ + 2) + o) (d := a) (c := o)
      (by omega)).2 ⟨by ring, ho⟩
    have h₂ := (Nat.div_mod_unique (a := a * (E.s * E.S₀ + 2) + o) (d := a') (c := o')
      (by omega)).2 ⟨by rw [h]; ring, ho'⟩
    exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩
  have hoff : ∀ J : Fin (E.s * E.S₀ + 1), 1 ≤ dataOffset (E.s * E.S₀) J := fun J => by
    unfold dataOffset
    split_ifs <;> omega
  rcases c with ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩ | ⟨b, i, q⟩ <;>
    rcases c' with ⟨t', i', ⟨q', J'⟩ | ⟨a', j'⟩⟩ | ⟨b', i', q'⟩ <;>
    simp only [cellQ, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hq <;>
    simp only [clockTime] at ht
  · obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨h₁, h₂⟩ := key (dataOffset_lt _ J) (dataOffset_lt _ J') ht
    obtain rfl : t = t' := Fin.ext (by omega)
    rw [dataOffset_injective _ h₂]
  · obtain ⟨rfl, rfl⟩ := hq
    have := (key (o' := 0) (dataOffset_lt _ J) (by omega) (by rw [ht, add_zero])).2
    have := hoff J
    omega
  · obtain ⟨rfl, rfl, rfl⟩ := hq
    have := slot_mul_add_lt (E.slot i).isLt j.isLt
    have := slot_mul_add_lt (E.slot i).isLt j'.isLt
    obtain rfl : j = j' := Fin.ext (by omega)
    rfl
  · obtain ⟨rfl, rfl⟩ := hq
    have := (key (o := 0) (by omega) (dataOffset_lt _ J') (by rw [← ht, add_zero])).2
    have := hoff J'
    omega
  · obtain ⟨rfl, rfl⟩ := hq
    obtain rfl : b = b' := Fin.ext (by
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < E.s * E.S₀ + 2) ht
      omega)
    rfl

/-! ### The partner cells and the idle cells -/

/-- **A partner cell is acted on by exactly one counted operation at its time step**: by a `CNOT`
of `Spec.progJ` labelled by another cell at the same time step of the clock (the gate-step cell of
the control block of a transversal `CNOT`, or the ancilla cell of the check acting on the data
qubit at that step of the slot); every counted operation of `Spec.progJ` at that time step acting
on the qubit of the cell is that `CNOT`. A partner cell is not itself a label
(`Spec.cell_trichotomy`, `Spec.inl_mem_labsJ_iff`). -/
theorem existsUnique_progJ_of_partnerCell (P₀ : ℕ)
    {c : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T} (h : E.PartnerCell c) :
    ∃ x ∈ E.progJ, (∃ c₀, x.1 = .inl c₀ ∧ c₀ ≠ c ∧
        E.clockTime P₀ (.inl c₀) = E.clockTime P₀ (.inl c)) ∧
      (∃ a b hab, x.2 = Op.cnot a b hab) ∧ (∃ n ∈ x.2.supp, n.1 = E.cellQ c) ∧
      ∀ y ∈ E.progJ, E.Counted y.1 → E.clockTime P₀ y.1 = E.clockTime P₀ (.inl c) →
        (∃ n ∈ y.2.supp, n.1 = E.cellQ c) → y = x := by
  suffices hex : ∃ x₀ ∈ E.prog, (∃ c₀, x₀.1 = .inl c₀ ∧ c₀ ≠ c ∧
      E.clockTime P₀ (.inl c₀) = E.clockTime P₀ (.inl c)) ∧
      (∃ a b hab, x₀.2 = Op.cnot a b hab) ∧ E.cellQ c ∈ x₀.2.supp by
    obtain ⟨x₀, hx₀, ⟨c₀, hc₀, hne, ht⟩, ⟨a, b, hab, hop⟩, hq⟩ := hex
    obtain ⟨g, hg⟩ := E.exists_tagged_mem_progJ hx₀ ⟨c₀, hc₀⟩
    have hmem : (E.cellQ c, g (E.cellQ c)) ∈ (x₀.2.tagged g).supp := by
      rw [Op.supp_tagged]
      exact List.mem_map_of_mem hq
    refine ⟨_, hg, ⟨c₀, hc₀, hne, ht⟩, ⟨_, _, _, by rw [hop]; rfl⟩, ⟨_, hmem, rfl⟩, ?_⟩
    rintro y hy cy hty ⟨n, hn, hn'⟩
    by_contra hne'
    refine E.disjoint_fst_of_clockTime_eq_of_counted hy hg hne' cy ⟨c₀, hc₀⟩
      (hty.trans (by rw [hc₀] at ⊢; exact ht.symm)) (List.mem_map_of_mem hn) ?_
    rw [hn']
    exact List.mem_map_of_mem (f := Prod.fst) hmem
  rcases c with ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩ | ⟨b, i, q⟩
  · obtain ⟨hl, ⟨hJ, htg⟩ | ⟨j, hj, a, ha, hτ⟩⟩ := h
    · obtain rfl : J = E.gateJ := Fin.ext hJ
      rcases of_decide_eq_true htg with ⟨k, hk, rfl⟩ | ⟨k, e, he, rfl⟩
      · obtain ⟨hab, hm⟩ := E.exists_cnot_mem_prog hk q
        refine ⟨_, hm, ⟨_, rfl, fun h => ?_, rfl⟩, ⟨_, _, hab, rfl⟩, by simp [Op.supp, cellQ]⟩
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        exact (E.chain.gate k).data_ne_anc₁ h.2.1
      · obtain ⟨hab, hm⟩ := E.exists_link_mem_prog he q
        refine ⟨_, hm, ⟨_, rfl, fun h => ?_, rfl⟩, ⟨_, _, hab, rfl⟩, by simp [Op.supp, cellQ]⟩
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        exact E.chain.link_ne k e he.2.1 h.2.1
    · have hm := mem_layer_cnot (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i)
        (slotQubits t i) ha hτ
      have hJs : (J : ℕ) < E.s * E.S₀ := hj ▸ slot_mul_add_lt (E.slot i).isLt j.isLt
      refine ⟨_, E.mem_prog_of_mem_extBlk hl (E.mem_extBlk_of_mem_layer hm),
        ⟨.inl (t, i, .inr (a, j)), rfl, by simp, ?_⟩, ⟨_, _, _, rfl⟩,
        by simp [Op.supp, slotQubits, cellQ]⟩
      refine (E.clockTime_slotLab P₀ t i (.anc a j)).trans
        (Eq.trans ?_ (E.clockTime_cellD_of_lt P₀ t i q J hJs).symm)
      simp only [ExtProg.Lab.step]
      omega
  · exact absurd h id
  · exact absurd h id

/-- **No counted operation acts on the qubit of an idle cell at its time step.** -/
theorem not_mem_supp_of_idleCell (P₀ : ℕ)
    {c : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T} (h : E.IdleCell c)
    {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ) (cx : E.Counted x.1)
    (ht : E.clockTime P₀ x.1 = E.clockTime P₀ (.inl c)) : ∀ n ∈ x.2.supp, n.1 ≠ E.cellQ c := by
  obtain ⟨c₀, hc₀⟩ := cx
  obtain ⟨x₀, hx₀, g, rfl⟩ := mem_unfoldL (List.mem_filter.1 hx).1
  intro n hn he
  rw [Op.supp_tagged, List.mem_map] at hn
  obtain ⟨r, hr, rfl⟩ := hn
  simp only at he hc₀ ht
  rw [hc₀] at ht
  have hex := E.cell_trichotomy c
  obtain ⟨hop, hs⟩ := E.opCell_of_mem_prog hx₀ hc₀
  rcases hs with hs | ⟨c', hp, hs, ht'⟩
  · rw [hs, List.mem_singleton] at hr
    obtain rfl := E.cell_eq_of_cellQ_clockTime P₀ (hr.symm.trans he) ht
    tauto
  · rw [hs, List.mem_pair] at hr
    rcases hr with hr | hr
    · obtain rfl := E.cell_eq_of_cellQ_clockTime P₀ (hr.symm.trans he) ht
      tauto
    · obtain rfl := E.cell_eq_of_cellQ_clockTime P₀ (hr.symm.trans he) ((ht' P₀).trans ht)
      tauto

/-! ### Read-out cells of a block waiting across a boundary -/

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The read-out cells of the blocks waiting across a boundary**: the read-out of a data qubit
of block `i` at the boundary `b` is such a cell exactly when `0 < b < T`, block `i` is live in
round `b - 1`, and it is neither measured transversally (`Spec.KillAt`) nor given a new pair
(`Spec.BornAt`) at `b`. -/
theorem boundaryWaitCell_iff (b : Fin (T + 1)) (i : Fin B) (q : Q) :
    E.BoundaryWaitCell (.inr (b, i, q)) ↔ 0 < (b : ℕ) ∧ (b : ℕ) < T ∧
      E.liveN (b - 1) i = true ∧ ¬ E.KillAt b i ∧ ¬ E.BornAt b i := by
  obtain ⟨m, hm⟩ | hb0 : (∃ m, (b : ℕ) = m + 1) ∨ (b : ℕ) = 0 := by
    rcases Nat.eq_zero_or_pos (b : ℕ) with h | h
    · exact Or.inr h
    · exact Or.inl ⟨b - 1, by omega⟩
  · simp only [BoundaryWaitCell, hm, Nat.add_sub_cancel, liveN, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨h0, hT, hl, hl' | ⟨-, hk⟩, hborn, -⟩
      · exact absurd hl' hborn
      · exact ⟨h0, hT, hl, hk, hborn⟩
    · rintro ⟨h0, hT, hl, hk, hborn⟩
      exact ⟨h0, hT, hl, Or.inr ⟨hl, hk⟩, hborn, fun ⟨k, _, hk', hi⟩ => hk ⟨k, hk', hi⟩⟩
  · simp [BoundaryWaitCell, hb0]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **A read-out cell of a block waiting across a boundary is an operation cell**: it labels the
boundary wait on its qubit (`Spec.WaitAt`, `Spec.bwSeg`; Gottesman `arXiv:1310.2984v3`, line 95:
every qubit is in some location at every time step). -/
theorem opCell_of_boundaryWaitCell
    {c : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T} (h : E.BoundaryWaitCell c) :
    E.OpCell c := by
  rcases c with ⟨t, i, _⟩ | ⟨b, i, q⟩
  · exact absurd h id
  · obtain ⟨h0, hbT, hl, hk, hborn⟩ := (E.boundaryWaitCell_iff b i q).1 h
    exact Or.inr (Or.inl ⟨hbT, h0, hl, hk, hborn⟩)

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **For a well-formed schedule no pair is injected into a live block**: if the schedule of the
gates is well formed (`SingleShotBlocks.IsWellScheduled`: the two ancilla blocks of every gate
are free when the gate starts), a block that receives a pair at a round `b > 0` is not live in
round `b - 1`. For an initial pair this holds for every run, the initial blocks being distinct
and injected before the first gate (`Spec.liveN_init_eq_false`); for the ancilla pair of a gate
it is the freeness of the ancilla blocks (`Spec.liveN_mul_add_iff`). The protocols of the
headline are well scheduled (`SingleShotBlocks.IsWellScheduled` is among the conclusions of
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale`), and the gates of
`CSSProtocol.physSpec` are the gates `tele` of the protocol. -/
theorem liveN_pred_eq_false_of_bornAt
    (hw : IsWellScheduled E.chain.gate E.chain.link E.init₁ E.init₂) {b : ℕ} {i : Fin B}
    (hb : E.BornAt b i) (h0 : 0 < b) : E.liveN (b - 1) i = false := by
  have h10 : (1 : F2) ≠ 0 := by decide
  rcases (E.bornAt_iff b i).1 hb with ⟨j, hj, hi⟩ | ⟨k, hk, hi⟩
  · exact E.liveN_init_eq_false hi (by omega)
  have hfree : schedOcc E.chain.gate E.init₁ E.init₂ k i = 0 := by
    rcases hi with rfl | rfl
    exacts [(hw.2.1 k).2.1, (hw.2.1 k).2.2]
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hk0
  · rw [hk0, mul_zero, add_zero] at hk
    have hs : b - 1 < E.chain.start := by omega
    rw [← Bool.not_eq_true, E.liveN_lt_start_iff hs]
    rintro ⟨j, hj', -⟩
    have hex : ∃ j, E.init₁ j = i ∨ E.init₂ j = i := ⟨j, hj'⟩
    rw [hk0] at hfree
    simp [schedOcc, hex] at hfree
  obtain ⟨k', hk'⟩ : ∃ k', (k : ℕ) = k' + 1 := ⟨k - 1, by omega⟩
  have hk'' : k' < Nt := by omega
  have hp := E.chain.four_le_period
  have hm : E.chain.period * (k : ℕ) = E.chain.period * k' + E.chain.period := by
    rw [hk', Nat.mul_succ]
  have hb' : b - 1 = E.chain.start + E.chain.period * k' + (E.chain.period - 1) := by omega
  rw [← Bool.not_eq_true, hb', E.liveN_mul_add_iff k' hk'' _ (by omega)]
  rw [hk', schedOcc_succ _ _ _ hk''] at hfree
  rintro ⟨h1, h2⟩
  split_ifs at hfree with ha hd
  · exact h10 hfree
  · exact h2 ⟨by omega, hd⟩
  · rcases h1 with h1 | h1 | h1
    · exact h10 (h1.symm.trans hfree)
    · exact hd (Or.inr h1)
    · exact ha h1

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The read-out cells of the blocks waiting across a boundary, for a well-formed schedule**:
the read-out of a data qubit of block `i` at the boundary `b` is such a cell exactly when
`0 < b < T`, block `i` is live in round `b - 1`, and it is not measured transversally at `b`
(`Spec.KillAt`); that no pair is injected into it at `b` follows
(`Spec.liveN_pred_eq_false_of_bornAt`). -/
theorem boundaryWaitCell_iff_of_isWellScheduled
    (hw : IsWellScheduled E.chain.gate E.chain.link E.init₁ E.init₂) (b : Fin (T + 1))
    (i : Fin B) (q : Q) :
    E.BoundaryWaitCell (.inr (b, i, q)) ↔
      0 < (b : ℕ) ∧ (b : ℕ) < T ∧ E.liveN (b - 1) i = true ∧ ¬ E.KillAt b i := by
  rw [boundaryWaitCell_iff]
  constructor
  · exact fun ⟨h0, hT, hl, hk, _⟩ => ⟨h0, hT, hl, hk⟩
  · refine fun ⟨h0, hT, hl, hk⟩ => ⟨h0, hT, hl, hk, fun hb => ?_⟩
    rw [E.liveN_pred_eq_false_of_bornAt hw hb h0] at hl
    cases hl

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **Boundary waits occur inside every step of a gate**: at a round boundary
`b = start + period k + r` inside step `k` (`0 < r < period`) other than the boundary `r = 2` of
the transversal measurements, the read-out cell of every data qubit of every block live in round
`b - 1` is the read-out cell of a block waiting across the boundary. No pair is injected and no
block is measured there (`Spec.not_bornAt_mul_add`, `Spec.killAt_mul_add_iff`). -/
theorem boundaryWaitCell_of_mul_add {k : Fin Nt} {r : ℕ} (hr0 : 0 < r) (hr : r < E.chain.period)
    (hr2 : r ≠ 2) (b : Fin (T + 1)) (hb : (b : ℕ) = E.chain.start + E.chain.period * k + r)
    {i : Fin B} (hl : E.liveN (b - 1) i = true) (q : Q) :
    E.BoundaryWaitCell (.inr (b, i, q)) := by
  have hk : E.chain.period * ((k : ℕ) + 1) ≤ E.chain.period * Nt :=
    Nat.mul_le_mul_left _ k.isLt
  have hT := E.chain.start_add_le
  rw [Nat.mul_succ] at hk
  rw [boundaryWaitCell_iff]
  refine ⟨by omega, by omega, hl, fun h => hr2 ?_, ?_⟩
  · rw [hb] at h
    exact ((E.killAt_mul_add_iff k.isLt hr i).1 h).1
  · rw [hb]
    exact E.not_bornAt_mul_add hr0 hr i

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The data block of every gate waits across a boundary**: for a well-formed schedule, the
read-out cells of the data block of gate `k` at the boundary `start + period k + 1`, between the
injection of the ancilla pair of the gate and its transversal `CNOT`, are read-out cells of a
block waiting across the boundary (`Spec.boundaryWaitCell_of_mul_add`; the data block is live
when the gate starts, `Spec.dataLive_of_schedOcc`). So every run with a gate has such cells. -/
theorem boundaryWaitCell_gate_data
    (hw : IsWellScheduled E.chain.gate E.chain.link E.init₁ E.init₂) (k : Fin Nt)
    (b : Fin (T + 1)) (hb : (b : ℕ) = E.chain.start + E.chain.period * k + 1) (q : Q) :
    E.BoundaryWaitCell (.inr (b, (E.chain.gate k).data, q)) := by
  have hp := E.chain.four_le_period
  refine E.boundaryWaitCell_of_mul_add one_pos (by omega) (by omega) b hb ?_ q
  rw [hb, Nat.add_sub_cancel]
  exact E.dataLive_of_schedOcc (fun k => (hw.2.1 k).1) k

/-- **A counted operation at the gate step of a live block acts on each of its qubits**: the
transversal `CNOT` it is in, or its wait, labelled by the gate-step cell of a block. -/
theorem exists_gateStep_mem_progJ {t : Fin T} {i : Fin B} (hi : E.live t i = true) (q : Q) :
    ∃ x ∈ E.progJ, (∃ i', x.1 = E.cellD t i' q E.gateJ) ∧
      ∃ n ∈ x.2.supp, n.1 = (.inl (i, q) : Qubit B T Q CX CZ) := by
  suffices hex : ∃ x₀ ∈ E.prog, (∃ i', x₀.1 = E.cellD t i' q E.gateJ) ∧
      (.inl (i, q) : Qubit B T Q CX CZ) ∈ x₀.2.supp by
    obtain ⟨x₀, hx₀, ⟨i', hl⟩, hq⟩ := hex
    obtain ⟨g, hg⟩ := E.exists_tagged_mem_progJ hx₀ ⟨_, hl⟩
    refine ⟨_, hg, ⟨i', hl⟩, (.inl (i, q), g (.inl (i, q))), ?_, rfl⟩
    rw [Op.supp_tagged]
    exact List.mem_map_of_mem hq
  by_cases hc : E.InCnot t i
  · obtain ⟨k, hk, hd⟩ := hc
    obtain ⟨_, hm⟩ := E.exists_cnot_mem_prog hk q
    refine ⟨_, hm, ⟨_, rfl⟩, ?_⟩
    rcases hd with rfl | rfl <;> simp [Op.supp]
  by_cases hl : E.InLink t i
  · obtain ⟨k, e, he, hd⟩ := hl
    obtain ⟨_, hm⟩ := E.exists_link_mem_prog he q
    refine ⟨_, hm, ⟨_, rfl⟩, ?_⟩
    rcases hd with rfl | rfl <;> simp [Op.supp]
  exact ⟨_, E.gwait_mem_prog hi hc hl q, ⟨i, rfl⟩, by simp [Op.supp]⟩

/-- **A qubit waiting across a boundary holds one lifetime, acted on at every time step around the
boundary**: for a read-out cell `c` of a block waiting across the boundary `b`
(`Spec.BoundaryWaitCell`), one name of its qubit is acted on by a counted operation of
`Spec.progJ` at the gate step of round `b - 1` (`s S₀ + 1` time steps before the read-out time
step of the boundary), by the boundary wait labelled by `c` at the read-out time step itself
(`Spec.opCell_of_boundaryWaitCell`), and by a counted operation at the gate step of round `b` (the
next time step); Gottesman `arXiv:1310.2984v3`, line 95. -/
theorem exists_progJ_of_boundaryWaitCell (P₀ : ℕ)
    {c : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T} (h : E.BoundaryWaitCell c) :
    ∃ n : E.Name, n.1 = E.cellQ c ∧
      (∃ x ∈ E.progJ, E.Counted x.1 ∧ n ∈ x.2.supp ∧
        E.clockTime P₀ x.1 + (E.s * E.S₀ + 1) = E.clockTime P₀ (.inl c)) ∧
      (∃ w ∈ E.progJ, w.1 = .inl c ∧ n ∈ w.2.supp) ∧
      ∃ y ∈ E.progJ, E.Counted y.1 ∧ n ∈ y.2.supp ∧
        E.clockTime P₀ y.1 = E.clockTime P₀ (.inl c) + 1 := by
  rcases c with ⟨t, i, _⟩ | ⟨b, i, q⟩
  · exact absurd h id
  have hw : E.WaitAt b i := by
    obtain ⟨h0, -, hl, hk, hb⟩ := (E.boundaryWaitCell_iff b i q).1 h
    exact ⟨h0, hl, hk, hb⟩
  obtain ⟨hb0, hbT, hl₁, hl₂, hborn, -⟩ := h
  obtain ⟨x, hx, ⟨i₁, hx₁⟩, n₁, hn₁, hq₁⟩ :=
    E.exists_gateStep_mem_progJ (t := ⟨b - 1, by omega⟩) hl₁ q
  obtain ⟨y, hy, ⟨i₂, hy₁⟩, n₂, hn₂, hq₂⟩ := E.exists_gateStep_mem_progJ (t := ⟨b, hbT⟩) hl₂ q
  -- the names are names of pairs
  have hpair : ∀ {z : E.Lab × Op E.Name} {n : E.Name}, z ∈ E.progJ → E.Counted z.1 →
      n ∈ z.2.supp → n.1 = (.inl (i, q) : Qubit B T Q CX CZ) →
      ∃ c o, n = E.pairName c o ∧ E.pairEmb c o = .inl (i, q) := by
    intro z n hz cz hn hq
    rcases E.name_cases_of_mem_progJ hz hn with ⟨c, o, rfl⟩ | ⟨a, ha⟩ | ⟨iq, rfl, -⟩
    · exact ⟨c, o, rfl, by rw [← hq, pairName_apply]⟩
    · rw [hq] at ha
      cases ha
    · exact absurd cz (E.not_counted_l0 iq)
  obtain ⟨c₁, o₁, rfl, he₁⟩ := hpair hx ⟨_, hx₁⟩ hn₁ hq₁
  obtain ⟨c₂, o₂, rfl, he₂⟩ := hpair hy ⟨_, hy₁⟩ hn₂ hq₂
  -- the rounds of the pairs
  have hround : ∀ {z : E.Lab × Op E.Name} {c o} {t : Fin T} {i' : Fin B}, z ∈ E.progJ →
      z.1 = E.cellD t i' q E.gateJ → E.pairName c o ∈ z.2.supp → E.pairRound c ≤ t := by
    intro z c o t i' hz hz₁ hn
    rcases E.pairRound_le_of_mem_progJ c hz hn with ⟨l, hl, hle⟩ | ⟨r, hr, -⟩
    · rw [hz₁] at hl
      simp only [cellD, Sum.inl.injEq] at hl
      rw [← hl] at hle
      exact hle
    · rw [hz₁] at hr
      cases hr
  have hr₁ : E.pairRound c₁ ≤ b - 1 := hround hx hx₁ hn₁
  have hr₂ : E.pairRound c₂ ≤ b - 1 := by
    have h₂ : E.pairRound c₂ ≤ b := hround hy hy₁ hn₂
    refine Nat.le_sub_one_of_lt (lt_of_le_of_ne h₂ fun he => hborn ⟨c₂, he, ?_⟩)
    have hb := (Prod.mk.inj (Sum.inl.inj ((E.pairEmb_eq c₂ o₂).symm.trans he₂))).1
    rcases o₂ with q' | q'
    exacts [Or.inl hb, Or.inr hb]
  -- a later preparation of the qubit would end the lifetime
  have hrank : ∀ {z : E.Lab × Op E.Name} {c c' o o'}, z ∈ E.progJ →
      E.pairName c' o' ∈ z.2.supp → E.pairEmb c o = .inl (i, q) →
      E.pairEmb c' o' = .inl (i, q) → E.fineRank (E.lEP c o) < E.fineRank z.1 →
      E.pairRound c ≤ E.pairRound c' := by
    intro z c c' o o' hz hn he he' hlt
    have hprep : (E.lEP c o, Op.prep (.inl (i, q))) ∈ E.prog := he ▸ E.lEP_prep_mem_prog c o
    rw [pairName_apply, he'] at hn
    obtain ⟨l, hl, hrk⟩ := exists_le_of_mem_supp_unfoldFrom_of_prep E.fineRank
      E.pairwise_prog_fineRank (List.mem_filter.1 hz).1 hn hprep hlt
    obtain rfl := Option.some.inj hl
    simp only [fineRank, lEP, timeRank, labKind] at hrk
    omega
  have hgate : ∀ {c o} {t : Fin T} {i' : Fin B}, E.pairRound c ≤ t →
      E.fineRank (E.lEP c o) < E.fineRank (E.cellD t i' q E.gateJ) := by
    intro c o t i' hle
    simp [fineRank, cellD, lEP, timeRank, labKind, gateJ]
    omega
  have h₁₂ := hrank hy hn₂ he₁ he₂ (hy₁ ▸ hgate (by simp only; omega))
  have h₂₁ := hrank hx hn₁ he₂ he₁ (hx₁ ▸ hgate (by simp only; omega))
  obtain rfl := E.pairRound_injective (le_antisymm h₁₂ h₂₁)
  obtain rfl := (E.pairEmb c₁).injective (he₁.trans he₂.symm)
  -- the boundary wait acts on the same lifetime
  obtain ⟨g, hg⟩ := E.exists_tagged_mem_progJ (E.bwait_mem_prog hbT hw q) ⟨_, rfl⟩
  have hn₃ : ((.inl (i, q) : Qubit B T Q CX CZ), g (.inl (i, q))) ∈
      ((Op.wait (.inl (i, q) : Qubit B T Q CX CZ)).tagged g).supp := by
    simp [Op.tagged, Op.supp]
  obtain ⟨c₃, o₃, hc₃, he₃⟩ := hpair hg ⟨_, rfl⟩ hn₃ rfl
  rw [hc₃] at hn₃
  have hr₃ : E.pairRound c₃ ≤ b - 1 := by
    rcases E.pairRound_le_of_mem_progJ c₃ hg hn₃ with ⟨l, hl, -⟩ | ⟨r, hr, hlt⟩
    · cases hl
    · simp only [lR, Sum.inl.injEq, Sum.inr.injEq] at hr
      rw [← hr] at hlt
      simp only [Fin.val_castSucc] at hlt
      omega
  have h₁₃ := hrank hg hn₃ he₁ he₃ (by simp [fineRank, lR, lEP, timeRank, labKind]; omega)
  have h₃₁ := hrank hy hn₂ he₃ he₁ (hy₁ ▸ hgate (by simp only; omega))
  obtain rfl := E.pairRound_injective (le_antisymm h₃₁ h₁₃)
  obtain rfl := (E.pairEmb c₃).injective (he₃.trans he₁.symm)
  refine ⟨_, hq₁, ⟨x, hx, ⟨_, hx₁⟩, hn₁, ?_⟩, ⟨_, hg, rfl, hn₃⟩, ⟨y, hy, ⟨_, hy₁⟩, hn₂, ?_⟩⟩
  · rw [hx₁, clockTime_cellD_gateJ]
    have hb : P₀ + (b : ℕ) = P₀ + (b - 1) + 1 := by omega
    simp only [clockTime, hb, add_one_mul]
    ring
  · rw [hy₁, clockTime_cellD_gateJ]
    rfl

end SingleShotBlocks.Phys.Spec

/-! ### The partition on the clock of a menu -/

namespace SingleShotCSS.CSSProtocol

open HGPSSF FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)
  (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)

/-- **The operation cells on the clock of a menu**: an engine location or read-out of the clock
of a menu is the label of an operation of `Spec.progJ` exactly when it is an operation cell, and
then its qubit on the clock is the qubit of a name the operation acts on. -/
theorem menu_opCell_iff (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    (c : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕
      RLoc (Fin B) (Qb κ ι) Pr.rounds) :
    (Pr.physSpec hinj d).OpCell c ↔ ∃ x ∈ (Pr.physSpec hinj d).progJ, x.1 = .inl c ∧
      ∃ n ∈ x.2.supp,
        (Pr.menuLayout alt Zs).qubits (Equiv.sumAssoc _ _ _ (.inl c)) = {cellQubit n.1} := by
  constructor
  · intro h
    obtain ⟨x, ⟨hx, hc⟩, -⟩ := (Pr.physSpec hinj d).existsUnique_progJ_of_opCell h
    exact ⟨x, hx, hc, (Pr.exists_menuCell_of_mem_progJ hinj d alt Zs hx hc).1⟩
  · rintro ⟨x, hx, hc, -⟩
    exact ((Pr.physSpec hinj d).inl_mem_labsJ_iff c).1 (hc ▸ (Pr.physSpec hinj d).mem_labsJ hx)

/-- **The partner cells on the clock of a menu**: for a partner cell `c`, exactly one counted
operation of `Spec.progJ` at the time step of `c` on the clock of the menu acts on a name whose
qubit is the qubit of `c`; it is a `CNOT` labelled by another engine location at that time
step. -/
theorem menu_partnerCell (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    {c : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕
      RLoc (Fin B) (Qb κ ι) Pr.rounds} (h : (Pr.physSpec hinj d).PartnerCell c) :
    ∃ x ∈ (Pr.physSpec hinj d).progJ, (∃ c₀, x.1 = .inl c₀ ∧ c₀ ≠ c ∧
        (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c₀)) =
          (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c))) ∧
      (∃ a b hab, x.2 = CSSTower.Op.cnot a b hab) ∧
      (∃ n ∈ x.2.supp,
        (Pr.menuLayout alt Zs).qubits (Equiv.sumAssoc _ _ _ (.inl c)) = {cellQubit n.1}) ∧
      ∀ y ∈ (Pr.physSpec hinj d).progJ, ∀ c₁, y.1 = .inl c₁ →
        (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c₁)) =
          (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c)) →
        (∃ n ∈ y.2.supp,
          (Pr.menuLayout alt Zs).qubits (Equiv.sumAssoc _ _ _ (.inl c)) = {cellQubit n.1}) →
        y = x := by
  obtain ⟨x, hx, ⟨c₀, hc₀, hne, ht⟩, hop, ⟨n, hn, hq⟩, hu⟩ :=
    (Pr.physSpec hinj d).existsUnique_progJ_of_partnerCell Pr.period h
  refine ⟨x, hx, ⟨c₀, hc₀, hne, (Pr.menuLayout_time_eq_clockTime hinj d alt Zs c₀).trans
    (ht.trans (Pr.menuLayout_time_eq_clockTime hinj d alt Zs c).symm)⟩, hop,
    ⟨n, hn, (Pr.menuLayout_qubits_engine hinj d alt Zs c).trans (by rw [hq])⟩,
    fun y hy c₁ hc₁ ht' ⟨n', hn', hq'⟩ => hu y hy ⟨c₁, hc₁⟩ ?_ ⟨n', hn', ?_⟩⟩
  · rw [hc₁]
    exact (Pr.menuLayout_time_eq_clockTime hinj d alt Zs c₁).symm.trans
      (ht'.trans (Pr.menuLayout_time_eq_clockTime hinj d alt Zs c))
  · exact (cellQubit_injective (Finset.singleton_inj.1
      ((Pr.menuLayout_qubits_engine hinj d alt Zs c).symm.trans hq'))).symm

/-- **The idle cells on the clock of a menu**: no counted operation of `Spec.progJ` at the time
step of an idle cell on the clock of the menu acts on a name whose qubit is the qubit of the
cell. -/
theorem menu_idleCell (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    {c : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕
      RLoc (Fin B) (Qb κ ι) Pr.rounds} (h : (Pr.physSpec hinj d).IdleCell c)
    {x : (Pr.physSpec hinj d).Lab × CSSTower.Op (Pr.physSpec hinj d).Name}
    (hx : x ∈ (Pr.physSpec hinj d).progJ)
    {c₀ : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕
      RLoc (Fin B) (Qb κ ι) Pr.rounds} (hc₀ : x.1 = .inl c₀)
    (ht : (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c₀)) =
      (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c))) :
    ∀ n ∈ x.2.supp,
      (Pr.menuLayout alt Zs).qubits (Equiv.sumAssoc _ _ _ (.inl c)) ≠ {cellQubit n.1} := by
  intro n hn hq
  refine (Pr.physSpec hinj d).not_mem_supp_of_idleCell Pr.period h hx ⟨c₀, hc₀⟩ ?_ n hn ?_
  · rw [hc₀]
    exact (Pr.menuLayout_time_eq_clockTime hinj d alt Zs c₀).symm.trans
      (ht.trans (Pr.menuLayout_time_eq_clockTime hinj d alt Zs c))
  · exact (cellQubit_injective (Finset.singleton_inj.1
      ((Pr.menuLayout_qubits_engine hinj d alt Zs c).symm.trans hq))).symm

end SingleShotCSS.CSSProtocol
