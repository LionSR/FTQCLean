/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Clock.ProtocolSteps

/-!
# The cells of the clock and the operations of the engine

Gottesman (`arXiv:1310.2984v3`, line 95 of the source) works in the basic model in which the
gates of one time step act in parallel on disjoint qubits, and counts locations so that every
qubit is in one location at every time step. The clocks of the protocol
(`SingleShotSpace.clockLayout`) give every counted label of the engine one qubit, the qubit of its
cell; the program of the engine acts with operations whose supports may have two qubits (the
`CNOT`s). This file relates the two.

* Every counted operation of the program `Spec.prog` acts on the qubit of its cell
  (`Spec.cellQ`), and, if it is a `CNOT`, on the qubit of one other cell at the same time step of
  the clock: for a transversal `CNOT` the gate-step cell of the target block, for a `CNOT` of the
  extraction the cell of the data qubit at that step of the slot.
* Distinct operations of `Spec.progJ` (the engine with the pairs as inputs) at one time step act
  on disjoint physical qubits, not only on disjoint lifetimes
  (`Spec.disjoint_fst_of_clockTime_eq`, `FTQCLean.FT.Tower.SingleShotEngine.Clock.SchedProtocol`).

## Main statements

* `SingleShotBlocks.Phys.Spec.supp_eq_cellQ_of_mem_prog`,
  `SingleShotBlocks.Phys.Spec.exists_cell_of_mem_progJ`: the qubits of a counted operation are
  qubits of cells at its time step, its own cell among them.
* `SingleShotCSS.CSSProtocol.exists_menuCell_of_mem_progJ`: the statement on the clock of a menu.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 95 (the basic model: gates
of one time step in parallel on disjoint qubits) and Sections 5–7.
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotCirc
  SingleShotSpace

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### The cells of the operations -/

/-- **The qubit of the cell of a counted label**: the data qubit `q` of block `i` for a data cell
and for a read-out, the ancilla of check `a` of block `i` in round `t` for an ancilla cell. This is
the one qubit of the location on the clocks of the protocol (`SingleShotSpace.clockLayout`). -/
def cellQ : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T → Qubit B T Q CX CZ
  | .inl (_, i, .inl (q, _)) => .inl (i, q)
  | .inl (t, i, .inr (a, _)) => .inr (t, i, a)
  | .inr (_, i, q) => .inl (i, q)

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The qubits of a counted operation are qubits of cells at its time step**: a counted
operation of `Spec.prog` acts on the qubit of its own cell only, or it is a `CNOT` acting on the
qubit of its own cell and on the qubit of one other cell at the same time step of the clock. The
other cell is the gate-step cell of the target block of a transversal `CNOT` (of a gate or of a
link), or the cell of the data qubit at the step of a `CNOT` of the extraction. -/
theorem supp_eq_cellQ_of_mem_prog (P₀ : ℕ) {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.prog) {c : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T}
    (hc : x.1 = .inl c) :
    x.2.supp = [E.cellQ c] ∨ ∃ c', x.2.supp = [E.cellQ c, E.cellQ c'] ∧
      E.clockTime P₀ (.inl c') = E.clockTime P₀ (.inl c) := by
  have hprog : E.prog = E.initSeg ++ (E.roundsUpTo T ++ E.finalSeg) := List.append_assoc _ _ _
  rw [hprog, List.mem_append, List.mem_append] at hx
  rcases hx with hx | hx | hx
  · obtain ⟨iq, -, rfl⟩ := List.mem_map.1 hx
    cases hc
  · obtain ⟨t, -, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx with ht
    · simp only [roundProg, List.mem_append] at hx
      rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
      · obtain ⟨i, q, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := E.mem_readSeg hx <;>
          obtain rfl := Sum.inl_injective hc <;>
          exact Or.inl rfl
      · have hp := isPair_of_mem_injSeg hx
        rw [hc] at hp
        cases hp
      · obtain ⟨k, q, -, hl, hs⟩ := E.eq_of_mem_cnotSeg hx
        rw [hl] at hc
        obtain rfl := Sum.inl_injective hc
        exact Or.inr ⟨.inl (⟨t, ht⟩, (E.chain.gate k).anc₁, .inl (q, E.gateJ)), hs, rfl⟩
      · obtain ⟨k, e, q, -, hl, hs⟩ := E.eq_of_mem_linkSeg hx
        rw [hl] at hc
        obtain rfl := Sum.inl_injective hc
        exact Or.inr ⟨.inl (⟨t, ht⟩, e.2, .inl (q, E.gateJ)), hs, rfl⟩
      · obtain ⟨i, q, -, -, hl, hs⟩ := E.eq_of_mem_gwaitSeg hx
        rw [hl] at hc
        obtain rfl := Sum.inl_injective hc
        exact Or.inl hs
      · obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
        split_ifs at hx with hi
        · rw [extBlk, List.mem_append, List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · obtain ⟨J, -, hx⟩ := List.mem_flatMap.1 hx
            obtain ⟨q, hJ, rfl⟩ := E.eq_of_mem_idleStep hx
            obtain rfl := Sum.inl_injective hc
            exact Or.inl rfl
          · obtain ⟨j, -, hj⟩ := mem_progUpTo _ _ _ _ hx
            rcases mem_layer _ _ _ _ hj with
              ⟨a, q, -, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨q, -, rfl⟩
            · obtain rfl := Sum.inl_injective hc
              exact Or.inr ⟨.inl (⟨t, ht⟩, i, .inl (q, ⟨E.slot i * E.S₀ + j,
                Nat.lt_succ_of_lt (slot_mul_add_lt (E.slot i).isLt j.isLt)⟩)), rfl,
                (E.clockTime_slotLab P₀ ⟨t, ht⟩ i (.dat q j)).trans
                  (E.clockTime_slotLab P₀ ⟨t, ht⟩ i (.anc a j)).symm⟩
            · obtain rfl := Sum.inl_injective hc
              exact Or.inl (supp_ancOp _ _ _)
            · obtain rfl := Sum.inl_injective hc
              exact Or.inl rfl
          · obtain ⟨J, -, hx⟩ := List.mem_flatMap.1 hx
            obtain ⟨q, hJ, rfl⟩ := E.eq_of_mem_idleStep hx
            obtain rfl := Sum.inl_injective hc
            exact Or.inl rfl
        · simp at hx
    · simp at hx
  · obtain ⟨i, q, rfl⟩ := E.eq_of_mem_finalSeg hx
    obtain rfl := Sum.inl_injective hc
    exact Or.inl rfl

/-- **The qubits of a counted operation of `Spec.progJ` are qubits of cells at its time step**:
the operation acts on a name whose qubit is the qubit of its own cell, and the qubit of every name
it acts on is the qubit of a cell at the same time step of the clock (its own cell, or for a
`CNOT` the partner cell of `Spec.supp_eq_cellQ_of_mem_prog`). -/
theorem exists_cell_of_mem_progJ (P₀ : ℕ) {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ)
    {c : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T} (hc : x.1 = .inl c) :
    (∃ n ∈ x.2.supp, n.1 = E.cellQ c) ∧
      ∀ n ∈ x.2.supp, ∃ c', E.cellQ c' = n.1 ∧
        E.clockTime P₀ (.inl c') = E.clockTime P₀ (.inl c) := by
  obtain ⟨hx, -⟩ := List.mem_filter.1 hx
  obtain ⟨x₀, hx₀, g, rfl⟩ := mem_unfoldL hx
  have hs := E.supp_eq_cellQ_of_mem_prog P₀ hx₀ hc
  have hmem : E.cellQ c ∈ x₀.2.supp := by
    rcases hs with hs | ⟨c', hs, -⟩ <;> rw [hs] <;> simp
  refine ⟨⟨(E.cellQ c, g (E.cellQ c)), ?_, rfl⟩, fun n hn => ?_⟩
  · rw [Op.supp_tagged]
    exact List.mem_map_of_mem hmem
  rw [Op.supp_tagged, List.mem_map] at hn
  obtain ⟨q, hq, rfl⟩ := hn
  rcases hs with hs | ⟨c', hs, ht⟩ <;> rw [hs] at hq
  · rw [List.mem_singleton] at hq
    exact ⟨c, hq.symm, rfl⟩
  · rcases List.mem_pair.1 hq with rfl | rfl
    · exact ⟨c, rfl, rfl⟩
    · exact ⟨c', rfl, ht⟩

end SingleShotBlocks.Phys.Spec

/-! ### The cells on the clock of a menu -/

namespace SingleShotSpace

/-- **The qubit of the clock of a qubit of the engine**: a data qubit and an ancilla of the
engine are the qubits of the same name of the clock `SingleShotSpace.clockLayout`. -/
def cellQubit {B T : ℕ} {Q CX CZ ιT Out : Type} {X : ιT → FTQCLean.Tower.Circ Out} :
    SingleShotBlocks.Phys.Qubit B T Q CX CZ →
      (Fin B × Q) ⊕ (Fin T × Fin B × (CX ⊕ CZ)) ⊕ Σ k, (X k).Q :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

/-- The qubit of the clock of a qubit of the engine determines that qubit. -/
theorem cellQubit_injective {B T : ℕ} {Q CX CZ ιT Out : Type}
    {X : ιT → FTQCLean.Tower.Circ Out} :
    Function.Injective (cellQubit (B := B) (T := T) (Q := Q) (CX := CX) (CZ := CZ) (X := X)) := by
  rintro (a | a) (b | b) h <;> simp_all [cellQubit]

end SingleShotSpace

namespace SingleShotCSS.CSSProtocol

open HGPSSF FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)
  (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)

/-- **The qubit of an engine location on the clock of a menu** is the qubit of its cell. -/
theorem menuLayout_qubits_engine (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    (c : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕
      RLoc (Fin B) (Qb κ ι) Pr.rounds) :
    (Pr.menuLayout alt Zs).qubits (Equiv.sumAssoc _ _ _ (.inl c)) =
      {cellQubit ((Pr.physSpec hinj d).cellQ c)} := by
  rcases c with ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩ | ⟨b, i, q⟩ <;> rfl

/-- **Every qubit of a counted operation is the qubit of a counted location at its time step on
the clock of a menu** (Gottesman `arXiv:1310.2984v3`, line 95: one location per qubit and time
step). For a counted operation of `Spec.progJ` labelled by the engine location `c`, the qubit of
`c` on the clock of the menu is the qubit of a name the operation acts on, and the qubit of every
name it acts on is the qubit of some engine location at the same time step of the clock of the
menu: `c` itself, or for a `CNOT` its partner cell (the gate-step cell of the target block of a
transversal `CNOT`, the cell of the data qubit at the step of a `CNOT` of the extraction). This is
the direction from operations to cells; the converse, which cells host an operation, which are
partners of exactly one `CNOT` and which host none, is the partition of
`FTQCLean.FT.Tower.SingleShotEngine.Clock.Partition` (`Spec.cell_trichotomy`,
`CSSProtocol.menu_opCell_iff`, `CSSProtocol.menu_partnerCell`, `CSSProtocol.menu_idleCell`). -/
theorem exists_menuCell_of_mem_progJ (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    {x : (Pr.physSpec hinj d).Lab × CSSTower.Op (Pr.physSpec hinj d).Name}
    (hx : x ∈ (Pr.physSpec hinj d).progJ)
    {c : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕
      RLoc (Fin B) (Qb κ ι) Pr.rounds} (hc : x.1 = .inl c) :
    (∃ n ∈ x.2.supp, (Pr.menuLayout alt Zs).qubits (Equiv.sumAssoc _ _ _ (.inl c)) =
        {cellQubit n.1}) ∧
      ∀ n ∈ x.2.supp, ∃ c', (Pr.menuLayout alt Zs).qubits (Equiv.sumAssoc _ _ _ (.inl c')) =
          {cellQubit n.1} ∧
        (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c')) =
          (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c)) := by
  obtain ⟨⟨n, hn, he⟩, hall⟩ :=
    (Pr.physSpec hinj d).exists_cell_of_mem_progJ Pr.period hx hc
  refine ⟨⟨n, hn, (Pr.menuLayout_qubits_engine hinj d alt Zs c).trans (by rw [he])⟩,
    fun n hn => ?_⟩
  obtain ⟨c', he', ht⟩ := hall n hn
  exact ⟨c', (Pr.menuLayout_qubits_engine hinj d alt Zs c').trans (by rw [he']),
    (Pr.menuLayout_time_eq_clockTime hinj d alt Zs c').trans
      (ht.trans (Pr.menuLayout_time_eq_clockTime hinj d alt Zs c).symm)⟩

end SingleShotCSS.CSSProtocol
