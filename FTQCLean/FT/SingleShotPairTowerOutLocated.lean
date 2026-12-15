/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotSlotMagicTower
import FTQCLean.FT.HGPSingleShotCliffordTTower

/-!
# Every tower of the menu acts on each of its output qubits

In Gottesman (`arXiv:1310.2984v3`) a qubit exists from the location that prepares it (line 113 of
the source, *Fresh ancilla qubits*), and the ancilla blocks are used where they are prepared
(lines 441–449). For the engine to act on the output qubits of a tower in place, each output qubit
must carry a location of the tower. This file states that property once, for a circuit with
designated output qubits (`FTQCLean.Tower.OutCirc.OutLocated`, the field
`OutCirc.IsTowerPrep.out_mem` of a preparation fit for a tower), and proves it for every tower of
the menus of the protocols:

* the Steane tower over a preparation fit for a tower (`OutCirc.IsTowerPrep.outLocated_tower`);
* a circuit followed by the measurement of its slots (`OutCirc.OutLocated.slotTail`) and a circuit
  padded with waits (`OutCirc.OutLocated.pad`);
* the core of the tower of an encoded `T` pair through measured slots and that tower itself
  (`outLocated_slotCorePT`, `outLocated_slotMagicPT`);
* the slot towers with encoded `T` pairs (`SingleShotCSS.CSSProtocol.outLocated_tSlotPT`) and the
  towers of a menu (`SingleShotCSS.CSSProtocol.outLocated_menuPT`).

On the clock of a menu whose towers act on every output qubit, every output qubit then has a
location at every time step from one of its locations up to the first time step of the protocol
step in which its pair is injected (`SingleShotCSS.CSSProtocol.MenuGuarantee.exists_out_located`),
with no premise on the output qubit.

## Main definitions

* `FTQCLean.Tower.OutCirc.OutLocated`: some location acts on every output qubit.

## Main statements

* `FTQCLean.Tower.outLocated_slotMagicPT`
* `SingleShotCSS.CSSProtocol.outLocated_menuPT`
* `SingleShotCSS.CSSProtocol.MenuGuarantee.exists_out_located`

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, lines 95, 113 and 441–449 of
the source.
-/

open Finset

namespace FTQCLean.Tower

namespace OutCirc

/-- **Every output qubit carries a location** (Gottesman `arXiv:1310.2984v3`, line 113: a qubit
exists from the location that prepares it): for every output qubit `o` some location of the
circuit acts on `out o`. This is the field `IsTowerPrep.out_mem` of a preparation fit for a
tower. -/
def OutLocated {Out O : Type} (X : OutCirc Out O) : Prop :=
  ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support

/-- A preparation fit for a tower acts on every output qubit. -/
theorem IsTowerPrep.outLocated {Out O : Type} [Fintype O] {X : OutCirc Out O}
    (h : X.IsTowerPrep) : X.OutLocated :=
  h.out_mem

/-- **The Steane tower over a preparation fit for a tower acts on every output qubit**
(Gottesman `arXiv:1310.2984v3`, Section 6, lines 449–502: the tower decodes every output qubit
of the preparation; `Steane.isSound_steaneLevW`). -/
theorem IsTowerPrep.outLocated_tower {Out O : Type} [Fintype O] [DecidableEq O]
    {X : OutCirc Out O} (h : X.IsTowerPrep) (n : ℕ) : (Steane.tower X n).OutLocated :=
  (Steane.isSound_steaneLevW h.wellFormed h.out_mem h.not_isMeas (S := ⊤)
    (fun _ _ => Submodule.mem_top) n).out_mem

/-- **The measurement of the slots keeps the locations on the outputs**: if `X'` acts on every
output qubit, the composite `slotTail X'` acts on every output qubit, by a location of `X'`. -/
theorem OutLocated.slotTail {Out O S : Type} [Fintype S] [DecidableEq S]
    {X' : OutCirc Out (O ⊕ S)} (h : X'.OutLocated) : (Tower.slotTail X').OutLocated := by
  intro o
  obtain ⟨L, hL⟩ := h (.inl o)
  obtain ⟨a, -, ha⟩ := mem_map.1 hL
  exact ⟨.inl L, mem_map.2 ⟨a, mem_univ _, congrArg Sum.inl ha⟩⟩

/-- **Padding with waits keeps the locations on the outputs**: the padded circuit has the
locations of the circuit, on the same output qubits. -/
theorem OutLocated.pad {Out O : Type} {Y : OutCirc Out O} (h : Y.OutLocated) (W : Type)
    [Fintype W] [DecidableEq W] (own : W → Y.circ.Loc) (wq : W → Y.circ.Q) (key : W → ℕ) :
    (Y.pad W own wq key).OutLocated := fun o =>
  let ⟨L, hL⟩ := h o
  ⟨.inl L, hL⟩

end OutCirc

section Slot

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
  (C : CSSCode Q) (q : cssLogPiv C) (A : SlotCode S) (n : ℕ)

/-- **The core of the tower of an encoded `T` pair acts on every output qubit**: the Steane tower
over the preparation of a CSS state (`cssState_isTowerPrep`) followed by the measurement of the
slots. -/
theorem outLocated_slotCorePT : (slotCorePT C q A n).out.OutLocated :=
  ((cssState_isTowerPrep _).outLocated_tower n).slotTail

/-- **The tower of an encoded `T` pair through measured slots acts on every output qubit**: its
core does (`outLocated_slotCorePT`), and padding with waits keeps the locations. -/
theorem outLocated_slotMagicPT : (slotMagicPT C q A n).out.OutLocated :=
  (outLocated_slotCorePT C q A n).pad _ _ _ _

end Slot

end FTQCLean.Tower

namespace SingleShotCSS.CSSProtocol

open HGPSSF FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-- **The Steane towers of the preparations of a protocol act on every output qubit.** -/
theorem outLocated_slotPT (c : Fin (Nt + Ni)) : (Pr.slotPT c).out.OutLocated :=
  (Pr.prep c).isTowerPrep.outLocated_tower _

/-- **The slot towers with encoded `T` pairs act on every output qubit** if every tower `ZT q`
does: at the other slots they are the Steane towers of the preparations of the protocol. -/
theorem outLocated_tSlotPT {ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι)}
    (hZT : ∀ q, (ZT q).out.OutLocated)
    (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))) (c : Fin (Nt + Ni)) :
    (Pr.tSlotPT ZT tq c).out.OutLocated := by
  cases h : tq c with
  | none =>
    rw [Pr.tSlotPT_of_eq_none h]
    exact Pr.outLocated_slotPT c
  | some q =>
    rw [Pr.tSlotPT_of_eq_some h]
    exact hZT q

/-- **The towers of a menu act on every output qubit** if every slot tower `Zs c` does: the
alternate towers are Steane towers over preparations fit for a tower. -/
theorem outLocated_menuPT (alt : Fin Nt → PairPrep H)
    {Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)} (hZs : ∀ c, (Zs c).out.OutLocated)
    (t : Fin (Nt + Ni + Nt)) : (Pr.menuPT alt Zs t).out.OutLocated := by
  induction t using Fin.addCases with
  | left c =>
    rw [menuPT_castAdd]
    exact hZs c
  | right k =>
    rw [menuPT_natAdd]
    exact (alt k).isTowerPrep.outLocated_tower _

/-- **Every output qubit of a menu tower is located from one of its locations to the injection**
(Gottesman `arXiv:1310.2984v3`, line 95: a time step in which a qubit experiences nothing is a
wait location; line 113). Under the guarantees of a menu whose towers have wait-complete schedules
for their output qubits and act on every output qubit, for every menu tower `t` and output qubit
`o` there is a location `l₀` of the tower acting on `q = out o` such that at every time step `u`
from the time step of `l₀` on the clock up to the first time step
`t₀ = (menuStep t + 1) period (s S₀ + 2)` of the protocol step in which its pair is injected, some
counted location of the menu acts on `q` at `u` (`MenuGuarantee.out_located`). -/
theorem MenuGuarantee.exists_out_located {alt : Fin Nt → PairPrep H}
    {Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)} {C : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt Zs C C')
    (hwc : ∀ t, (Pr.menuPT alt Zs t).sched.IsWaitComplete (univ.map (Pr.menuPT alt Zs t).out.out))
    (hloc : ∀ t, (Pr.menuPT alt Zs t).out.OutLocated) (t : Fin (Nt + Ni + Nt))
    (o : Qb κ ι ⊕ Qb κ ι) :
    ∃ l₀ : (Pr.menuTowers alt Zs t).Loc,
      (Pr.menuPT alt Zs t).out.out o ∈ ((Pr.menuTowers alt Zs t).frag.op l₀).support ∧
      ∀ u, (Pr.menuLayout alt Zs).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
        u ≤ ((menuStep Nt Ni t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
        ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zs t).out.out o⟩) ∈
          (Pr.menuLayout alt Zs).qubits l ∧ (Pr.menuLayout alt Zs).time l = u := by
  obtain ⟨l₀, hl₀⟩ := hloc t o
  refine ⟨l₀, hl₀, fun u h₁ h₂ => ?_⟩
  rcases h₁.eq_or_lt with h₁ | h₁
  · exact ⟨.inr (.inr ⟨t, l₀⟩), mem_map_of_mem _ (mem_map_of_mem _ hl₀), h₁⟩
  · exact MenuGuarantee.out_located Pr h hwc t o l₀ hl₀ h₁ h₂

end SingleShotCSS.CSSProtocol
