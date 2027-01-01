/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Clock.InPlaceWidth
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordSchedule

/-!
# The protocols of Clifford+T circuits used in place

Gottesman (`arXiv:1310.2984v3`) uses the ancilla blocks where they are prepared (lines 113, 124,
441, 445 and 449 of the source) and bounds the number of qubits that exist at one time (Theorem 1,
line 150; eq. (totalqubits), line 627). This file states the in-place facts of
`FTQCLean.FT.Tower.SingleShotEngine.Clock.InPlaceWidth` for the menus of the protocols of compiled
logical Clifford+T circuits (`SingleShotCSSFamily.ctTeleProtocol`) used in the headline statement
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure`: the alternates
`ttAlt`, and the slot towers `tSlotPT` with the towers `slotMagicPT` of encoded `T` pairs, here
for any slot code and level.

* Every tower of such a menu acts on each of its output qubits, with no hypothesis
  (`SingleShotCSSFamily.ctTeleProtocol_outLocated_menuPT`).
* Under the resource bounds of the menu and wait-complete schedules, both conjuncts of the
  headline statement, every output qubit of a tower has a location of the tower, and a location
  at every time step from each of its locations up to the injection of its pair
  (`SingleShotCSSFamily.ctTeleProtocol_menu_out_located`); this is the clause on the output
  qubits of the headline statement, which carries no premise on the output qubit.
* With the same hypotheses, any bound on the width of the clock of the menu, such as the
  headline's `η W / R`, bounds the width in place on every branch
  (`SingleShotCSSFamily.ctTeleProtocol_inPlace_width_le`); with `η W / R` this is a conjunct of
  the headline statement.

## Main statements

* `SingleShotCSSFamily.ctTeleProtocol_outLocated_menuPT`
* `SingleShotCSSFamily.ctTeleProtocol_menu_out_located`
* `SingleShotCSSFamily.ctTeleProtocol_inPlace_width_le`

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1, lines 95, 113, 124,
150, 441, 445, 449 and 627 of the source.
-/

open Finset

namespace SingleShotCSSFamily

open SingleShotCSS HGPSSF FTQCLean FTQCLean.Tower CliffordWord

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}
  {S : Type} [Fintype S] [DecidableEq S]

/-- **Every tower of the menu of a compiled Clifford+T circuit acts on each output qubit**
(Gottesman `arXiv:1310.2984v3`, lines 113 and 441–449), with no hypothesis: for the protocol
`Pr = F.ctTeleProtocol …`, the alternates `ttAlt` and the slot towers `tSlotPT` with the towers
`slotMagicPT … A r` of encoded `T` pairs, for any slot code `A` and level `r`
(`CSSProtocol.outLocated_menuPT`, `CSSProtocol.outLocated_tSlotPT`, `outLocated_slotMagicPT`). -/
theorem ctTeleProtocol_outLocated_menuPT (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) (A : SlotCode S) (r : ℕ)
    (t : Fin (2 * (ttPairs (by omega) Ct).length + Np + 2 * (ttPairs (by omega) Ct).length)) :
    let Pr := F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct
    let Zt := Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode (F.H m)) q A r)
      (ttTQubit (by omega) Ct Np)
    (Pr.menuPT (F.ttAlt m (by omega) Ct) Zt t).out.OutLocated :=
  CSSProtocol.outLocated_menuPT _ _
    (CSSProtocol.outLocated_tSlotPT _ (fun q => outLocated_slotMagicPT _ q A r) _) t

/-- **The located clause of the headline without premise** (Gottesman `arXiv:1310.2984v3`,
line 95: a time step in which a qubit experiences nothing is a wait location; line 113). For the
menu of a compiled Clifford+T circuit as in `ctTeleProtocol_outLocated_menuPT`, under its
resource bounds (`CSSProtocol.MenuGuarantee`) and with wait-complete schedules, the clause of
the headline statement on the output qubits: for every tower `t` and output qubit `o` some
location of the tower acts on `o`, and for every location `l₀` of the tower acting on `o`, at
every time step from that of `l₀` up to the first time step
`t₀ = (menuStep t + 1) period (s S₀ + 2)` of the protocol step in which its pair is injected,
some counted location of the menu acts on `o` (`CSSProtocol.MenuGuarantee.exists_out_located`). -/
theorem ctTeleProtocol_menu_out_located (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) (A : SlotCode S) (r : ℕ)
    {C : ℕ} {C' : ℝ} :
    let Pr := F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct
    let alt := F.ttAlt m (by omega) Ct
    let Zt := Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode (F.H m)) q A r)
      (ttTQubit (by omega) Ct Np)
    Pr.MenuGuarantee alt Zt C C' →
    (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete (univ.map (Pr.menuPT alt Zt t).out.out)) →
    ∀ t o, (∃ l₀ : (Pr.menuTowers alt Zt t).Loc,
      (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support) ∧
    ∀ l₀ : (Pr.menuTowers alt Zt t).Loc,
      (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support →
      ∀ u, (Pr.menuLayout alt Zt).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
        u ≤ ((menuStep _ _ t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
        ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zt t).out.out o⟩) ∈
          (Pr.menuLayout alt Zt).qubits l ∧ (Pr.menuLayout alt Zt).time l = u :=
  fun h hwc t o => CSSProtocol.MenuGuarantee.exists_out_located _ h hwc
    (F.ctTeleProtocol_outLocated_menuPT s hs S₀ βt eT W m B hNp hB inp Ct A r) t o

/-- **The space bound of the headline holds in place** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, line 150, and eq. (totalqubits), line 627: the space counts the qubits that exist at
one time; lines 113, 124, 441, 445 and 449: the ancilla blocks are used where they are prepared).
For the menu of a compiled Clifford+T circuit as in `ctTeleProtocol_outLocated_menuPT`, under its
resource bounds (`CSSProtocol.MenuGuarantee`), with wait-complete schedules, and with at most
`space` qubits alive at every time step of the clock of the menu (the headline's conjuncts, with
`space = η W / R`), for every choice `d` of the data of the physical circuit and every choice `u`
of alternates, at most `space` qubits are alive at every time step with the engine used in place
on the output qubits of the chosen towers (`CSSProtocol.inPlace_width_le_menu`). -/
theorem ctTeleProtocol_inPlace_width_le (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) (A : SlotCode S) (r : ℕ)
    {C : ℕ} {C' space : ℝ} (d : (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).PhysData) :
    let Pr := F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct
    let alt := F.ttAlt m (by omega) Ct
    let Zt := Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode (F.H m)) q A r)
      (ttTQubit (by omega) Ct Np)
    Pr.MenuGuarantee alt Zt C C' →
    (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete (univ.map (Pr.menuPT alt Zt t).out.out)) →
    (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ space) →
    ∀ u D', ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
      space :=
  fun h hwc hw _ D' => (Nat.cast_le.2 (CSSProtocol.inPlace_width_le_menu h hwc
    (F.ctTeleProtocol_outLocated_menuPT s hs S₀ βt eT W m B hNp hB inp Ct A r) D')).trans (hw D')

end SingleShotCSSFamily
