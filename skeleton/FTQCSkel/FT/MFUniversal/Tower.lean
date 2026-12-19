/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.GadTable

/-!
# A threshold for measurement-free circuits with classical wires (Section 15.3.1)

Gottesman, Section 15.3.1 with Theorem 10.4: the measurement-free gadgets of `MFGad.mfGad`
compile a circuit with classical wires into a circuit of the same kind, on the wires
`W × ECQ2`, whose locations again have gadgets. Iterating gives a tower of circuits; noise of
rate below one threshold, with block-local CP faults on every location (the classical gates
included) and the other locations ideal up to operators diagonal in the data they read, is
tolerated.

**Restrictions.** Distance 3 (at most one fault per extended rectangle); the gates of the
circuits are `CNOT`, `H`, reversible gates on bits, copies of qubits onto fresh bits and Pauli
gates controlled by bits (no phase gate: `WLoc` has none); the preparations are those of
single qubits in `|0⟩`; the final readout of all wires is ideal.

## Main definitions

* `MFGad.Lvl`: a circuit with classical wires whose locations have gadgets.
* `MFGad.Lvl.next`, `MFGad.tower`: its compilation, and the tower of compilations.

## Main statements

* `MFGad.card_supp_tower_le`: every location of the tower acts on at most `max m 15` wires.
* `MFGad.toleratesRate_mfTower`: the tower tolerates every rate below the threshold.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Theorems 10.4, 14.7, eq. (14.50).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **A circuit with classical wires whose locations have measurement-free gadgets.** -/
structure Lvl (Out : Type) [Fintype Out] [DecidableEq Out] where
  /-- The wires. -/
  W : Type
  /-- The wires are finitely many. -/
  [instF : Fintype W]
  /-- Equality of wires is decidable. -/
  [instD : DecidableEq W]
  /-- The number of locations, minus two. -/
  n : ℕ
  /-- The circuit. -/
  Ws : WSpec W n Out
  /-- Every location has a gadget. -/
  hdom : ∀ j, Ws.kind j ∈ mfDom Ws.bit

attribute [instance] Lvl.instF Lvl.instD

omit [Fintype Out] [DecidableEq Out] in
/-- The locations of the compiled circuit have gadgets. -/
theorem ft_mem_dom {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} (Ws : WSpec W n Out)
    (hdom : ∀ j, Ws.kind j ∈ mfDom Ws.bit) (p : Fin (Ws.ftN (mfGad W) + 2)) :
    (Ws.ft (mfGad W) mfCode (mfGad_wf Ws.bit) hdom).kind p ∈
      mfDom (Ws.ft (mfGad W) mfCode (mfGad_wf Ws.bit) hdom).bit := by
  obtain ⟨⟨v, s⟩, rfl⟩ := FTIx.exists_pos Ws.supp (mfGad W).N (mfGad W).M p
  change Ws.ftKind (mfGad W) _ ∈ mfDom ((mfGad W).bit1 Ws.bit)
  rw [WSpec.ftKind_pos]
  cases s with
  | inl i => exact mfGad_gad_mem_dom (hdom v) _
  | inr ml => exact mfGad_ec_mem_dom Ws.bit _ _

/-- **The compilation of a circuit with the measurement-free gadgets** (Gottesman,
Section 15.3.1): a circuit of the same kind on the blocks. -/
noncomputable def Lvl.next (L : Lvl Out) : Lvl Out where
  W := L.W × ECQ2
  n := L.Ws.ftN (mfGad L.W)
  Ws := L.Ws.ft (mfGad L.W) mfCode (mfGad_wf L.Ws.bit) L.hdom
  hdom := ft_mem_dom L.Ws L.hdom

/-- **The tower of compilations of a circuit.** -/
noncomputable def tower (L : Lvl Out) : ℕ → Lvl Out
  | 0 => L
  | k + 1 => (tower L k).next

-- SKEL unit=g15.mg_tower size=M route=induction on k; exists_pos; card_supp_gad_le, _ec_le, map
/-- Every location of the tower acts on at most `max m 15` wires. -/
theorem card_supp_tower_le (L : Lvl Out) {m : ℕ} (hm : ∀ j, (L.Ws.supp j).card ≤ m) (k : ℕ)
    (j : Fin ((tower L k).n + 2)) : ((tower L k).Ws.supp j).card ≤ max m 15 := by
  sorry

/-- The numbers of locations of the gadgets are the same at every level. -/
theorem mfGad_N_M (W W' : Type) :
    (mfGad W).N = (mfGad W').N ∧ (mfGad W).M = (mfGad W').M :=
  ⟨rfl, rfl⟩

-- SKEL unit=g15.mg_tower size=L route=toleratesRate_cohTower, H k = cohLevelD mfGad_correctD
/-- **A threshold for measurement-free circuits with classical wires** (Gottesman,
Section 15.3.1 with Theorems 10.4, 14.7, eq. (14.50); restricted to distance 3, the gates
`CNOT`, `H`, reversible gates on bits, copies and Pauli gates controlled by bits, preparations
of `|0⟩`, and an ideal final readout): for a circuit acting on at most `m` wires at a time,
the tower of its compilations with the measurement-free gadgets tolerates every rate below
`C(A, 2)⁻¹`, `A = 2 max(m, 15) N + M + 1`, of adversarial noise with block-local CP faults on
every location, the classical gates included, the other locations being ideal up to operators
diagonal in the data they read. -/
theorem toleratesRate_mfTower (L : Lvl Out) {m : ℕ} (hm : ∀ j, (L.Ws.supp j).card ≤ m)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate
      ((2 * max m 15 * (mfGad L.W).N + ((mfGad L.W).M + 1)).choose (1 + 1)) 1) :
    ToleratesRate I (fun k => (tower L k).Ws.noisy) p := by
  sorry

end MFGad

end HilbertMB
