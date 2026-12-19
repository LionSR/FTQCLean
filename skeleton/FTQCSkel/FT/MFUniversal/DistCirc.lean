/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.DistCode
import FTQCSkel.FT.MFUniversal.FragTower

/-!
# One round of magic state distillation without measurement, as a circuit (Section 15.3.1)

Gottesman, Section 13.5 and Section 15.3.1 (pp. 288–291). In a circuit with classical wires
and preparations of magic states (`MFGad.LvlT`), every preparation of a magic state `T|+⟩` is
replaced by the factory `MFGad.facL`: the result is again such a circuit, whose
preparations of magic states are the fifteen inputs of each factory, and whose other locations
are `CNOT`s, Hadamard and phase gates, preparations of `|0⟩`, resets and copies, and a `Z`
controlled by four bits. The decision of the distillation is taken by that controlled gate:
nothing is measured.

The wires are `W × FW`: the wire `w` of the circuit is `(w, FW.out)`, the output qubit of the
factories that prepare it, and the other `(w, f)` are the ancillas of these factories. Every
location is replaced by a segment of `193` locations: the factory, or the location followed by
`192` locations on no wire.

## Main definitions

* `MFGad.distSeg`, `MFGad.distBit`: the segment of a location, the bits of the new wires.
* `MFGad.LvlT.dist`: the circuit with every magic state made by a factory.
* `MFGad.distN`: `k` rounds.

## Main statements

* `MFGad.LvlT.isT_dist`: the preparations of magic states of the new circuit.
* `MFGad.card_supp_distN_le`: its locations act on at most `max m 15` wires.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.5, Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type}

open Classical in
/-- **The segment of a location in a round of distillation**: the factory on the ancillas of
the qubit `a` for the preparation of the magic state on `a`; otherwise the location itself,
followed by locations on no wire. -/
noncomputable def distSeg (k : WLoc W) (s : ℕ) : WLoc (W × FW) :=
  if h : ∃ a, k = prepT a then
    (facL.map (WLoc.map (Function.Embedding.sectR h.choose FW))).getD s (WLoc.idle ∅)
  else if s = 0 then k.map (Function.Embedding.sectL W FW.out) else WLoc.idle ∅

/-- The segment of the preparation of a magic state is the factory. -/
theorem distSeg_prepT (a : W) (s : ℕ) :
    distSeg (prepT a) s =
      (facL.map (WLoc.map (Function.Embedding.sectR a FW))).getD s (WLoc.idle ∅) := by
  have h : ∃ b, prepT a = prepT b := ⟨a, rfl⟩
  rw [distSeg, dite_eq_left h, ← prepT_injective h.choose_spec]

/-- The segment of another location is the location, then locations on no wire. -/
theorem distSeg_of_notMem {k : WLoc W} (hk : k ∉ (tFr : Set (WLoc W))) (s : ℕ) :
    distSeg k s =
      if s = 0 then k.map (Function.Embedding.sectL W FW.out) else WLoc.idle ∅ := by
  rw [distSeg, dite_eq_right fun ⟨a, ha⟩ => hk ⟨a, ha.symm⟩]

/-- **The bits after a round of distillation**: the wire `(w, FW.out)` is the wire `w`; the
other wires are the ancillas of the factories. -/
def distBit (bit : W → Bool) (p : W × FW) : Bool :=
  if p.2 = FW.out then bit p.1 else p.2.isBit

variable {Out : Type} [Fintype Out] [DecidableEq Out]

-- SKEL unit=g15.md_circ size=M route=facL_mem_mfDomT and WLoc.ok_map for the factory; hdom else
/-- The locations of the circuit of factories are well typed. -/
theorem LvlT.dist_ok (X : LvlT Out) (p : Fin (slotN X.n facK + 2)) :
    (slotKind (fun j => distSeg (X.Ws.kind j)) p).Ok (distBit X.Ws.bit) := by
  sorry

-- SKEL unit=g15.md_circ size=M route=copyFresh_facL inside a factory; X.Ws.fresh between segments
/-- Every copy of the circuit of factories writes onto a fresh bit. -/
theorem LvlT.dist_fresh (X : LvlT Out) (p : Fin (slotN X.n facK + 2)) (q c : X.W × FW)
    (h : slotKind (fun j => distSeg (X.Ws.kind j)) p = WLoc.copy q c) :
    FreshAt (slotKind (K := facK) fun j => distSeg (X.Ws.kind j)) p.val c := by
  sorry

/-- **The circuit with every magic state made by a factory**, as a circuit with classical
wires: the ancillas start in `|0⟩` and are not read. -/
noncomputable def LvlT.distWs (X : LvlT Out) : WSpec (X.W × FW) (slotN X.n facK) Out where
  bit := distBit X.Ws.bit
  kind := slotKind fun j => distSeg (X.Ws.kind j)
  ok := X.dist_ok
  fresh := X.dist_fresh
  input := ancInput FW.out X.Ws.input
  input_norm := ancInput_norm FW.out X.Ws.input_norm
  read σ := X.Ws.read fun w => σ (w, FW.out)

-- SKEL unit=g15.md_circ size=M route=facL_mem_mfDomT; mfDomT is stable under WLoc.map
/-- The locations of the circuit of factories have gadgets in the table with magic states. -/
theorem LvlT.dist_mem_dom (X : LvlT Out) (p : Fin (slotN X.n facK + 2)) :
    X.distWs.kind p ∈ mfDomT X.distWs.bit := by
  sorry

/-- **One round of magic state distillation without measurement** (Gottesman, Sections 13.5,
15.3.1): every preparation of a magic state is replaced by the factory `MFGad.facL`, which
makes the state from fifteen magic states and decides its correction by a gate controlled by
the syndrome bits. -/
noncomputable def LvlT.dist (X : LvlT Out) : LvlT Out where
  W := X.W × FW
  n := slotN X.n facK
  Ws := X.distWs
  hdom := X.dist_mem_dom

/-- **`k` rounds of magic state distillation without measurement.** -/
noncomputable def distN (X : LvlT Out) : ℕ → LvlT Out
  | 0 => X
  | k + 1 => (distN X k).dist

-- SKEL unit=g15.md_circ size=M route=facL_getD_tSlot, facL_getD_notMem_tFr; map reflects tFr
/-- **The preparations of magic states after a round of distillation**: the fifteen inputs of
the factory of every preparation of a magic state. -/
theorem LvlT.isT_dist (X : LvlT Out) (j : Fin (X.n + 2)) (s : Fin facK) :
    X.dist.isT (slotIx X.n facK (j, s)) = (X.isT j && decide (s ∈ tSlots)) := by
  sorry

-- SKEL unit=g15.md_circ size=S route=card_supp_facL_le, WLoc.supp_map; the others keep their wires
/-- If every location of a circuit acts on at most `max m 15` wires, so does every location
of the circuit of factories. -/
theorem card_supp_dist_le (X : LvlT Out) {m : ℕ} (hm : ∀ j, (X.Ws.supp j).card ≤ max m 15)
    (p : Fin (X.dist.n + 2)) : (X.dist.Ws.supp p).card ≤ max m 15 := by
  sorry

/-- Every location of `k` rounds of distillation acts on at most `max m 15` wires. -/
theorem card_supp_distN_le (X : LvlT Out) {m : ℕ} (hm : ∀ j, (X.Ws.supp j).card ≤ m) (k : ℕ)
    (p : Fin ((distN X k).n + 2)) : ((distN X k).Ws.supp p).card ≤ max m 15 := by
  induction k with
  | zero => exact (hm p).trans (le_max_left _ _)
  | succ k ih => exact card_supp_dist_le (distN X k) ih p

end MFGad

end HilbertMB
