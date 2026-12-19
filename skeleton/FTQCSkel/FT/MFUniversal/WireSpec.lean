/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.WireLoc
import FTQCSkel.FT.MFUniversal.WireLevel

/-!
# Circuits with classical wires (Section 15.3.1)

A circuit with classical wires (`WSpec`) has wires `W`, each a qubit or a bit, and locations
`WLoc W` in time order: gates and preparations on qubits, resets and reversible gates on bits,
copies of a qubit onto a bit and Pauli gates controlled by bits; no measurement except the
final readout. A copy writes onto a fresh bit: one reset earlier and not touched since. (A bit
onto which two qubits are copied is the ancilla of a parity measurement, and a phase error on
it is an error on the qubits.)

Its noise (`WSpec.noisy`) is the block-local noise in which a location outside the fault path
is coherently ideal: the ideal gate up to operators diagonal in the bits of the location, with
the environment (Gottesman, Section 15.3.1: phase errors on the classical data do not matter,
and a classical code does not correct them). The values of the bits are a classical record of
the circuit (`WSpec.isClassical`), so without faults the outcome distribution is the ideal one.

## Main definitions

* `Wire.bcfg`, `Wire.FreshAt`.
* `WSpec`, `WSpec.circuit`, `WSpec.supp`, `WSpec.inv`, `WSpec.noisy`.

## Main statements

* `WLoc.cfg_inj`, `WLoc.cfg_sep`, `WLoc.reset_out`: the record at one location.
* `WSpec.inv_step`, `WSpec.isClassical`, `WSpec.gateLocal`, `WSpec.nonempty_real`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.2, 10.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

variable {W : Type} [Fintype W] [DecidableEq W]

namespace Wire

/-- **The values of the bits** of a configuration (`0` on the qubits). -/
def bcfg (bit : W → Bool) (σ : W → F2) : W → F2 :=
  fun w => if bit w then σ w else 0

omit [Fintype W] in
/-- **The bit `c` is fresh before the location `m`**: an earlier location is its reset and no
location in between acts on it. -/
def FreshAt {n : ℕ} (kind : Fin (n + 2) → WLoc W) (m : ℕ) (c : W) : Prop :=
  ∃ i : Fin (n + 2), i.val < m ∧ kind i = WLoc.reset c ∧
    ∀ l : Fin (n + 2), i.val < l.val → l.val < m → c ∉ (kind l).supp

end Wire

namespace WLoc

variable {bit : W → Bool} {k : WLoc W}

-- SKEL unit=g15.mw_spec size=M route=cases; the bits before are the label or the bits after
/-- **The Kraus operators of a well-typed location are injective on the values of the bits.** -/
theorem cfg_inj (h : k.Ok bit) (a : k.fam.idx) {x y x' y' : W → F2} (hy : k.fam.op a y x ≠ 0)
    (hy' : k.fam.op a y' x' ≠ 0) (hc : bcfg bit y = bcfg bit y') : bcfg bit x = bcfg bit x' := by
  sorry

-- SKEL unit=g15.mw_spec size=L route=cases; erasures are not orthogonal; copy: c = 0 before
/-- **Two labels of a well-typed location with orthogonal ranges lead to different values of
the bits**, for a copy provided its bit holds `0` before. -/
theorem cfg_sep (h : k.Ok bit) {a b : k.fam.idx} (hab : a ≠ b)
    (horth : (k.fam.op a)ᴴ * k.fam.op b = 0) {x y x' y' : W → F2}
    (hx : ∀ q c, k = WLoc.copy q c → x c = 0) (hx' : ∀ q c, k = WLoc.copy q c → x' c = 0)
    (hy : k.fam.op a y x ≠ 0) (hy' : k.fam.op b y' x' ≠ 0) : bcfg bit y ≠ bcfg bit y' := by
  sorry

-- SKEL unit=g15.mw_spec size=S route=unfold eraseOp; the amplitude vanishes unless y c = 0
/-- A reset leaves its bit in `0`. -/
theorem reset_out (c : W) (a : (WLoc.reset c).fam.idx) {x y : W → F2}
    (h : (WLoc.reset c).fam.op a y x ≠ 0) : y c = 0 := by
  sorry

end WLoc

/-- **A circuit with classical wires** (Gottesman, Section 15.3.1): wires `W`, each a qubit or a
bit; `n + 2` well-typed locations in time order, every copy onto a fresh bit; an input state;
the final readout of all wires followed by a classical map. -/
structure WSpec (W : Type) [Fintype W] [DecidableEq W] (n : ℕ) (Out : Type) where
  /-- The wires that are bits. -/
  bit : W → Bool
  /-- The locations. -/
  kind : Fin (n + 2) → WLoc W
  /-- The locations are well typed. -/
  ok : ∀ j, (kind j).Ok bit
  /-- Every copy writes onto a fresh bit. -/
  fresh : ∀ j q c, kind j = WLoc.copy q c → FreshAt kind j.val c
  /-- The input state. -/
  input : (W → F2) → ℂ
  input_norm : star input ⬝ᵥ input = 1
  /-- The classical post-processing of the final readout. -/
  read : (W → F2) → Out

namespace WSpec

variable {n : ℕ} {Out : Type} (Ws : WSpec W n Out)

/-- **The channel circuit of a circuit with classical wires.** -/
noncomputable def circuit : ChCircuit n (W → F2) Out where
  gate j := (Ws.kind j).fam
  gate_proj j := WLoc.isProj_fam (Ws.ok j)
  input := Ws.input
  input_norm := Ws.input_norm
  read := Ws.read

/-- **The wires of each location.** -/
def supp (j : Fin (n + 2)) : Finset W :=
  (Ws.kind j).supp

/-- The values of the bits that can occur before the location `m`: the fresh bits hold `0`. -/
def inv (m : ℕ) (t : W → F2) : Prop :=
  ∀ c, FreshAt Ws.kind m c → t c = 0

/-- **The ideal channels act on the wires of their locations.** -/
theorem gateLocal : Ws.circuit.GateLocal Ws.supp :=
  fun j a => (Ws.kind j).fam_local a

-- SKEL unit=g15.mw_spec size=M route=fresh at j+1: reset at j (reset_out) or untouched at j
/-- Fresh bits hold `0`: the invariant is preserved by every location. -/
theorem inv_step (j : Fin (n + 2)) (a : (Ws.kind j).fam.idx) {x y : W → F2}
    (hx : Ws.inv j (bcfg Ws.bit x)) (h : (Ws.kind j).fam.op a y x ≠ 0) :
    Ws.inv (j + 1) (bcfg Ws.bit y) := by
  sorry

/-- **The values of the bits are a classical record of a circuit with classical wires.** -/
theorem isClassical : Ws.circuit.IsClassical (bcfg Ws.bit) Ws.inv where
  inv_input x _ c hc := by
    obtain ⟨i, hi, -⟩ := hc
    exact absurd hi (Nat.not_lt_zero _)
  inv_step j a x y hx h := Ws.inv_step j a hx h
  inj j a x y x' y' hy hy' hc := WLoc.cfg_inj (Ws.ok j) a hy hy' hc
  sep j a b hab horth x y x' y' hx hx' hy hy' := by
    have key : ∀ z : W → F2, Ws.inv j (bcfg Ws.bit z) →
        ∀ q c, Ws.kind j = WLoc.copy q c → z c = 0 := by
      intro z hz q c hk
      have hb : Ws.bit c = true := by
        have := Ws.ok j
        rw [hk] at this
        exact this.2
      have h0 := hz c (Ws.fresh j q c hk)
      simpa [bcfg, hb] using h0
    exact WLoc.cfg_sep (Ws.ok j) hab horth (key x hx) (key x' hx') hy hy'

variable [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit with classical wires** (Gottesman, Section 15.3.1): block-local faults,
every location outside the fault path the ideal gate up to operators diagonal in the bits it
reads, with environments of any type. Without faults the outcome distribution is the ideal
one. -/
noncomputable def noisy : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out :=
  Ws.circuit.noisyCoh Ws.supp Ws.isClassical

/-- **The noise class is not empty**: the ideal circuit is a realization without faults. -/
theorem nonempty_real : Nonempty (Ws.noisy.Real ∅) :=
  ⟨((ChCircuit.trivialLocalRealization Ws.gateLocal Unit fun _ => ()).toAny).toCoh⟩

end WSpec

end HilbertMB
