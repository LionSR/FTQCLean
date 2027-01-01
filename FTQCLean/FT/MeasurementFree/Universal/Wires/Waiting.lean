/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.FragGad

/-!
# A waiting wire (Sections 10.1.3, 15.3.1)

Gottesman, Section 10.1.3: a qubit that waits is a location of the circuit. In a circuit with
classical wires the wire that waits is a qubit (`WLoc.idle`) or a bit (`WLoc.hold`). A wait without
fault is the identity on a qubit; on a bit it only destroys the coherences between the values of
the bit.

## Main definitions

* `WLoc.wait bit w`: the location at which only the wire `w` waits.
* `WLoc.IsWait bit k`: the location `k` is a wait of qubits or of bits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 10.1.3, 15.3.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WLoc

variable {W : Type} (bit : W → Bool) (w : W)

/-- **The wire `w` waits**, a qubit or a bit. -/
def wait : WLoc W :=
  if bit w then .hold {w} else .idle {w}

/-- A bit that waits is held. -/
theorem wait_eq_hold {bit : W → Bool} {w : W} (h : bit w = true) : wait bit w = .hold {w} :=
  ite_eq_left h

/-- The waiting wire. -/
theorem supp_wait [DecidableEq W] : (wait bit w).supp = {w} := by
  rw [wait]
  split_ifs <;> rfl

/-- A wait is not a copy of a qubit. -/
theorem wait_ne_copy (q c : W) : wait bit w ≠ .copy q c := by
  rw [wait]
  split_ifs <;> exact fun h => nomatch h

/-- A wait is not the preparation of a magic state. -/
theorem wait_notMem_tFr : wait bit w ∉ (MFGad.tFr : Set (WLoc W)) := by
  rintro ⟨a, ha⟩
  rw [wait] at ha
  split_ifs at ha <;> cases ha

variable [Fintype W] [DecidableEq W]

/-- A waiting wire has a gadget. -/
theorem wait_mem_mfDom : wait bit w ∈ MFGad.mfDom bit := by
  rw [wait]
  split_ifs with h
  · exact ⟨fun v hv => by rwa [mem_singleton.1 hv], fun _ _ e => nomatch e⟩
  · exact ⟨fun v hv => by rwa [mem_singleton.1 hv, ← Bool.not_eq_true], fun _ _ e => nomatch e⟩

/-- **Locations at which wires wait**: qubits, or bits. -/
def IsWait (k : WLoc W) : Prop :=
  (∃ S, k = .idle S) ∨ ∃ S, k = .hold S ∧ ∀ w ∈ S, bit w = true

omit [Fintype W] [DecidableEq W] in
/-- A waiting wire waits. -/
theorem isWait_wait : IsWait bit (wait bit w) := by
  rw [wait]
  split_ifs with h
  · exact Or.inr ⟨_, rfl, fun v hv => by rwa [mem_singleton.1 hv]⟩
  · exact Or.inl ⟨_, rfl⟩

variable {bit}

/-- **A wait without fault**: its operators are diagonal, and depend only on the values of the bits
that wait. -/
theorem IsWait.exists_diagonal {k : WLoc W} (h : IsWait bit k) (a : k.fam.idx) :
    ∃ d : (W → F2) → ℂ, k.fam.op a = diagonal d ∧
      ∀ x x', (∀ w ∈ k.supp, bit w = true → x w = x' w) → d x = d x' := by
  rcases h with ⟨S, rfl⟩ | ⟨S, rfl, hS⟩
  · exact ⟨fun _ => 1, (Matrix.one_mul _).trans ((projOn_empty a).trans diagonal_one.symm),
      fun _ _ _ => rfl⟩
  · change Lab S at a
    refine ⟨fun σ => if labOf S σ = a then 1 else 0, Matrix.one_mul _, fun x x' hx => ?_⟩
    have : labOf S x = labOf S x' := labOf_eq_labOf_iff.2 fun v hv => hx v hv (hS v hv)
    simp only [this]

end WLoc

end HilbertMB
