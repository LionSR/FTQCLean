/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.WaitHistory.Filter
import FTQCLean.FT.Threshold.Steane.WaitHistory.Gate

/-!
# Fixed-record transfer through two resident banks

An absent EC is the identity with a singleton record. A present EC executes
the full six checks. On a retained output of a flagged producer the decoded
normalizer stays at that producer. On delegated outputs the full signed word
stays on the resident wire.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.CNOT
open Steane713.Syndrome.HadamardRect Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.WaitHistory

abbrev Slot := Option EC

def Slot.Raw : Slot → Type
  | none => Unit
  | some _ => ECRaw

instance (s : Slot) : Fintype s.Raw := by cases s <;> dsimp [Slot.Raw] <;> infer_instance

def Slot.out : Slot → Pauli Wire → Pauli Wire
  | none, P => P
  | some h, P => h.out P

noncomputable def Slot.run : (s : Slot) → s.Raw → EndBlock
  | none, _ => .id
  | some h, r => h.branch r

noncomputable def Slot.amp : (s : Slot) → Pauli Wire → s.Raw → ℂ
  | none, _, _ => 1
  | some h, P, r => h.amp P r

theorem Slot.transfer (s : Slot) (r : s.Raw) (P : Pauli Wire) {x : Ket} (hx : x ∈ code.codeSpace) :
    s.run r (act P x) = s.amp P r • act (s.out P) x := by
  cases s with
  | none => exact (one_smul ℂ _).symm
  | some h => exact h.transfer r P hx

theorem Slot.mass (s : Slot) (P : Pauli Wire) : ∑ r, Complex.normSq (s.amp P r) = 1 := by
  cases s with
  | none => change (∑ _ : Unit, Complex.normSq 1) = 1; simp
  | some h => exact h.mass P

abbrev Banks := Bool → Slot
abbrev Banks.Raw (s : Banks) := (s false).Raw × (s true).Raw
def Banks.out (s : Banks) (P : Frames) : Frames := fun b => (s b).out (P b)
noncomputable def Banks.run (s : Banks) (r : s.Raw) := blocks ((s false).run r.1) ((s true).run r.2)
noncomputable def Banks.amp (s : Banks) (P : Frames) (r : s.Raw) :=
  (s false).amp (P false) r.1 * (s true).amp (P true) r.2

theorem Banks.transfer (s : Banks) (r : s.Raw) (P : Frames) {d : State} (hd : d ∈ Encoded) :
    s.run r (applyPair P d) = s.amp P r • applyPair (s.out P) d := by
  apply encoded_ext ((s.run r).comp (applyPair P)) ((s.amp P r) • applyPair (s.out P)) _ hd
  intro x hx y hy
  simp only [LinearMap.comp_apply, applyPair, error_product, Banks.run, blocks_product,
    Slot.transfer _ _ _ hx, Slot.transfer _ _ _ hy, LinearMap.smul_apply]
  funext t
  simp only [Banks.amp, Banks.out, tensorBlock, Pi.smul_apply, smul_eq_mul]
  ring

theorem Banks.mass (s : Banks) (P : Frames) : ∑ r, Complex.normSq (s.amp P r) = 1 :=
  product_mass _ _ ((s false).mass _) ((s true).mass _)

structure Vertex where
  start : Banks
  gate : Gate
  labels : Bool → Label
  trail : Banks

abbrev Vertex.Raw (v : Vertex) := v.start.Raw × v.trail.Raw

noncomputable def Vertex.branch (v : Vertex) (r : v.Raw) :=
  (v.trail.run r.2).comp ((v.gate.physical v.labels).comp (v.start.run r.1))

def Vertex.gated (v : Vertex) (P : Frames) : Frames :=
  v.gate.errors v.labels * v.gate.propagate (v.start.out P)

def Vertex.out (v : Vertex) (P : Frames) := v.trail.out (v.gated P)

noncomputable def Vertex.amp (v : Vertex) (P : Frames) (r : v.Raw) :=
  v.start.amp P r.1 * v.trail.amp (v.gated P) r.2

theorem Vertex.mass (v : Vertex) (P : Frames) : ∑ r, Complex.normSq (v.amp P r) = 1 :=
  product_mass _ _ (v.start.mass P) (v.trail.mass (v.gated P))

def boundary (take : Bool) (Q : Pauli Wire) := if take then canon Q else Q

def normal (take : Bool) (Q : Pauli Wire) : Normal :=
  if take then ⟨(canon Q)⁻¹ * Q, residual_normalizes Q⟩ else 1

theorem split_word (take : Bool) (Q : Pauli Wire) : boundary take Q * (normal take Q).val = Q := by
  cases take <;> simp [boundary, normal]

def Vertex.take (v : Vertex) (own : Bool → Bool) (b : Bool) := v.gate.active b && own b

def Vertex.rest (v : Vertex) (own : Bool → Bool) (P : Frames) : Frames :=
  fun b => boundary (v.take own b) (v.out P b)

def Vertex.noise (v : Vertex) (own : Bool → Bool) (P : Frames) (b : Bool) :=
  normal (v.take own b) (v.out P b)

theorem Vertex.transfer (v : Vertex) (own : Bool → Bool) (r : v.Raw) (P : Frames)
    {d : State} (hd : d ∈ Encoded) :
    v.branch r (applyPair P d) = v.amp P r • applyPair (v.rest own P)
      ((v.gate.logical (v.noise own P)).run d) := by
  have spectator b (hb : v.gate.active b = false) : v.noise own P b = 1 := by
    simp [Vertex.noise, Vertex.take, hb, normal]
  have clean : v.gate.ideal d ∈ Encoded := by
    have eq := v.gate.logical_run (fun _ => 1) (fun _ _ => rfl) d
    change _ = applyPair 1 _ at eq
    rw [pair_one] at eq
    exact eq ▸ (v.gate.logical (fun _ => 1)).preserves hd
  simp only [Vertex.branch, Gate.physical, LinearMap.comp_apply, Banks.transfer _ _ _ hd,
    map_smul, Gate.conjugate, ← pair_mul]
  change _ • v.trail.run r.2 (applyPair (v.gated P) _) = _
  rw [Banks.transfer _ _ _ clean, smul_smul, v.gate.logical_run _ spectator, ← pair_mul]
  have eq : (v.rest own P * fun b => (v.noise own P b).val) = v.out P :=
    funext fun b => split_word _ _
  rw [eq]
  rfl

end Steane713.Syndrome.WaitHistory
