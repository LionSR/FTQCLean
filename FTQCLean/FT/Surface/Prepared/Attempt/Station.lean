/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Attempt.Load

/-!
# A Bell terminal accepting actual input vectors

The two supplies can be arbitrary normalized vectors. Completeness
does not depend on successful preparation. For specified input frames,
the chronological circuit agrees with the shifted comparison
on every pair of destructive words, up to a unit scalar.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Bell (Pulse Marks)
open Initialization (Block)

structure Station (P : Type) [Fintype P] [DecidableEq P] where
  base : Bell.Draw P
  plus : Block P
  zero : Block P

namespace Station

variable {P : Type} [Fintype P] [DecidableEq P] (s : Station P)
    (c : Bell.Mask P → Bell.Mask P)

noncomputable def terminal (r : Bell.Mask P) :=
  pa s.base.feedback * (pa (c r + r) * s.base.measure s.plus.ket s.zero.ket r)

theorem tp : Kraus.IsTP (s.terminal c) :=
  tp_correct (tp_correct (s.base.measure_tp s.plus.unit s.zero.unit)
    (A := fun r => pa (c r + r)) (fun _ => Bell.pa_iso _)) (fun _ => Bell.pa_iso s.base.feedback)

open Bell.Native in
noncomputable def native (f : P → Pulse → Stamp) (r : Bell.Mask P) :=
  let e := c r + r
  let U := Bell.loadPair s.plus.ket s.zero.ket
  let V := noise f .read * (noise f .consume * (mix P *
    (noise f .create * (make P * noise f .load)))) * U
  single (atWire f .feedback .output) *
    (single (fun i => (e.1 i, e.2 i)) * (destroy r * V))

theorem native_eq (f : P → Pulse → Stamp) (r : Bell.Mask P) (h : s.base = Bell.packet f) :
    s.native c f r = s.terminal c r := by
  have a : Bell.Native.make P = Bell.perm Bell.create :=
    Matrix.ext fun y x => (Bell.Native.first y x).symm
  have b : Bell.Native.mix P = Bell.perm Bell.consume :=
    Matrix.ext fun y x => (Bell.Native.second y x).symm
  have e : Bell.Native.destroy r = Bell.read r :=
    Matrix.ext fun y x => (Bell.Native.measure r y x).symm
  unfold native terminal
  simp only [← Bell.Native.noise_eq, ← Bell.Native.single_eq, a, b, e, h]
  rfl

def Loaded (u v : (P → F2) → ℂ) (d : Bell.Draw P) :=
  ∃ a b, Scanned.Phase s.plus.ket (pa a *ᵥ u) ∧ Scanned.Phase s.zero.ket (pa b *ᵥ v) ∧
    d = Input.carry s.base a b

variable {s} {u v : (P → F2) → ℂ} {d : Bell.Draw P}

theorem Loaded.same (h : s.Loaded u v d) (r : Bell.Mask P) :
    Scanned.Phase (s.terminal c r) (pa d.feedback * (pa (c r + r) * d.measure u v r)) := by
  obtain ⟨a, b, hp, hz, rfl⟩ := h
  exact (Scanned.Phase.refl _).mul ((Scanned.Phase.refl _).mul
    ((Scanned.Phase.refl _).mul (Input.prepare s.base a b hp hz)))

end Station

namespace Input

variable {P : Type} {f g : P → Pulse → Stamp} {a b : Bell.Mask P}

def Added (f g : P → Pulse → Stamp) (a b : Bell.Mask P) : Prop :=
  ∀ i, g i .plus = f i .plus + ((a.1 i, a.2 i), 0) ∧
    g i .zero = f i .zero + ((b.1 i, b.2 i), 0) ∧
    ∀ t : Pulse, t ≠ .plus → t ≠ .zero → g i t = f i t

theorem Added.packet (h : Added f g a b) :
    Bell.packet g = carry (Bell.packet f) a b := by
  have eq : g = fun i t =>
      if t = .plus then f i t + ((a.1 i, a.2 i), 0)
      else if t = .zero then f i t + ((b.1 i, b.2 i), 0) else f i t := by
    funext i t
    by_cases ht : t = .plus
    · subst t
      exact (h i).1
    by_cases hz : t = .zero
    · subst t
      exact (h i).2.1
    rw [ite_eq_right ht, ite_eq_right hz]
    exact (h i).2.2 t ht hz
  rw [eq]
  simp [Bell.packet, carry, incoming, Bell.layer, funext_iff]

end Input

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
