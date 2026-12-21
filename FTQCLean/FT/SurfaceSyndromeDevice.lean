/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeWiring
import FTQCLean.FT.SurfaceSyndromeIncrease

/-!
# The memory port of every protected instruction

A command or a spectator row is assembled before the controller chooses
its action. The gate implementation and standalone pair recovery are the
physical repeated circuits. The device stores their equivalent Kraus
representatives for composition with the existing instrument compiler.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register.Factory

variable {Ω V : Type} {m : ℕ}

noncomputable def instruction (m : ℕ) : Plan (Layout.Instruction m) :=
  (Plan.direct _).sum (((pairRound m).series m).sum (Plan.direct _))

abbrev DeviceDraw (m : ℕ) := Seed (Layout.Instruction m) m

namespace DeviceDraw

variable (s : DeviceDraw m)

def memory : MemoryDraw m m := fun v => s.stamp (.inr (.inl v))

noncomputable def seam : Finset (Operation m m) := univ.filter fun u => s.enabled (.inl u)

def flips : Finset (SurfaceQubit m) :=
  univ.filter fun q => (s.stamp (.inr (.inr q)) single).1.1 ≠ 0

noncomputable def device : Device m where
  merge := Layout.clip (s.merge (Layout.anchor (.refl _))) (seam s)
  memory := MemoryDraw.induced (memory s)
  flips := flips s

theorem pair : Represents (MemoryDraw.circuit (memory s)) (device s).memory.step.op :=
  MemoryDraw.represents _

theorem recover {n : ℕ} (i j : Fin n) :
    Represents (MemoryDraw.recover (memory s) i j) ((device s).memory.recover i j) :=
  MemoryDraw.recover_eq _ _ _

theorem gate {n : ℕ} (g : Gate) (i j : Fin n) :
    Represents (MemoryDraw.gate (memory s) g i j) ((device s).memory.applyGate g i j) :=
  MemoryDraw.gate_eq _ _ _ _

end DeviceDraw

namespace Labels

variable [Fintype V] [DecidableEq V]
variable (L : Labels Ω V m) (path : Ω → Finset (V × Beat)) (A : Plan V)
variable (e : Layout.Instruction m ↪ V)

noncomputable def wired := Layout.port (L.projected path A)
  (Raw.Idle.values (L.projected path A) (L.values path A)) e

theorem memory_eq (h : (instruction m).Part A e) (ω : Ω) :
    (L.wired path A e).mem ω =
      MemoryDraw.induced (DeviceDraw.memory ((L.seed path ω).part e)) := by
  change (⟨Layout.active (L.projected path A ω) (Layout.memoryX.trans e) ((L.values path A).x ω),
    Layout.active (L.projected path A ω) (Layout.memoryZ.trans e)
      ((L.values path A).z ω)⟩ : Fault m m) = _
  rw [selectedX, selectedZ]
  unfold Plan.Part at h
  simp only [Function.Embedding.trans_apply, h]
  rfl

theorem seam_eq (h : (instruction m).Part A e) (ω : Ω) :
    (L.wired path A e).loc ω = DeviceDraw.seam ((L.seed path ω).part e) := by
  have a : (Plan.direct (Operation m m)).Part A ((Layout.left _ _).trans e) :=
    (Plan.partLeft _ _).trans h
  ext u
  change u ∈ Layout.active (L.projected path A ω) ((Layout.left _ _).trans e) (fun _ => true) ↔ _
  simp only [Layout.active, mem_filter, mem_univ, true_and, and_true, L.direct path A _ a,
    DeviceDraw.seam]
  rfl

theorem flips_eq (ω : Ω) :
    (L.wired path A e).flips ω = DeviceDraw.flips ((L.seed path ω).part e) := by
  ext q
  change q ∈ Layout.active (L.projected path A ω) (Layout.readSlot.trans e)
    ((L.values path A).read ω) ↔ _
  simp only [Layout.active, mem_filter, mem_univ, true_and, values, decide_eq_true_eq,
    DeviceDraw.flips]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra k
  have z := L.stamp_zero path A k
  exact h (congrArg (fun a : Stamp => a.1.1) z)

theorem hardware_eq (h : (instruction m).Part A e) (ω : Ω) :
    hardware (L.wired path A e) ω = DeviceDraw.device ((L.seed path ω).part e) := by
  have a : (L.wired path A e).merge ω =
      Layout.clip (L.merge ω (Layout.anchor e)) ((L.wired path A e).loc ω) := rfl
  rw [hardware, a, L.memory_eq path A e h, L.seam_eq path A e h, L.flips_eq]
  rfl

end Labels

end LatticeSurgery.Seam.Parallel.Memory.Extraction
