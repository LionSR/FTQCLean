/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Last

/-!
# Common clock inside a pair operation

The first data entry is the transversal gate, fresh seam or idle.
Each repeated scan has a data entry and twenty matching or boundary
layers. At the last data wait the bridge can be read. The next
five layers cover the terminal, including its final feedback or
destructive read. Both outputs of a CNOT have the same time.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Memory.Extraction (Beat Moment Round clock clock_length clock_perm)
open Bell (Pulse)
open Bell.Native (Wire owner)

abbrev When (T : ℕ) := Moment T ⊕ Bell.Native.Stage

def terminal : List Bell.Native.Stage := [.load, .create, .consume, .read, .feedback]

def timeline (T : ℕ) : List (When T) :=
  (Memory.Extraction.clock T).map Sum.inl ++ terminal.map Sum.inr

def scan (T : ℕ) := (T + 1) * 21 + 1
def span (T : ℕ) := scan T + 5

theorem timeline_length (T : ℕ) : (timeline T).length = span T := by
  rw [timeline, List.length_append, List.length_map, List.length_map, clock_length]
  rfl

theorem timeline_nodup (T : ℕ) : (timeline T).Nodup := by
  have a := (clock_perm T).nodup_iff.mpr (nodup_toList _)
  have b : terminal.Nodup := by decide
  exact List.nodup_append.mpr ⟨a.map Sum.inl_injective, b.map Sum.inr_injective, by
    intro i hi
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
    simp⟩

theorem covered {T : ℕ} (x : When T) : x ∈ timeline T := by
  cases x with
  | inl t =>
    have h : t ∈ Memory.Extraction.clock T := (clock_perm T).mem_iff.mpr (by simp)
    simp [timeline, h]
  | inr t => cases t <;> simp [timeline, terminal]

def stage : Pulse → Bell.Native.Stage
  | .waitInput | .plus | .zero => .load
  | .waitFirst | .create => .create
  | .consume | .waitNext => .consume
  | .readX | .readZ | .waitOutput => .read
  | .feedback => .feedback

theorem at_stage : ∀ d w p b, owner d w = some (p, b) → stage p = d := by decide

theorem present : ∀ p, ∃ w, owner (stage p) w = some (p, false) := by decide

theorem last (T : ℕ) :
    timeline T = (Memory.Extraction.clock T).map Sum.inl ++
      [.inr .load, .inr .create, .inr .consume, .inr .read, .inr .feedback] := rfl

theorem phase_time (T : ℕ) :
    ∃ xs : List (When T), xs.length = scan T ∧
      timeline T = xs ++ [.inr .load, .inr .create, .inr .consume, .inr .read,
        .inr .feedback] ∧ xs.length + 4 + 1 = span T := by
  refine ⟨(Memory.Extraction.clock T).map Sum.inl, ?_, rfl, ?_⟩ <;>
    rw [List.length_map, clock_length] <;> rfl

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
