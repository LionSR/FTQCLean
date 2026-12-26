/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeNoise

/-!
# Elementary times inside one repeated extraction region

Order a scan by preparation, its eight matching layers, and readout.
The basis changes on data may run alongside preparation and readout on
the other wires. The entry addresses can carry the preceding gate or
preparation. Only the final data wait follows the last noisy pair. This
clock excludes the terminal ideal operations and classical processing.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

def pulses : List Pulse := first :: order.reverse.map link ++ [last]

def beats : List Beat := single :: pulses.map zBeat ++ pulses.map xBeat

theorem beats_perm : beats.Perm (univ : Finset Beat).toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · decide
  · exact nodup_toList _
  · ext b
    have h (a : Pulse) : a ∈ pulses := by
      rcases a with _|t|_
      · simp [pulses, first]
      · have h : t ∈ order := order_perm.mem_iff.mpr (by simp)
        simp [pulses, link, h]
      · simp [pulses, last]
    rcases b with _|a|a
    · simp [beats, single]
    · simp [beats, zBeat, h]
    · simp [beats, xBeat, h]

abbrev Moment (T : ℕ) := (Fin (T + 1) × Beat) ⊕ Unit

def clock (T : ℕ) : List (Moment T) :=
  ((List.finRange (T + 1) ×ˢ beats).map Sum.inl) ++ [.inr ()]

theorem clock_length (T : ℕ) : (clock T).length = (T + 1) * 21 + 1 := by
  simp only [clock, List.length_append, List.length_map, List.length_product, List.length_finRange,
    beats_perm.length_eq, length_toList, card_univ, beat_count, List.length_singleton]

theorem clock_perm (T : ℕ) : (clock T).Perm (univ : Finset (Moment T)).toList := by
  classical
  apply List.perm_of_nodup_nodup_toFinset_eq
  · have hb := beats_perm.nodup_iff.mpr (nodup_toList _)
    exact List.nodup_append.mpr
      ⟨((List.nodup_finRange _).product hb).map Sum.inl_injective,
        by simp, by simp⟩
  · exact nodup_toList _
  · ext b
    have hb (a : Beat) : a ∈ beats := beats_perm.mem_iff.mpr (by simp)
    rcases b with ⟨i, a⟩|_ <;> simp [clock, hb]

namespace Scan

variable {P C : Type} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]
variable (S : Scan P C) (f : Draw P C)

noncomputable def forward (ts : List Color) :=
  ts.foldl (fun M t => Frame.noise (S.hit f (link t)) * (S.couple t * M))
    (Frame.noise (S.hit f first) * S.start)

theorem forward_eq (ts : List Color) : S.forward f ts.reverse = S.circuit f ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold forward at *
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, circuit]

theorem chronological (s : C → F2) :
    S.record f s = S.finish s * (Frame.noise (S.hit f last) * S.forward f order.reverse) := by
  rw [forward_eq, record]

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
