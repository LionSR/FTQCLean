/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Samples
import FTQCLean.FT.Surface.Trellis.MergeRecord.Sites

/-!
# A joint Pauli symbol at every elementary merge location

The tested bit is the X component of the first port of that
symbol. It is only used as a measured error at a Z-ancilla
readout. All other locations retain their full joint marks.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed

open Marked.Disintegration (sample)
open ToggleLaw

abbrev Symbol := Option Stamp
abbrev Pattern (m T : ℕ) := Location m T → Symbol
abbrev Pairing (m T : ℕ) := Location m T → Symbol × Symbol

def pulse (x : Symbol) : Stamp := x.getD 0
def reports (x : Symbol) := (pulse x).1.1 = 1

instance : DecidablePred reports := fun x => inferInstanceAs (Decidable ((pulse x).1.1 = 1))

noncomputable def physical (z : Pattern m T) : Ledger m T :=
  Merged.draw Marked.support (fun a l => pulse (a l)) z

theorem slot (z : Pattern m T) (e : Location m T) :
    physical z ((table m T).place e).1 ((table m T).place e).2 = pulse (z e) := by
  rw [physical, at_location]
  simp only [Marked.support, mem_filter, mem_univ, true_and]
  cases z e <;> rfl

theorem inactive (z : Pattern m T) (v : Nodes m T) (b : Beat)
    (h : ¬ ∃ e, (table m T).place e = (v, b)) : physical z v b = 0 := by
  unfold physical Merged.draw Plan.draw
  apply ite_eq_right
  intro t
  obtain ⟨e, _, eq⟩ := mem_map.mp t
  exact h ⟨e, eq⟩

def Admits (f : Pairing m T) :=
  ∀ (j : Fin (m + 1)) (i : Fin (T + 1)),
    ¬reports (f (sensor j T i)).1 ∧ reports (f (sensor j T i)).2

variable {w : ℕ} (j : Fin (m + 1)) (hw : w ≤ T + 1)
    (f : Pairing m T) (S : Support m T)

theorem unchanged (i : Fin (T + 1)) (v : Vertex (Data m) (Check m) (SurfaceMergeXCheck m))
    (b : Beat) (h : ¬ (i.val < w ∧ v = port j ∧ b = zBeat last)) :
    atRound (physical (sample f (change (sites j hw) S))) i v b =
      atRound (physical (sample f S)) i v b := by
  let a := frameOrder _ _ _ _ (.inl (i, v))
  change physical _ a b = physical _ a b
  by_cases ha : ∃ e, (table m T).place e = (a, b)
  · obtain ⟨e, eq⟩ := ha
    have ne : e ∉ sites j hw := fun t => h (only j hw i v b e t eq)
    have get (z : Pattern m T) : physical z a b = pulse (z e) := by
      simpa only [eq] using slot z e
    simp [get, sample, Marked.Disintegration.pick, away _ _ ne]
  simp only [inactive _ _ _ ha]

end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
