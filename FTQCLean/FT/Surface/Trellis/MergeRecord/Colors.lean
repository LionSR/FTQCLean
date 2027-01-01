/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Alphabet
import FTQCLean.FT.Surface.Trellis.MergeRecord.Stripped
import FTQCLean.FT.Surface.Trellis.MergeRecord.Flip

/-!
# Changing one Bernoulli row of a marked physical circuit

Off the chosen row the full multi-port stamp is unchanged. On
the row the normalized stamp is exactly the symbol of the binary
readout channel. Every other mark is retained. None of the other locations
needs to be clean.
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

noncomputable def normalized (f : Pairing m T) (S : Support m T) :=
  simple (physical (sample f S))

variable (f : Pairing m T) (h : Admits f) (S : Support m T)

include h in
theorem sensor_eq (j : Fin (m + 1)) (i : Fin (T + 1)) :
    atRound (normalized f S) i (port j) (zBeat last) =
      atRound (ledger S) i (port j) (zBeat last) := by
  rw [normalized, simple_round, measured]
  let e := sensor j T i
  have bit : (pulse (sample f S e)).1.1 = if e ∈ S then 1 else 0 := by
    simp only [sample, Marked.Disintegration.pick]
    by_cases a : e ∈ S
    · rw [ite_eq_left a, ite_eq_left a]
      exact (h j i).2
    rw [ite_eq_right a, ite_eq_right a]
    exact (F2.eq_zero_or_eq_one _).resolve_right (h j i).1
  have s : atRound (physical (sample f S)) i (port j) (zBeat last) =
      pulse (sample f S e) := slot _ e
  change (((atRound _ i (port j) (zBeat last)).1.1, 0), 0) =
    if e ∈ S then xStamp else 0
  rw [s, bit]
  split <;> rfl

variable {w : ℕ} (j : Fin (m + 1)) (hw : w ≤ T + 1)

theorem preserved (i : Fin (T + 1))
    (v : Vertex (Data m) (Check m) (SurfaceMergeXCheck m)) (b : Beat)
    (a : ¬ (i.val < w ∧ v = port j ∧ b = zBeat last)) :
    atRound (normalized f (change (sites j hw) S)) i v b = atRound (normalized f S) i v b := by
  rw [normalized, normalized, simple_round, simple_round]
  have u := unchanged j hw f S i v b a
  rcases v with x | c | x
  · exact u
  · rcases b with _ | (_|t|s) | t
    · exact u
    · exact u
    · exact u
    · cases s
      simp only [reduceZ]
      exact congrArg (fun p : Stamp => ((p.1.1, 0), 0)) u
    exact u
  exact u

include h in
theorem paired : Paired j w (normalized f S) (normalized f (change (sites j hw) S)) := by
  intro i
  suffices x : atRound (normalized f (change (sites j hw) S)) i =
      toggle (early j w i) (atRound (normalized f S) i) by
    rw [x]
    exact response _ _ _
  funext v b
  have basic := preserved f S j hw i v b
  rcases v with q|c|x
  · exact basic (by simp [port])
  · rcases b with _ | (_|a|u) | a
    · exact basic (by simp [zBeat])
    · exact basic (by simp [zBeat, last])
    · exact basic (by simp [zBeat, last])
    · cases u
      by_cases hi : i.val < w
      · by_cases ec : c = atRow j
        · subst c
          simp only [toggle, early, hi, ↓reduceIte, unitRow, Pi.single_eq_same]
          change atRound _ i (port j) (zBeat last) = atRound _ i (port j) (zBeat last) + xStamp
          rw [sensor_eq _ h, sensor_eq _ h, changed j hw S i hi]
        rw [basic (by simp [port, ec])]
        simp [toggle, early, hi, unitRow, ec, last, zBeat]
      rw [basic (by simp [hi])]
      simp [toggle, early, hi, last, zBeat]
    exact basic (by simp [zBeat])
  exact basic (by simp [port])

end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
