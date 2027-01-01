/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Sites

/-!
# The support involution really implements the paired circuit

Only the indicated gate slots change. Every idle, controlled
gate, other ancilla and later readout keeps its existing mark.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

open ToggleLaw

variable (j₀ : Fin (m + 1)) {w : ℕ} (hw : w ≤ T + 1) (S : Support m T) (i : Fin (T + 1))

private theorem branch {a b : Prop} {d : Decidable a} {e : Decidable b}
    {x y : Stamp} (h : a ↔ b) : @ite Stamp a d x y = @ite Stamp b e x y :=
  @ite_cond_congr Stamp a b d e x y (propext h)

theorem rest (v : Vertex (Data m) (Check m) (SurfaceMergeXCheck m))
    (b : Beat) (h : ¬ (i.val < w ∧ v = port j₀ ∧ b = zBeat last)) :
    atRound (ledger (change (sites j₀ hw) S)) i v b = atRound (ledger S) i v b := by
  have e (l : Location m T)
      (eq : (table m T).place l = (frameOrder _ _ _ _ (.inl (i, v)), b)) :
      l ∉ sites j₀ hw := fun hl => h (only j₀ hw i v b l hl eq)
  have same : (frameOrder _ _ _ _ (.inl (i, v)), b) ∈
      (change (sites j₀ hw) S).map (table m T).place ↔
      (frameOrder _ _ _ _ (.inl (i, v)), b) ∈ S.map (table m T).place := by
    simp only [mem_map]
    exact exists_congr fun l => and_congr_left fun eq => away _ _ (e l eq)
  simp only [atRound, ledger, Merged.draw, Plan.draw, Reservation.path, id_eq]
  exact branch same

theorem changed (hi : i.val < w) :
    atRound (ledger (change (sites j₀ hw) S)) i (port j₀) (zBeat last) =
      atRound (ledger S) i (port j₀) (zBeat last) + xStamp := by
  rw [measured, measured]
  have z := here _ S (inside j₀ hw i hi)
  by_cases e : sensor j₀ T i ∈ S
  · rw [ite_eq_right (mt z.mp (not_not.mpr e)), ite_eq_left e]
    rfl
  rw [ite_eq_left (z.mpr e), ite_eq_right e, zero_add]

theorem toggled :
    atRound (ledger (change (sites j₀ hw) S)) i =
      toggle (early j₀ w i) (atRound (ledger S) i) := by
  funext v b
  have basic := rest j₀ hw S i v b
  rcases v with q|c|x
  · exact basic (by simp [port])
  · rcases b with _ | (_|a|u) | a
    · exact basic (by simp [zBeat])
    · exact basic (by simp [zBeat, last])
    · exact basic (by simp [zBeat, last])
    · cases u
      by_cases hi : i.val < w
      · by_cases ec : c = atRow j₀
        · subst c
          simp only [toggle, early, hi, ↓reduceIte, unitRow, Pi.single_eq_same]
          exact changed j₀ hw S i hi
        rw [basic (by simp [port, ec])]
        simp [toggle, early, hi, unitRow, ec, last, zBeat]
      rw [basic (by simp [hi])]
      simp [toggle, early, hi, last, zBeat]
    exact basic (by simp [zBeat])
  exact basic (by simp [port])

theorem pair : Paired j₀ w (ledger S) (ledger (change (sites j₀ hw) S)) := by
  intro j
  rw [toggled]
  exact response _ _ _

end LatticeSurgery.Seam.Parallel.Merged.Deadline
