/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeNeighborhood

/-!
# An unconditional fault-spread certificate for a two-basis scan

We use the same fixed neighborhood for X and Z. A physical fault may hit
many different effective slots. All slots in the certificate are specified
before drawing faults, so a decoder or a controller can use the resulting
joint history without a conditional noise assumption.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

/-- An effective slot has a bounded, symmetric set of candidate origins.
The values are computed from the actual Pauli marks at elementary locations. -/
structure Plan (V : Type) where
  pool : V → Finset V
  center : ∀ v, v ∈ pool v
  symm : ∀ {v w}, v ∈ pool w → w ∈ pool v
  size : ∀ v, #(pool v) ≤ 17
  values : (V → Beat → Stamp) → V → F2 × F2
  vanishes : ∀ f v, (∀ w ∈ pool v, ∀ t, f w t = 0) → values f v = 0

namespace Round

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
variable [DecidableEq P] [DecidableEq Z] [DecidableEq X]

variable (R : Round P Z X) (f : Pattern P Z X)

private theorem nearZ {q : P} {c : Z} (h : R.sz.check c q ≠ 0) :
    Sum.inr (Sum.inl c) ∈ R.near (.inl q) := by
  simp [near, neighbors, h]

private theorem nearX {q : P} {c : X} (h : R.sx.check c q ≠ 0) :
    Sum.inr (Sum.inr c) ∈ R.near (.inl q) := by
  simp [near, neighbors, h]

private theorem no_data (v : Vertex P Z X) (h : ∀ w ∈ R.disk v, ∀ t, f w t = 0)
    (q : P) (k : Sum.inl q ∈ R.near v) :
    R.sz.Clear (zDraw f) q ∧ R.sx.Clear (xDraw f) q := by
  have z := h _ (R.near_disk k (R.center _))
  exact ⟨⟨fun t => z (zBeat t), fun _ e t => h _ (R.near_disk k (R.nearZ e)) (zBeat t)⟩,
    ⟨fun t => z (xBeat t), fun _ e t => h _ (R.near_disk k (R.nearX e)) (xBeat t)⟩⟩

theorem vanishes (v : Vertex P Z X) (h : ∀ w ∈ R.disk v, ∀ t, f w t = 0) :
    R.effective f v = 0 := by
  have z := h v (R.disk_self v)
  have d := R.no_data f v h
  rcases v with q|c|c
  · obtain ⟨a, b⟩ := d q (R.center _)
    obtain ⟨h₁, h₂⟩ := R.sz.data_clear _ q a
    obtain ⟨h₃, h₄⟩ := R.sx.data_clear _ q b
    simp [effective, dataX, dataZ, scanX, scanZ, beforeX, beforeZ, z, h₁, h₂, h₃, h₄]
  · have a := R.sz.flip_clear (zDraw f) c (fun t => z (zBeat t))
      (fun q e => (d q (R.near_symm (R.nearZ e))).1)
    have b : (R.sz.check *ᵥ (R.sx.frame (xDraw f)).z) c = 0 := by
      apply sparse_zero
      intro q e
      exact (R.sx.data_clear _ q (d q (R.near_symm (R.nearZ e))).2).2
    simp [effective, zFlip, a, b]
  · have a := R.sx.flip_clear (xDraw f) c (fun t => z (xBeat t))
      (fun q e => (d q (R.near_symm (R.nearX e))).2)
    simp [effective, xFlip, a]

noncomputable def plan : Plan (Vertex P Z X) where
  pool := R.disk
  center := R.disk_self
  symm := R.disk_symm
  size := R.disk_card
  values := R.effective
  vanishes := R.vanishes

end Round

end LatticeSurgery.Seam.Parallel.Memory.Extraction
