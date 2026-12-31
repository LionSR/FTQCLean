/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceInitDiagonal

/-!
# One physical location per transpose orbit

Fixed points carry single-qubit phase gates. Each two-point
orbit has one CZ and one pair of output Pauli marks. The choice
of the first leg is fixed by the ordering of qubits.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceUniversal SurfaceDual PatchRegister FoldTransversal

namespace Fold

variable {m : ℕ}

noncomputable def rank (u : SurfaceQubit m) := Fintype.equivFin _ u

def lead (u : SurfaceQubit m) := rank u ≤ rank (tau m u)

noncomputable instance (m : ℕ) : DecidablePred (lead (m := m)) := fun u =>
  inferInstanceAs (Decidable (rank u ≤ rank (tau m u)))

abbrev Site (m : ℕ) := {u : SurfaceQubit m // lead u}

theorem partner (u : SurfaceQubit m) (h : ¬ lead u) : lead (tau m u) := by
  unfold lead at *
  rw [F2.vec_add_self]
  exact le_of_not_ge h

noncomputable def owner (u : SurfaceQubit m) : Site m :=
  if h : lead u then ⟨u, h⟩ else ⟨tau m u, partner u h⟩

theorem left (i : Site m) : owner i.val = i := by rw [owner, dite_eq_left i.property]

theorem same (u : SurfaceQubit m) : owner (tau m u) = owner u := by
  by_cases h : lead u
  · by_cases k : lead (tau m u)
    · apply Subtype.ext
      rw [owner, owner, dite_eq_left h, dite_eq_left k]
      unfold lead at k
      rw [F2.vec_add_self] at k
      exact (Fintype.equivFin _).injective (le_antisymm k h)
    rw [owner, owner, dite_eq_left h, dite_eq_right k]
    exact Subtype.ext (F2.vec_add_self _)
  rw [owner, owner, dite_eq_left (partner u h), dite_eq_right h]

theorem wires (u : SurfaceQubit m) (i : Site m) :
    owner u = i ↔ u = i.val ∨ u = tau m i.val := by
  constructor
  · rintro rfl
    unfold owner
    split
    · exact Or.inl rfl
    exact Or.inr (F2.vec_add_self u).symm
  rintro (rfl|rfl)
  · exact left i
  rw [same, left]

theorem footprint (i : Site m) :
    univ.filter (fun u => owner u = i) = {i.val, tau m i.val} := by
  ext u
  simp [wires]

def part (x : PatchWord m) (u : SurfaceQubit m) :=
  FoldTransversal.lift (x u) * FoldTransversal.lift (x (tau m u)) +
    F2.toPhase (minus m u * x u)

def localPhase (i : Site m) (x : PatchWord m) : ZMod 4 :=
  if i.val = tau m i.val then
    if minus m i.val = 1 then -FoldTransversal.lift (x i.val)
    else FoldTransversal.lift (x i.val)
  else 2 * FoldTransversal.lift (x i.val) * FoldTransversal.lift (x (tau m i.val))

theorem off {u : SurfaceQubit m} (h : u ≠ tau m u) : minus m u = 0 := by
  rcases u with a|⟨i, j⟩
  · rfl
  have e : i ≠ j := fun k => h (by subst j; rfl)
  simp [minus, e]

theorem local_eq (x : PatchWord m) (i : Site m) :
    localPhase i x = ∑ u ∈ univ.filter (fun u => owner u = i), part x u := by
  rw [footprint, localPhase]
  split
  · rename_i h
    rw [← h, insert_eq_of_mem (mem_singleton_self _), sum_singleton, part, ← h]
    rcases F2.eq_zero_or_eq_one (minus m i.val) with e|e <;>
      rcases F2.eq_zero_or_eq_one (x i.val) with t|t <;> rw [e, t] <;> decide
  · rename_i h
    have k : tau m i.val ≠ tau m (tau m i.val) := (tau m).injective.ne h
    rw [sum_insert (by simpa using h), sum_singleton, part, part, off h, off k, F2.vec_add_self,
      zero_mul, zero_mul, map_zero, add_zero, add_zero]
    ring

theorem sum_eq (x : PatchWord m) : (∑ i : Site m, localPhase i x) = q x := by
  simp_rw [local_eq]
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
  simp only [part, sum_add_distrib, q, foldPhase, foldQ, dotProduct, map_sum]

end Fold

end LatticeSurgery.Seam.Parallel.Initialization
