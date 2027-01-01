/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Visible

/-!
# A data correction cannot cheaply remove an interior defect

Every ordinary row of a deep, isolated syndrome costs at least
one report mark. If another row is present, its full discrepancy
is charged in addition. This is a deterministic bound.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
  {T : ℕ} (H : Matrix Q P F2) (r : Fin (T + 1) → Q → F2)
    (b : ℕ) (i : Fin (T + 2))
    (u : Q → F2)

def Deep : Prop :=
  ∀ x : P → F2, hammingNorm x ≤ b + 1 → H *ᵥ x ≠ u

noncomputable def normal := (visible T i.val b).filter fun j => adjusted H r b i j = u

theorem normal_sub : normal H r b i u ⊆ visible T i.val b := filter_subset _ _

theorem within : normal H r b i u ⊆ univ.filter fun j : Fin (T + 1) => i.val ≤ j.val :=
  fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (normal_sub H r b i u h)).2.1⟩

theorem unit_bill (h : hammingNorm u = 1)
    (zero : ∀ j ∈ visible T i.val b, adjusted H r b i j = u ∨ adjusted H r b i j = 0) :
    work i.val (look H r b i.val) + readCost i.val (look H r b i.val) ≤
      (normal H r b i u).card := by
  have e := estimate H r b i 0
  simp only [hammingNorm_zero, Matrix.mulVec_zero, zero_add, add_zero] at e
  refine e.trans_eq ?_
  rw [normal, card_filter]
  refine sum_congr rfl fun j hj => ?_
  by_cases hu : adjusted H r b i j = u
  · rw [ite_eq_left hu, hu, h]
  rw [ite_eq_right hu, (zero j hj).resolve_left hu, hammingNorm_zero]

variable (deep : Deep H b u)
    (cheap : work i.val (look H r b i.val) ≤ b + 1)
include deep cheap

theorem lower_row (j : Fin (T + 1)) (hj : j ∈ normal H r b i u) :
    1 ≤ hammingNorm (flip (look H r b i.val) j) := by
  apply weight_one
  rw [forecast H r b i _ (normal_sub H r b i u hj), (mem_filter.mp hj).2]
  intro h
  have d := deep _ ((moved_le i.val (look H r b i.val) j.castSucc).trans cheap)
  exact d (add_left_cancel (h.trans (F2.vec_add_self u).symm))

theorem lower :
    (normal H r b i u).card ≤ readCost i.val (look H r b i.val) := by
  have a : (normal H r b i u).card ≤
      ∑ l ∈ normal H r b i u, hammingNorm (flip (look H r b i.val) l) := by
    simpa using sum_le_sum (lower_row H r b i u deep cheap)
  exact a.trans (sum_le_sum_of_subset (within H r b i u))

theorem lower_at (j : Fin (T + 1)) (hj : j ∈ visible T i.val b)
    (extra : adjusted H r b i j ≠ u) :
    (normal H r b i u).card + hammingNorm (flip (look H r b i.val) j) ≤
      readCost i.val (look H r b i.val) := by
  let S := normal H r b i u
  have out : j ∉ S := fun h => extra (mem_filter.mp h).2
  have sub : insert j S ⊆ univ.filter fun l : Fin (T + 1) => i.val ≤ l.val :=
    insert_subset (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩) (within H r b i u)
  have a : (normal H r b i u).card ≤
      ∑ l ∈ normal H r b i u, hammingNorm (flip (look H r b i.val) l) := by
    simpa using sum_le_sum (lower_row H r b i u deep cheap)
  refine le_trans ?_ (sum_le_sum_of_subset (f := fun l => hammingNorm
    (flip (look H r b i.val) l)) sub)
  rw [sum_insert out, add_comm]
  exact Nat.add_le_add_left a _

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
