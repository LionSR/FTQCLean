/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.FoldTransversal
import FTQCLean.FT.Surface.Initialization.Packet

/-!
# The folded phase on the square hypergraph product patch

Transpose both square arrays. Diagonal sites in the larger square
receive S, and those in the smaller square receive its inverse.
Every other pair receives CZ. The phases on each X generator
cancel between the two diagonal sites, including at the edges.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceUniversal SurfaceDual PatchRegister FoldTransversal

namespace Fold

variable {m : ℕ}

def tau (m : ℕ) : Equiv.Perm (SurfaceQubit m) :=
  ⟨trq, trq, trq_involutive, trq_involutive⟩

theorem twice (x : SurfaceQubit m) : tau m (tau m x) = x := trq_involutive x

def minus (m : ℕ) : SurfaceQubit m → F2 :=
  Sum.elim 0 fun u => if u.1 = u.2 then 1 else 0

def q (x : PatchWord m) := foldPhase (tau m) (minus m) x

theorem dual (m : ℕ) : IsZXDual (surfaceCode m) (tau m) := by
  intro x
  refine ⟨fun hx => trq_mem_C_X (openRepCheck m) hx, ?_⟩
  intro h
  have a := trq_mem_C_Z (openRepCheck m) h
  change x ∘ tau m ∘ tau m ∈ (surfaceCode m).C_X at a
  simpa [Function.comp_def, twice] using a

theorem lift_if {p : Prop} [Decidable p] (a : F2) :
    FoldTransversal.lift (if p then a else 0) = if p then FoldTransversal.lift a else 0 := by
  split <;> simp

theorem on_row (i : Fin m) (j : Fin (m + 1)) :
    q ((SurfaceGrowth.HX m m).row (i, j)) = 0 := by
  have e : foldQ (tau m) ((SurfaceGrowth.HX m m).row (i, j)) =
      2 * FoldTransversal.lift (openRepCheck m i j) := by
    simp only [foldQ, Fintype.sum_sum_type, Fintype.sum_prod_type, tau, Equiv.coe_fn_mk, trq,
      Sum.map_inl, Sum.map_inr, Prod.swap_prod_mk, Matrix.row, SurfaceGrowth.HX,
      hgpHX_apply_inl, hgpHX_apply_inr, lift_if, ite_mul, mul_ite, mul_zero, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_ite_eq, mem_univ, ↓reduceIte, sum_const_zero]
    rcases F2.eq_zero_or_eq_one (openRepCheck m i j) with h|h <;> rw [h] <;> decide
  have f : minus m ⬝ᵥ (SurfaceGrowth.HX m m).row (i, j) = openRepCheck m i j := by
    simp only [minus, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.row,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, SurfaceGrowth.HX, hgpHX_apply_inr,
      ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte, sum_const_zero, zero_add]
  rw [q, foldPhase, e, f, two_mul_lift, ← map_add, CharTwo.add_self_eq_zero, map_zero]

theorem on_stab (x : PatchWord m) (h : x ∈ (surfaceCode m).C_X) : q x = 0 :=
  foldPhase_eq_zero_of_span twice (dual m) (s := Set.range (SurfaceGrowth.HX m m).row)
    rfl (fun _ ⟨⟨i, j⟩, e⟩ => e ▸ on_row i j) x h

theorem on_line (m : ℕ) : q (surfaceXLog m) = 1 := by
  have z : minus m ⬝ᵥ surfaceXLog m = 0 := by
    simp [minus, surfaceXLog, dotProduct, Fintype.sum_sum_type]
  rw [q, foldPhase, z, map_zero, add_zero]
  simp only [foldQ, Fintype.sum_sum_type, Fintype.sum_prod_type, tau, Equiv.coe_fn_mk, trq,
    Sum.map_inl, Sum.map_inr, Prod.swap_prod_mk, surfaceXLog, Sum.elim_inl, Sum.elim_inr,
    lift_if, FoldTransversal.lift_zero, ite_mul, mul_ite, mul_zero, zero_mul,
    sum_ite_eq', mem_univ, ↓reduceIte, sum_const_zero, add_zero]
  rfl

end Fold

end LatticeSurgery.Seam.Parallel.Initialization
