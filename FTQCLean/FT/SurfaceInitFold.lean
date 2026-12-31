/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceInitMatching

/-!
# Matrix action of the phase layer

The diagonal amplitudes are products over physical gate locations.
The pulse sends encoded plus to encoded Y. Each incoming X also
creates a Z at the transposed qubit, including fixed points.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Pauli (phaseChar)
open Bell (pa Single)
open Toric.Extraction (sign_add)
open Register.Factory

open SurfaceUniversal SurfaceDual PatchRegister FoldTransversal

namespace Fold

variable {m : ℕ}

noncomputable def layer (m : ℕ) : Matrix (PatchWord m) (PatchWord m) ℂ :=
  Matrix.diagonal fun x => ∏ i : Site m, phaseChar (localPhase i x)

theorem entry (v : PatchWord m → ℂ) (x : PatchWord m) :
    (layer m *ᵥ v) x = phaseChar (q x) * v x := by
  have h (S : Finset (Site m)) :
      ∏ i ∈ S, phaseChar (localPhase i x) = phaseChar (∑ i ∈ S, localPhase i x) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [prod_insert hi, sum_insert hi, ih, AddChar.map_add_eq_mul]
  rw [layer, Matrix.mulVec_diagonal, h, sum_eq]

theorem norm (a : ZMod 4) : Complex.normSq (phaseChar a) = 1 := by
  rw [Pauli.phaseChar_apply, map_pow, Complex.normSq_I, one_pow]

theorem mass_layer (v : PatchWord m → ℂ) : mass (layer m *ᵥ v) = mass v := by
  simp only [mass, entry, map_mul, norm, one_mul]

theorem coset (x : PatchWord m) (a : F2)
    (h : x - a • surfaceXLog m ∈ (surfaceCode m).C_X) :
    q x = FoldTransversal.lift a := by
  rcases F2.eq_zero_or_eq_one a with rfl|rfl
  · rw [zero_smul, sub_zero] at h
    exact on_stab x h
  rw [one_smul] at h
  have h0 := on_stab _ h
  have cross : ((x - surfaceXLog m) ∘ tau m) ⬝ᵥ surfaceXLog m = 0 := by
    exact LinearCode.mem_dual.mp (surfaceXLog_mem_dual_C_Z m) _ ((dual m _).mp h)
  have e := foldPhase_add (F2.vec_add_self (m := m)) (minus m) (x - surfaceXLog m) (surfaceXLog m)
  rw [sub_add_cancel, cross, map_zero, add_zero] at e
  change q x = q (x - surfaceXLog m) + q (surfaceXLog m) at e
  rw [e, h0, on_line, zero_add]
  rfl

theorem logical (a : F2) :
    layer m *ᵥ (surfaceLogicalBlock m).ket a =
      phaseChar (FoldTransversal.lift a) • (surfaceLogicalBlock m).ket a := by
  funext x
  rw [entry, Pi.smul_apply, smul_eq_mul, ket_eq_coset, Pi.smul_apply, CSSCode.cosetState]
  split
  · rename_i h
    rw [coset _ _ h]
  simp

theorem makes_y (m : ℕ) : layer m *ᵥ Target.ket m .plus = Target.ket m .y := by
  rw [Target.ket, LogicalBlock.ketPlus_eq, Matrix.mulVec_smul, Matrix.mulVec_add,
    logical, logical, FoldTransversal.lift_zero, AddChar.map_zero_eq_one, one_smul,
    show FoldTransversal.lift 1 = 1 by rfl, Pauli.phaseChar_one]
  rfl

def move (e : Single m) : Single m := (e.1, e.2 + e.1 ∘ tau m)

theorem push (e : Single m) (v : PatchWord m → ℂ) :
    layer m *ᵥ (pa e *ᵥ v) =
      phaseChar (q e.1) • (pa (move e) *ᵥ (layer m *ᵥ v)) := by
  funext x
  have h := foldPhase_add (F2.vec_add_self (m := m)) (minus m) e.1 (x + e.1)
  rw [add_left_comm, F2.vec_add_self, add_zero] at h
  simp only [entry, pa, CodeGrowth.W, ← Matrix.mulVec_mulVec, LatticeSurgery.Seam.Time.shift_apply,
    CodeGrowth.Code.zph_mulVec_apply, Pi.smul_apply, smul_eq_mul, move, add_dotProduct, sign_add]
  unfold q
  rw [h, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Pauli.phaseChar_toPhase]
  unfold F2.sign
  ring

end Fold

end LatticeSurgery.Seam.Parallel.Initialization
