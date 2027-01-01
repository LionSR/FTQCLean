/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Tensor

/-!
# A physical work patch with arbitrary encoded data

Only the input data are supplied encoded. The work patch is a
separate normalized input of the physical controller. Its state may
have a nonzero syndrome on the very first operation. The input map
is isometric even on an unsuccessful physical draw.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Initialization (Square)
open Bell (Frame EndDraw Live pa_zero)
open Relay (RegisterKet)

namespace Setup

variable {n m : ℕ}

noncomputable def wires (m : ℕ) (z : PatchWord m → ℂ) (x : Logical.Bits n) : Family (n + 1) m :=
  Fin.cons z (fun i => (surfaceLogicalBlock m).ket (x i))

noncomputable def attach (z : Square m) (n : ℕ) :
    Matrix (SurfReg (n + 1) m) (Logical.Bits n) ℂ :=
  Matrix.of fun u x => product (wires m z.ket x) u

noncomputable def startWith (z : Square m) (ψ : Logical.State n) : RegisterKet n m :=
  attach z n *ᵥ ψ

theorem inner (z : Square m) (x y : Logical.Bits n) :
    star (product (wires m z.ket x)) ⬝ᵥ product (wires m z.ket y) =
      if x = y then 1 else 0 := by
  let f := fun i w => star (wires m z.ket x i w) * wires m z.ket y i w
  have h : star (product (wires m z.ket x)) ⬝ᵥ product (wires m z.ket y) =
      ∏ i, ∑ w, f i w := by
    rw [dotProduct, ← (collect (n + 1) m).sum_comp, Fintype.prod_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Pi.star_apply, product, product, star_prod, ← Finset.prod_mul_distrib]
    rfl
  have hz : ∑ w, f 0 w = 1 := by
    simp only [f, wires, Fin.cons_zero]
    change star z.ket ⬝ᵥ z.ket = 1
    rw [← mass_complex, z.unit, Complex.ofReal_one]
  have hs (i : Fin n) : ∑ w, f i.succ w = if x i = y i then 1 else 0 := by
    simp only [f, wires, Fin.cons_succ]
    exact (surfaceLogicalBlock m).star_ket_dotProduct (x i) (y i)
  rw [h, Fin.prod_univ_succ, hz, one_mul]
  simp_rw [hs]
  by_cases he : x = y
  · simp [he]
  rw [ite_eq_right he]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem isometry (z : Square m) (n : ℕ) : (attach z n)ᴴ * attach z n = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact inner z x y

theorem mass_startWith (z : Square m) (ψ : Logical.State n) :
    mass (startWith z ψ) = mass ψ := by
  apply Complex.ofReal_injective
  rw [startWith, mass_complex, mass_complex, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, isometry, Matrix.one_mulVec]

theorem expansion (z : Square m) (ψ : Logical.State n) :
    startWith z ψ = ∑ x, ψ x • product (wires m z.ket x) := by
  funext u
  simp only [startWith, attach, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end Setup

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
