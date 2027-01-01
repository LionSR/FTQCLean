/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.BasisInput.Output

/-!
# Detecting a final input fault on one block

If the assembled tensor product belongs to the register code,
each normalized factor must belong to its own surface code.
One bad factor cannot be masked by the other blocks.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Basis

theorem component {m n : ℕ} (u : Fin n → Square m)
    (h : Setup.assemble u ∈ surfRegCode n m) (i : Fin n) :
    (u i).ket ∈ (surfaceCode m).toStabCode.codeSpace := by
  apply StabCode.mem_codeSpace.mpr
  intro g hg
  let f : Setup.Family n m := fun j => (u j).ket
  have nz : Setup.product f ≠ 0 := by
    intro z
    exact zero_ne_one (((mass_eq_zero_iff _).mpr z).symm.trans (Setup.unit u))
  obtain ⟨x, hx⟩ := Function.ne_iff.mp nz
  let d := ∏ j ∈ univ.erase i, f j (getP j x)
  have hd : d ≠ 0 := by
    intro z
    apply hx
    change (∏ j, f j (getP j x)) = 0
    rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
    exact mul_eq_zero_of_right _ z
  have e := h i g hg
  rw [Setup.assemble, Setup.patch] at e
  funext w
  apply mul_right_cancel₀ hd
  let A := Pauli.toMatrix g
  have cut (p : PatchWord m → ℂ) :
      Setup.product (Function.update f i p) (setP i x w) = p w * d := by
    rw [Setup.product, ← Finset.mul_prod_erase univ _ (mem_univ i),
      Function.update_self, getP_setP]
    exact congrArg (p w * ·) (prod_congr rfl fun j hj => by
      have ne := ne_of_mem_erase hj
      rw [Function.update_of_ne ne, getP_setP_ne ne])
  change (A *ᵥ f i) w * d = f i w * d
  rw [← cut, ← cut, Function.update_eq_self]
  exact congrFun e _

end Basis

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
