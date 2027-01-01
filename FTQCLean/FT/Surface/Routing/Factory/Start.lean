/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Epoch

/-!
# The initial data and work preparations all belong to epoch zero

The first eight controller slots contain enough rows to reserve
every data bit. This remains true for an empty input word.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace Epoch

def first (hk : 0 < k) : Fin k := ⟨0, hk⟩

theorem beginning (hk : 0 < k) (a : RowIndex K r n k) (b : RowIndex K r n 1)
    (h : a.val = b.val) (w : a.val < 8 * 1 * (n / 2 + 2)) :
    row K r n k a = (first hk, b) := by
  let u : Fin (8 * 1 * (n / 2 + 2)) := ⟨a.val, w⟩
  let x : Fin (8 * 1) × Fin (n / 2 + 2) := finProdFinEquiv.symm u
  have e : x.2.val + (n / 2 + 2) * x.1.val = a.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply u)
  let j := (split k).symm (first hk, x.1)
  have q : split k j = (first hk, x.1) := (split k).apply_symm_apply _
  have v : j.val = x.1.val := by rw [decompose j, q]; simp [first]
  have z : a = reserve K r n k (j, x.2) := by
    apply Fin.ext
    change a.val = x.2.val + (n / 2 + 2) * j.val
    rw [v, e]
  rw [z, row_used, q]
  exact Prod.ext rfl (Fin.ext (e.trans h))

theorem row_data (K r : ℕ) (hk : 0 < k) (i : Fin n) :
    row K r n k (Basis.atData K r hk i) =
      (first hk, Basis.atData K r (by decide : 0 < 1) i) :=
  beginning hk _ _ rfl (show i.val < 8 * 1 * (n / 2 + 2) by omega)

theorem row_work (K r n : ℕ) (hk : 0 < k) :
    row K r n k (Basis.first K r n hk) =
      (first hk, Basis.first K r n (by decide : 0 < 1)) :=
  beginning hk _ _ rfl (show 0 < 8 * 1 * (n / 2 + 2) by omega)

end Epoch

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
