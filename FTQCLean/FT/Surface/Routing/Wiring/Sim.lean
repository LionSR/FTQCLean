/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Layout

/-!
# A layout simulation for arbitrary causal physical connections

Reserve sufficiently many physical names for each source column.
The owner of a location is its preassigned instruction. These
assignments certify the layout bounds separately from the law of
the quantum controller.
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

variable {p : ℕ}

/-- A whole-register layer has n data columns and one working column.
The padded physical register can have a different data width p. -/
noncomputable def columns (K r p n : ℕ) :=
  Fintype.card (Wire K r p) / (n + 1) + 1

theorem fits_columns (K r p n : ℕ) :
    Fintype.card (Wire K r p) ≤ (n + 1) * columns K r p n := by
  let m := Fintype.card (Wire K r p)
  have h := Nat.mod_add_div m (n + 1)
  have b := Nat.mod_lt m (Nat.succ_pos n)
  change m ≤ (n + 1) * (m / (n + 1) + 1)
  calc
    m = m % (n + 1) + (n + 1) * (m / (n + 1)) := h.symm
    _ ≤ (n + 1) + (n + 1) * (m / (n + 1)) := Nat.add_le_add_right b.le _
    _ = (n + 1) * (m / (n + 1) + 1) :=
      (Nat.add_comm ..).trans (Nat.mul_succ ..).symm

noncomputable def label (K r p n : ℕ) :
    Wire K r p ↪ Fin (n + 1) × Fin (columns K r p n) :=
  (Function.Embedding.nonempty_of_card_le (by
    conv => rhs; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact fits_columns ..)).some

namespace Flow

variable (C : Flow K r p k)

noncomputable def sim (n : ℕ) : CircuitLayout.Sim C.layout (source n k)
    (columns K r p n) (depth K r 1) where
  owner := Epoch.owner
  qOwner q := (label K r p n q).1
  qubits_owner _ _ _ := mem_univ _
  card_fiber_le i := by
    let f := fun q => (label K r p n q).2
    refine (card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) ?_).trans_eq
      (by simp)
    intro a ha b hb h
    exact (label K r p n).injective (Prod.ext
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h)
  time_lt x := (Epoch.interval x).2.trans_le (Epoch.dilation ..)

theorem qubit_count (n : ℕ) (hk : 0 < k) :
    C.layout.qubitCount ≤ columns K r p n * (n + 1) := by
  simpa only [source_width n hk] using (C.sim n).qubitCount_le

theorem full_depth : C.layout.depth ≤ depth K r 1 * k := by
  simpa only [source_depth] using (C.sim p).depth_le

end Flow

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
