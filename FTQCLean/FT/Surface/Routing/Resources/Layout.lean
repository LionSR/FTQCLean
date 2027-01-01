/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Life
import FTQCLean.FT.Threshold.SpaceTimeOverhead

/-!
# Whole-register layers and the allocated physical layout

The source layout is a synchronous instruction layer, including
its work qubit and every idle. A physical location uses only the
one or two carriers actually present. Unused reservations keep
their calendar times but use no qubits.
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

open Calendar (Key)

/-- A budget of k whole-register instructions on n data qubits and work. -/
def source (n k : ℕ) : CircuitLayout (Fin k) (Fin (n + 1)) :=
  ⟨fun _ => univ, Fin.val⟩

theorem source_width (n : ℕ) (hk : 0 < k) : (source n k).qubitCount = n + 1 := by
  have e : (source n k).usedQubits = univ := by
    ext w
    rw [CircuitLayout.mem_usedQubits]
    exact iff_of_true ⟨⟨0, hk⟩, mem_univ w⟩ (mem_univ _)
  rw [CircuitLayout.qubitCount, e, card_univ, Fintype.card_fin]

theorem source_depth (n k : ℕ) : (source n k).depth = k := by
  apply le_antisymm ((source n k).depth_le_iff.mpr fun i => i.isLt)
  cases k with
  | zero => exact Nat.zero_le _
  | succ m => exact (source n _).time_lt_depth (Fin.last m)

namespace Flow

variable (C : Flow K r n k)

open scoped Classical in
noncomputable def layout : CircuitLayout (Key K r n k) (Wire K r n) where
  qubits x := (univ.filter fun b => C.used (x, b)).image fun b => C.wire (x, b)
  time := Epoch.time

theorem uses (x : Key K r n k) (q : Wire K r n) :
    q ∈ C.layout.qubits x ↔ ∃ b, C.used (x, b) ∧ C.wire (x, b) = q := by
  simp [layout]

theorem arity (x : Key K r n k) : #(C.layout.qubits x) ≤ 2 := by
  classical
  unfold layout
  exact card_image_le.trans ((card_filter_le ..).trans (by simp))

theorem collision {x y : Key K r n k} {q : Wire K r n} (e : C.layout.time x = C.layout.time y)
    (a : q ∈ C.layout.qubits x) (b : q ∈ C.layout.qubits y) : x = y := by
  obtain ⟨s, _, h⟩ := (C.uses _ _).mp a
  obtain ⟨t, _, g⟩ := (C.uses _ _).mp b
  exact congrArg Prod.fst (C.distinct (a := (x, s)) (b := (y, t)) e (h.trans g.symm))

theorem depth_bound : C.layout.depth ≤ depth K r k :=
  C.layout.depth_le_iff.mpr Epoch.before

theorem space_bound : C.layout.qubitCount ≤ Fintype.card (Wire K r n) :=
  card_le_univ _

end Flow

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
