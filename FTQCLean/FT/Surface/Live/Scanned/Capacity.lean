/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Pack

/-!
# The native ledger has the same volume bound

Both families of extraction fit the same 21-beat array. Terminal
locations and the encoder reservation are unchanged.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Wiring
open Relay (PortIndex Seeds)
open Memory.Extraction (Beat)

abbrev Location (K r n k : ℕ) := Wiring.Slot K (PortIndex K r n k) (Seeds r k)

abbrev FaultLabels (Ω : Type) (K r n k : ℕ) := Ω → Location K r n k → Stamp

noncomputable instance locationFinite (K r n k : ℕ) : Fintype (Location K r n k) := by
  letI : Fintype (PortIndex K r n k) := inferInstance
  letI : Fintype (Seeds r k) := inferInstance
  exact Wiring.slotFinite _ _ _

abbrev Core (K r n k : ℕ) :=
  (PortIndex K r n k × (Layout.Instruction (K + 1) × Beat)) ⊕
    Seeds r k × Relay.Ledger.LeafEvent K

variable {K r n k : ℕ}

theorem core_le :
    Fintype.card (Core K r n k) ≤
      21 * Fintype.card (Sweep.Latency.Concurrent.Locations K r n k) := by
  have hl := (Relay.Ledger.Growth.table K).volume
  rw [Fintype.card_prod, Memory.Extraction.beat_count] at hl
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Memory.Extraction.beat_count]
  refine le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hl)) ?_
  simp only [Sweep.Latency.Concurrent.Locations, PortIndex, Seeds, Relay.RowIndex, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Relay.tree_eq]
  exact le_of_eq (by ring)

theorem volume {N : ℕ} {T : ℝ} (hd : ((K + 2 : ℕ) : ℝ) ≤ T) (hr : (3 : ℝ) ^ r ≤ T)
    (hs : Sweep.steps n k ≤ N) :
    (Fintype.card (Location K r n k) : ℝ) ≤
      32 * (1148 * 124 * N * T ^ 4 + 190023 * ((8 * k : ℕ) : ℝ) * T ^ 8) := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (core_le (K := K) (r := r) (n := n) (k := k))
  rw [Nat.cast_mul, Nat.cast_ofNat] at hc
  have h := hc.trans (mul_le_mul_of_nonneg_left
    (Sweep.Latency.Concurrent.volume hd hr hs) (by norm_num))
  let : Fintype (Core K r n k) := inferInstance
  let : Fintype (Relay.Pulses K r n k) := inferInstance
  have le : Fintype.card (Location K r n k) ≤
      Fintype.card (Core K r n k ⊕ Relay.Pulses K r n k) :=
    Fintype.card_le_of_injective _ pack.injective
  rw [Fintype.card_sum] at le
  refine (Nat.cast_le (α := ℝ) |>.mpr le).trans ?_
  rw [Nat.cast_add]
  linarith [Relay.terminal_size hd hr hs]

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
