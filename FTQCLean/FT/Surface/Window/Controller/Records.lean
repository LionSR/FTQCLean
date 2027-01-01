/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Dispatch

/-!
# Input lengths of the remaining recovery routines

These short gadgets still decode their entire local tapes. The
bounds include both check families and both destructive words, the
split bridge read for a merge and both expansion halves for growth.
They do not bound the number of previous controller responses.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open SurfaceGrowth

namespace Records

theorem memory (K : ℕ) :
    Fintype.card (Bell.MemTape (K + 1) (K + 1)) ≤ 2 ^ (8 * (K + 2) ^ 3) := by
  simp only [Bell.MemTape, Memory.Reports, Early.OldWord, OldZ, SurfaceMergeXCheck,
    Bell.Sheet, Bell.Mask, Patches, SurfaceQubit, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fun, Fintype.card_fin, show Fintype.card F2 = 2 from rfl, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.zero_le (K ^ 2), Nat.zero_le (K ^ 3)]

theorem merge (K : ℕ) :
    Fintype.card (Bell.MergeTape (K + 1) (K + 1)) ≤ 2 ^ (9 * (K + 2) ^ 3) := by
  simp only [Bell.MergeTape, Bell.SplitTape, Reports, Parallel.Word, Parallel.Check,
    SurfaceMergeZCheck, SurfaceMergeXCheck, Bell.Sheet, Bell.Mask, Patches, SurfaceQubit,
    Fintype.card_prod, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card F2 = 2 from rfl, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.zero_le (K ^ 2), Nat.zero_le (K ^ 3)]

theorem grow (K : ℕ) (i : Fin K) :
    Fintype.card (Relay.Stage.Tape i.val) ≤ 2 ^ (8 * (K + 2) ^ 3) := by
  simp only [Relay.Stage.Tape, Relay.Stage.Half, Relay.Strip.Tape, Expansion.Reports,
    Expansion.Readings, Bell.Mask, Qubit, RX, RZ, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fun, Fintype.card_fin, show Fintype.card F2 = 2 from rfl, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans (b := 8 * (i.val + 1 + 2) ^ 3) ?_
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  nlinarith [Nat.zero_le (i.val ^ 2), Nat.zero_le (i.val ^ 3)]

end Records

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
