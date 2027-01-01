/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Records

/-!
# Whole local histories in the non-preparation gadgets

Each physical pair at each instruction has its own tape. This
includes the destructive single-patch word of a read. Factory
growth completes two such strip recoveries per distance increment.
These are bounds per routine, excluding retained controller bits.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

namespace Records

theorem word (K : ℕ) :
    Fintype.card (PatchWord (K + 1)) ≤ 2 ^ ((K + 2) ^ 3) := by
  simp only [PatchWord, SurfaceQubit, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, show Fintype.card F2 = 2 from rfl]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.zero_le (K ^ 2), Nat.zero_le (K ^ 3)]

theorem active (K : ℕ) {n : ℕ} (a : Act n) :
    Fintype.card (Timed.Front (K + 1) a) ≤ 2 ^ (9 * (K + 2) ^ 3) := by
  cases a with
  | gate =>
    exact (memory K).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by decide : 8 ≤ 9)))
  | merge => exact merge K
  | read =>
    change Fintype.card (Bell.MemTape (K + 1) (K + 1) × PatchWord (K + 1)) ≤ _
    rw [Fintype.card_prod]
    refine (Nat.mul_le_mul (memory K) (word K)).trans_eq ?_
    rw [← pow_add, show 8 * (K + 2) ^ 3 + (K + 2) ^ 3 = 9 * (K + 2) ^ 3 by ring]

end Records

structure Short (K : ℕ) : Prop where
  active : ∀ {n : ℕ} (a : Act n),
    Fintype.card (Timed.Front (K + 1) a) ≤ 2 ^ (9 * (K + 2) ^ 3)
  idle : Fintype.card (Bell.MemTape (K + 1) (K + 1)) ≤ 2 ^ (8 * (K + 2) ^ 3)
  growth : ∀ i : Fin K, i.val + 2 ≤ K + 2 ∧
    Fintype.card (Relay.Stage.Tape i.val) ≤ 2 ^ (8 * (K + 2) ^ 3)

theorem short (K : ℕ) : Short K :=
  ⟨fun a => Records.active K a, Records.memory K, fun i => ⟨by omega, Records.grow K i⟩⟩

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
