/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Tick
import FTQCLean.FT.Surface.Window.Controller.Address

/-!
# Classical preparation storage indexed by the live quantum calendar

Allocate one large register per wire index. A job uses the index
of a distinguished output wire throughout its half-open reservation.
Non-overlap lets later jobs reuse the entire register. The cell
size is exponential in patch area, independent of the run length.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Timed.SpaceTime Timed.SpaceTime.Epoch
open Buffered.Feedback (no_alias address)

namespace MemoryBank

variable {K r n k : ℕ}

abbrev Readers (K r n k : ℕ) := ∀ j : Basis.Slot K r n k,
  Trellis.Reader (Job.Shape j) (Job.circuit j).Event

abbrev Reports (K r n k : ℕ) := ∀ j : Basis.Slot K r n k, (Job.circuit j).Event → F2

def width (K : ℕ) := Trellis.allot (3 * (K + 2) ^ 2)

abbrev Cell (K : ℕ) := Fin (2 ^ width K)
abbrev Store (K r n : ℕ) := Timed.SpaceTime.Wire K r n → Cell K

noncomputable def bits (K r n : ℕ) := width K * Fintype.card (Timed.SpaceTime.Wire K r n)

theorem capacity (K r n : ℕ) : Fintype.card (Store K r n) = 2 ^ bits K r n := by
  rw [Fintype.card_fun, Fintype.card_fin, bits, pow_mul]

theorem uniform (j : Basis.Slot K r n k) :
    Trellis.allot (Fintype.card (Job.Shape j)) ≤ width K := by
  have h := Timed.Calendar.area j
  have a : Fintype.card (Job.Shape j) ≤ 3 * (K + 2) ^ 2 := by omega
  unfold width Trellis.allot Trellis.bits
  gcongr

noncomputable def tag (j : Basis.Slot K r n k) : Timed.SpaceTime.Wire K r n :=
  address j (Classical.choice (Buffered.Feedback.nonempty j))

theorem exclusive {t : ℕ} {j l : Basis.Slot K r n k}
    (a : Buffered.Feedback.active j t) (b : Buffered.Feedback.active l t)
    (e : tag j = tag l) : j = l :=
  (no_alias a b e).1

variable (A : Readers K r n k)

abbrev Packing := ∀ j, (A j).State ↪ Cell K

theorem packs (h : ∀ j, Fintype.card (A j).State ≤ 2 ^ Trellis.allot (Fintype.card (Job.Shape j))) :
    Nonempty (Packing A) := by
  have e (j : Basis.Slot K r n k) : Nonempty ((A j).State ↪ Cell K) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact (h j).trans (Nat.pow_le_pow_right (by decide) (uniform j))
  exact ⟨fun j => Classical.choice (e j)⟩

variable (c : Packing A)

noncomputable def unpack (j : Basis.Slot K r n k) (v : Cell K) : (A j).State :=
  letI : Nonempty (A j).State := ⟨(A j).start⟩
  Function.invFun (c j) v

theorem unpack_eq (j : Basis.Slot K r n k) (v : (A j).State) :
    unpack A c j (c j v) = v := by
  let : Nonempty (A j).State := ⟨(A j).start⟩
  exact Function.leftInverse_invFun (c j).injective v

end MemoryBank

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
