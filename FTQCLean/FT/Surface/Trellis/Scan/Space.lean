/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Devices

/-!
# Classical memory for one complete two-patch controller

The cost alphabet uses a unary upper bound. This intentionally
coarse bit count makes the exponential dependence on area explicit.
Neither the time of a use nor the total running time occurs here.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

def budget (d : ℕ) := 3 * d ^ 2 + (12 * d ^ 3 + 1) * 2 ^ (8 * d ^ 2)

theorem allowance {q l k d : ℕ} (hq : q ≤ 3 * d ^ 2) (hl : l ≤ 5 * d ^ 2)
    (hk : k ≤ 12 * d ^ 3) : storage q l k ≤ budget d := by
  rw [storage, ← pow_add]
  exact Nat.add_le_add hq (Nat.mul_le_mul (Nat.succ_le_succ hk)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

def Bounded (S : Type) (bits : ℕ) := ∃ f : Fintype S, @Fintype.card S f ≤ 2 ^ bits

theorem Bounded.pair {S U : Type} {i j : ℕ} (a : Bounded S i) (b : Bounded U j) :
    Bounded (S × U) (i + j) := by
  obtain ⟨_, x⟩ := a
  obtain ⟨_, y⟩ := b
  refine ⟨inferInstance, ?_⟩
  rw [Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul x y

theorem room {Q L O V : Type} [Fintype Q] [Fintype O] [Fintype V] [Fintype L]
    {N d : ℕ} {D : DistProblem (Fin N × Q) O V}
    (B : Port D L) (hq : Fintype.card Q ≤ 3 * d ^ 2) (hl : Fintype.card L ≤ 5 * d ^ 2)
    (hk : Fintype.card V ≤ 12 * d ^ 3) : Bounded (State B) (budget d) := by
  classical
  exact ⟨inferInstance, fits.trans (Nat.pow_le_pow_right (by decide) (allowance hq hl hk))⟩

variable (m : ℕ)

theorem patches : Fintype.card (Patches m) ≤ 5 * (m + 1) ^ 2 := by
  rw [Fintype.card_sum, card_surfaceQubit]
  ring_nf
  omega

theorem data : Fintype.card (Data m) ≤ 5 * (m + 1) ^ 2 := by
  simp only [Data, SurfaceMergeQubit, SurfaceQubit, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  ring_nf
  omega

theorem old : Fintype.card (OldZ m) ≤ 3 * (m + 1) ^ 2 := by
  simp only [OldZ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

theorem bothZ : Fintype.card (SurfaceMergeZCheck m) ≤ 3 * (m + 1) ^ 2 := by
  simp only [SurfaceMergeZCheck, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

theorem bothX : Fintype.card (SurfaceMergeXCheck m) ≤ 3 * (m + 1) ^ 2 := by
  simp only [SurfaceMergeXCheck, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

theorem slots : Fintype.card (Slot m m) ≤ 12 * (m + 1) ^ 3 :=
  (card_slots_le m m).trans_eq (by ring)

theorem hold :
    Bounded (Parallel.DecoderPort.Hold m m) (budget (m + 1) + budget (m + 1)) := by
  have hx : Fintype.card (MemSlot m m) ≤ 10 * (m + 1) ^ 3 := by
    exact_mod_cast card_memSlot_le (m + 1) (by omega)
  have hz : Fintype.card (MemZSlot m m) ≤ 10 * (m + 1) ^ 3 := by
    exact_mod_cast card_memZSlot_le (m + 1) (by omega)
  exact Bounded.pair (room (memX m m) (old m) (patches m) (hx.trans (by omega)))
    (room (memZ m m) (bothX m) (patches m) (hz.trans (by omega)))

def maxBits (d : ℕ) := budget d + (budget d + (1 + budget d))

theorem joint : Bounded (Parallel.DecoderPort.Joint m m) (maxBits (m + 1)) := by
  have hs : Fintype.card (SplitSlot m m) ≤ 12 * (m + 1) ^ 3 := by
    exact_mod_cast card_splitSlot_le (m + 1) (by omega)
  have hu : Fintype.card Unit ≤ 5 * (m + 1) ^ 2 := by
    rw [Fintype.card_unit]
    ring_nf
    omega
  exact Bounded.pair (room (inherited m m) (old m) (patches m) (slots m))
    (Bounded.pair (room (split m m) (bothX m) (data m) hs)
      (Bounded.pair (show Bounded F2 1 from ⟨inferInstance, by decide⟩)
        (room (seam m m) (bothZ m) hu (slots m))))

end SurfaceComputation.Frontier
