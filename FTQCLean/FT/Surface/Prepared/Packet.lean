/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Line

/-!
# Normalization without a privileged replacement

The value on a zero-weight branch is a product state. On a live
branch the packet is exactly the normalized physical vector. The
separate all-reject fallback will be a physical preparation.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (Packet)
open Bell (Single Allowed EndDraw)
open Initialization (Block Square)
variable {R : Type} {m : ℕ} {D : R → EndDraw m}

def packet (u : Square m) : Packet m := ⟨u.ket, u.unit⟩

noncomputable def pack (x : PatchWord m → ℂ) : Packet m := packet (Block.pack x)

theorem pack_eq {x : PatchWord m → ℂ} (h : x ≠ 0) : pack x = Packet.pack x := by
  unfold pack packet Block.pack Packet.pack normalized
  split_ifs <;> first | contradiction | rfl

theorem pack_good {x : PatchWord m → ℂ} (h : x ≠ 0) {a : Single m}
    (ha : Allowed D a) {c : ℂ} (eq : x = c • pa a *ᵥ Target.ket m .t) :
    Packet.Good D (pack x) := by
  rw [pack_eq h]
  exact Packet.good h ha eq

theorem good_of_phase {x y : PatchWord m → ℂ} (h : x ≠ 0) (e : Scanned.Phase x y)
    (ok : Packet.Good D (Packet.pack y)) : Packet.Good D (pack x) := by
  obtain ⟨a, ha, c, hc⟩ := ok.ray
  obtain ⟨d, _, hd⟩ := Initialization.reverse e.normalize
  have hz : x = (Real.sqrt (mass x) : ℂ) • normalized x := by
    have hm : 0 < mass x := lt_of_le_of_ne (mass_nonneg _) (fun z => h
      ((mass_eq_zero_iff _).mp z.symm))
    rw [normalized, ite_eq_right h, smul_inv_smul₀ (by positivity)]
  refine pack_good h ha (c := (Real.sqrt (mass x) : ℂ) * (d * c)) ?_
  change normalized y = _ at hc
  exact hz.trans (by rw [hd, hc, smul_smul, smul_smul, mul_assoc])

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
