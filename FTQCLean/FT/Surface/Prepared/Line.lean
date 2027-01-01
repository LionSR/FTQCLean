/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Attempt.Station
import FTQCLean.FT.Surface.Prepared.Jobs

/-!
# A protected instruction with supplied stabilizer states

A line contains only physical marks and normalized supply vectors.
The comparison row, the possible origins of a frame and the
no-failure condition appear only in the proof of correctness.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Initialization (Block Square Kind)
open Bell (Allowed Single Sheet EndDraw packMask)
open Memory.Extraction (DeviceDraw MemoryDraw)
open Relay (Packet)

variable {R : Type} {m n : ℕ}

noncomputable def pairBlock (u v : Square m) : Block (Patches m) where
  ket := tensorSum u.ket v.ket
  unit := by
    apply Complex.ofReal_injective
    rw [mass_complex, star_tensorSum_dotProduct, ← mass_complex, ← mass_complex,
      u.unit, v.unit, Complex.ofReal_one, mul_one]

theorem tensor {x y x' y' : PatchWord m → ℂ}
    (p : Scanned.Phase x x') (q : Scanned.Phase y y') :
    Scanned.Phase (tensorSum x y) (tensorSum x' y') := by
  obtain ⟨a, ha, rfl⟩ := p
  obtain ⟨b, hb, rfl⟩ := q
  exact ⟨a * b, by simp [ha, hb],
    by rw [tensorSum_smul_left, tensorSum_smul_right, smul_smul]⟩

theorem coupled_pair {x y : Square m} {a b : Single m} {k : Target}
    (p : Scanned.Phase x.ket (pa a *ᵥ Target.ket m k))
    (q : Scanned.Phase y.ket (pa b *ᵥ Target.ket m k)) :
    Scanned.Phase (pairBlock x y).ket (pa (packMask a b) *ᵥ Bell.pairKet m k) := by
  change Scanned.Phase _ (pa _ *ᵥ tensorSum (Target.ket m k) (Target.ket m k))
  rw [Relay.pa_tensor]
  exact tensor p q

def Supplied (D : R → EndDraw m) (u : Square m) (kind : Target) :=
  ∃ a, Allowed D a ∧ Scanned.Phase u.ket (pa a *ᵥ Target.ket m kind)

theorem Supplied.take {D : R → EndDraw m} {u : Square m} {k : Target}
    (h : Supplied D u k) :
    ∃ a, Allowed D a ∧ ∃ out : PatchWord m → ℂ, mass out = 1 ∧
      (∃ c : ℂ, out = c • Target.ket m k) ∧ u.ket = pa a *ᵥ out := by
  obtain ⟨a, ha, e⟩ := h
  obtain ⟨c, hc, he⟩ := Initialization.reverse e
  exact ⟨a, ha, c • Target.ket m k, by rw [mass_smul, hc, Target.norm, one_mul],
    ⟨c, rfl⟩, by rw [Matrix.mulVec_smul, he]⟩

structure Line (m : ℕ) where
  memory : MemoryDraw m m
  mask : PatchWord m
  station : Station (Patches m)
  merge : Merged.Ledger m m
  extra : Extra → Square m

structure Valid (D : R → EndDraw m) (u : Line m) (v : Relay.Row m) : Prop where
  row : v.Valid D
  memory : DeviceDraw.memory v.base = u.memory
  mask : Bell.readMask v.base = u.mask
  merge : (DeviceDraw.device v.base).merge = Merged.history u.merge
  station : u.station.Loaded (Bell.pairKet m .plus) (Bell.pairKet m .zero) v.last
  extra : ∀ z, Supplied D (u.extra z) (flavor z).target

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
