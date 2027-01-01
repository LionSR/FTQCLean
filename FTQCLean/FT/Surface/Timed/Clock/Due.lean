/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Appointments

/-!
# A single deadline for every preparation job

The only inputs to this calendar are static sizes and the address.
The two strips of each growth stage use their own scan clocks.
The register, every retry and every stored child share one origin.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Calendar

open Relay.Tree (slot branch)
variable {K r n k : ℕ}
open Relay (PortIndex RowIndex Seeds)
variable (hk : 0 < k)

noncomputable def ownerAt (K r n : ℕ) : RowIndex K r n k → Fin (8 * k) :=
  Function.extend (reserve K r n k) Prod.fst (fun _ => ⟨0, by omega⟩)

theorem owner_row (K r n : ℕ) (j : Fin (8 * k)) (i : Fin (n / 2 + 2)) :
    ownerAt hk K r n (reserve K r n k (j, i)) = j :=
  (reserve K r n k).injective.extend_apply _ _ (j, i)

def register (K r j : ℕ) : Aim → ℕ
  | .inl _ => boundary K r j + scan (K + 1)
  | .inr (.inr (.inl _)) => boundary K r (j + 1)
  | _ => start K r

def growStart (i : ℕ) (tall : Bool) :=
  6 + growTime i + if tall then span (i + 1) else 0

def strip (i : ℕ) (tall : Bool) := growStart i tall + scan (i + 1)

noncomputable def due : Basis.Slot K r n k → ℕ
  | .inl (.inl u, x) => register K r (ownerAt hk K r n u) x
  | .inl (.inr (j, p), x) => launch K j + factory K r p x
  | .inr ((j, _), i, _, t) => launch K j + strip i t

theorem in_register (j : Fin (8 * k)) (x : Aim) :
    startupTime K ≤ register K r j x ∧ register K r j x ≤ depth K r k := by
  have h := ends K r j
  rw [delivery, contiguous] at h
  rcases x with p|i|u|b <;>
    simp only [register, boundary, span, start, Nat.add_mul, one_mul] at * <;> omega

theorem in_strip (i : Fin K) (t : Bool) : strip i t ≤ duration K r := by
  have h := grow_mono (show i.val + 1 ≤ K from i.isLt)
  rw [growTime] at h
  cases t <;> simp only [strip, growStart, duration, span] at * <;> simp <;> omega

theorem in_time (x : Basis.Slot K r n k) :
    startupTime K ≤ due hk x ∧ due hk x ≤ depth K r k := by
  rcases x with ⟨u|⟨j, p⟩, x⟩|⟨⟨j, e⟩, i, b, t⟩
  · exact in_register (ownerAt hk K r n u) x
  · rw [due]
    exact ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
      (Nat.add_le_add_left (finish_by K p x) _).trans (ends K r j)⟩
  rw [due]
  exact ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
    (Nat.add_le_add_left (in_strip i t) _).trans (ends K r j)⟩

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
