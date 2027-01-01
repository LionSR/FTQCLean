/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.SeedTime

/-!
# Absolute layer for every reserved physical occurrence

Each occurrence has a single deadline and a single fault address
before the quantum run starts. Multiple qubit outputs of a single
gate share both its time and its address.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Seeds PortIndex)
open Route (Space)

namespace Calendar

variable {K r n k : ℕ} {A B : Type}

variable (hk : 0 < k)

noncomputable def begins : PortIndex K r n k → ℕ
  | .inl u => boundary K r (ownerAt hk K r n u)
  | .inr (j, a) => launch K j + within K r a

theorem row_begins (j : Fin (8 * k)) (i : Fin (n / 2 + 2)) :
    begins hk (.inl (reserve K r n k (j, i))) = boundary K r j := by
  rw [begins, owner_row]

theorem ends_by (a : PortIndex K r n k) :
    begins hk a + span (K + 1) ≤ depth K r k := by
  rcases a with u|⟨j, p⟩
  · rw [begins, ← contiguous, ← delivery]
    exact ends _ _ _
  rw [begins, add_assoc]
  exact (Nat.add_le_add_left (inside K p) _).trans (ends _ _ _)

noncomputable def instant : Key K r n k → ℕ
  | .inl (a, e) => begins hk a + (localTime e).val
  | .inr (.inl ((j, _), e)) => launch K j + seedTime e
  | .inr (.inr ⟨j, e⟩) => beginAt hk j + (jobTime j e).val

theorem strict (x : Key K r n k) : instant hk x < depth K r k := by
  rcases x with ⟨a, e⟩|⟨⟨j, _⟩, e⟩|⟨j, e⟩
  · exact (Nat.add_lt_add_left (localTime e).isLt _).trans_le (ends_by hk a)
  · exact (Nat.add_lt_add_left (in_seed e) _).trans_le (ends K r j)
  have h := Nat.add_lt_add_left (jobTime j e).isLt (beginAt hk j)
  rw [just_in_time] at h
  exact h.trans_le (in_time hk j).2

noncomputable def scheduled : Key K r n k ↪ Fin (depth K r k) × Location K r n k where
  toFun x := (⟨instant hk x, strict hk x⟩, idOf x)
  inj' := fun _ _ h => idOf.injective (Prod.mk.inj h).2

theorem detector_time (a : PortIndex K r n k) (q : Patches (K + 1)) :
    instant hk (.inl (a, .inr (.inr (q, .feedback)))) + 1 = begins hk a + span (K + 1) := by
  rw [instant, add_assoc]
  exact congrArg (begins hk a + ·) (Offset.feedback _)

theorem ancilla_time (a : PortIndex K r n k) (p s : Bool) :
    due hk (Job.ancilla a p s) = begins hk a + scan (K + 1) := by
  rcases a with _|⟨j, z⟩
  · rfl
  rw [Job.ancilla, attempt_due, before_bell, begins, add_assoc]

theorem replace_time (a : PortIndex K r n k) (b : Kind) :
    due hk (Job.extra a (.inr (.inl b))) = begins hk a + span (K + 1) := by
  rcases a with x|⟨j, z⟩
  · exact contiguous K r (ownerAt hk K r n x)
  rw [Job.extra, attempt_due, reset, begins, add_assoc]

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
