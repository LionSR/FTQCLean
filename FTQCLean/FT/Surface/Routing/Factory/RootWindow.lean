/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.RootPlan

/-!
# A root reservation including all earlier ancilla work

The raw launch alone starts too late for a general preparatory scan.
Reserve a full startup interval before each launch. All jobs on the
tree, including strip supplies, finish by the handoff boundary.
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

namespace RootPlan

open Calendar (Key)

def early (K j : ℕ) := (j + 1) * span (K + 1)

def during (K r j t : ℕ) := early K j ≤ t ∧ t < early K j + start K r

theorem range (K r j t : ℕ) : during K r j t ↔
    early K j ≤ t ∧ t < boundary K r (j + 1) := by
  rw [during, boundary, early, add_comm (start K r)]

theorem enclosed (K r j u : ℕ) (h : u < duration K r) :
    during K r j (launch K j + u) := by
  rw [during, early, launch, start]
  omega

theorem prepared (j : Fin (8 * k)) (s : Basis.Slot K r n k)
    (e : (Job.circuit s).Event) (u : ℕ) (a : Epoch.due s = launch K j + u)
    (b : u ≤ duration K r) : during K r j (Epoch.time (.inr (.inr ⟨s, e⟩))) := by
  have h := (Epoch.ready s).1.trans a
  have c := Calendar.cost_bound s
  have g := (Calendar.jobTime s e).isLt
  rw [Epoch.job_time, during, start, early]
  rw [launch] at h
  omega

theorem interval (n : ℕ) (j : Fin (8 * k)) (x : Template K r) :
    during K r j (Epoch.time (cell n j x)) := by
  rcases x with ⟨a, e⟩|⟨b, e⟩|⟨⟨a, x⟩|⟨b, i, p, _|_⟩, e⟩
  · rw [cell, Epoch.port_time, Epoch.branch, add_assoc]
    exact enclosed _ _ _ _ ((Nat.add_lt_add_left (Calendar.localTime e).isLt _).trans_le
      (Calendar.inside K a))
  · rw [cell, Epoch.seed_time]
    exact enclosed _ _ _ _ (Calendar.in_seed e)
  · rw [cell]
    exact prepared (n := n) (K := K) (r := r) j (.inl (.inr (j, a), x)) e _
      (Epoch.tree K r n j a x) (Calendar.finish_by K a x)
  · rw [cell]
    exact prepared (n := n) (K := K) (r := r) j (.inr ((j, b), i, p, false)) e _
      (Epoch.strip n j b i p false) (Calendar.in_strip i false)
  rw [cell]
  exact prepared (n := n) (K := K) (r := r) j (.inr ((j, b), i, p, true)) e _
    (Epoch.strip n j b i p true) (Calendar.in_strip i true)

def capacity (K r : ℕ) := banks (start K r) (span (K + 1))

theorem start_pos (K r : ℕ) : 0 < start K r := (positive K r).trans_le (Nat.le_add_left _ _)

theorem capacity_bound (K r : ℕ) :
    capacity K r ≤ 3 * (K + 2) + overlap K r := by
  apply (banks_le (start_pos K r) (nonempty _) _).mpr
  rw [Nat.add_mul]
  refine Nat.add_le_add ?_ ((banks_le (positive K r) (nonempty _) _).mp le_rfl)
  rw [startupTime, span, scan]
  nlinarith

def bank (K r j : ℕ) : Fin (capacity K r) :=
  ⟨j % capacity K r, Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem exclusive {i j t : ℕ} (a : during K r i t) (b : during K r j t)
    (e : bank K r i = bank K r j) : i = j := by
  simp only [during, early, Nat.succ_mul] at a b
  exact separate (base := span (K + 1)) (t := t) (start_pos K r) (nonempty _)
    (by omega) (by omega) (congrArg Fin.val e)

end RootPlan

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
