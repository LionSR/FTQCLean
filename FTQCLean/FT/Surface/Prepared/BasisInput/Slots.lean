/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.BasisInput.Pulse

/-!
# An address for each input data patch

Each register port reserves two zero preparations in roles which
would be used by the storage and retry circuits on factory ports.
The first role already supplies the work patch. The second role
of each of the first n register rows supplies one input data patch.
The choice is static. No factory or reset uses these addresses.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Basis

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (compile steps compile_correct)
open Sweep.Latency.Concurrent (group)
open Initialization (Block Square)

variable {K r n k : ℕ}

abbrev Slot (K r n k : ℕ) := Job K (PortIndex K r n k) (Seeds r k)

theorem capacity (n W : ℕ) (hk : 0 < k) : n ≤ steps n W k := by
  rw [steps, Sweep.Latency.count, Sweep.Latency.pairs, Sweep.width]
  have h := Nat.mul_le_mul_left (1 + (W * (n / 2 + 1) + (n / 2 + 1)))
    (show 8 ≤ 8 * k by omega)
  omega

def atData (K r : ℕ) (hk : 0 < k) : Fin n ↪ RowIndex K r n k where
  toFun i := ⟨i.val, i.isLt.trans_le (capacity n _ hk)⟩
  inj' _ _ h := Fin.ext (congrArg (fun a : RowIndex K r n k => a.val) h)

def first (K r n : ℕ) (hk : 0 < k) : RowIndex K r n k :=
  ⟨0, by
    rw [steps, Sweep.Latency.count]
    exact Nat.mul_pos (by omega) (by omega)⟩

def site (a : RowIndex K r n k) : Slot K r n k := Job.extra (.inl a) (.inr (.inr true))

def value (x : Logical.Bits n) (a : RowIndex K r n k) : F2 :=
  if h : a.val < n then x ⟨a.val, h⟩ else 0

theorem value_at (hk : 0 < k) (x : Logical.Bits n) (i : Fin n) :
    value x (atData K r hk i) = x i := dite_eq_left i.isLt

theorem unique (i j : RowIndex K r n k) (e : site i = site j) : i = j :=
  Sum.inl.inj (Prod.mk.inj (Sum.inl.inj e)).1

theorem separate (i : RowIndex K r n k) (a : PortIndex K r n k) :
    site i ≠ Route.workJob a := by
  intro e
  have h : true = false :=
    Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Prod.mk.inj (Sum.inl.inj e)).2))
  contradiction

universe u

def fill {D : Slot K r n k → Type u} (base : ∀ j, D j)
    (load : ∀ a, D (site a)) : ∀ j, D j
  | .inl (.inl i, .inr (.inr (.inr true))) => load i
  | j => base j

theorem original {D : Slot K r n k → Type u} (base : ∀ j, D j)
    (load : ∀ a, D (site a)) (j : Slot K r n k) (ne : ¬ ∃ a, j = site a) :
    fill base load j = base j := by
  rcases j with ⟨(i|a), x⟩|s
  · rcases x with p|(u|v|(_|_))
    · rfl
    · rfl
    · rfl
    · rfl
    exact (ne ⟨i, rfl⟩).elim
  · rfl
  rfl

end Basis

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
