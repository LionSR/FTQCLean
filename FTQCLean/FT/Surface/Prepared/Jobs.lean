/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Kinds
import FTQCLean.FT.Surface.Initialization.Lots
import FTQCLean.FT.Surface.Register.Thresholds.Circuit

/-!
# Which preparations a protected instruction can request

Each instruction has two zero and two plus Bell inputs. It also
reserves the reset alternatives, initial patches for a distillation
attempt, a companion for a waiting packet, and a default on rejection.
Each growth step uses two inputs per strip at that strip's own size.
Roles are assigned before faults and before the controller runs.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open SurfaceGrowth
open Relay.Ledger.Growth (First Second)

/-- Initial register position zero is the work patch.
The other five patches start in plus. -/
def startup (i : Fin 6) : Kind := .basis (decide (i ≠ 0))

abbrev Extra := Fin 6 ⊕ Kind ⊕ Bool

def flavor : Extra → Kind
  | .inl i => startup i
  | .inr (.inl b) => b
  | .inr (.inr _) => .basis false

abbrev Aim := (Bool × Bool) ⊕ Extra

def purpose : Aim → Kind
  | .inl (p, _) => .basis p
  | .inr z => flavor z

abbrev Job (K : ℕ) (A B : Type) := (A × Aim) ⊕ B × Fin K × Bool × Bool

variable {K : ℕ} {A B : Type}

namespace Job

abbrev Shape : Job K A B → Type
  | .inl _ => SurfaceQubit (K + 1)
  | .inr (_, i, _, false) => First i.val
  | .inr (_, i, _, true) => Second i.val

instance finite : (j : Job K A B) → Fintype (Shape j)
  | .inl _ => inferInstanceAs (Fintype (SurfaceQubit (K + 1)))
  | .inr (_, i, _, false) => inferInstanceAs (Fintype (First i.val))
  | .inr (_, i, _, true) => inferInstanceAs (Fintype (Second i.val))

instance eqShape : (j : Job K A B) → DecidableEq (Shape j)
  | .inl _ => inferInstanceAs (DecidableEq (SurfaceQubit (K + 1)))
  | .inr (_, i, _, false) => inferInstanceAs (DecidableEq (First i.val))
  | .inr (_, i, _, true) => inferInstanceAs (DecidableEq (Second i.val))

noncomputable def wide (i : Fin K) :=
  rectangle (i.val + 2) (i.val + 1) (Nat.le_succ _) le_rfl

noncomputable def tall (i : Fin K) := square (i.val + 2)

noncomputable def circuit : (j : Job K A B) → Recipe (Shape j)
  | .inl (_, x) => (purpose x).prepare (K + 1)
  | .inr (_, i, p, false) => (wide i).circuit p
  | .inr (_, i, p, true) => (tall i).circuit p

noncomputable def proof : (j : Job K A B) → (circuit j).Model
  | .inl (_, x) => (purpose x).model (K + 1)
  | .inr (_, i, p, false) => (wide i).model p
  | .inr (_, i, p, true) => (tall i).model p

def ancilla (a : A) (p side : Bool) : Job K A B := .inl (a, .inl (p, side))
def extra (a : A) (z : Extra) : Job K A B := .inl (a, .inr z)
def strip (b : B) (i : Fin K) (p side : Bool) : Job K A B := .inr (b, i, p, side)

theorem goal (a : A) (x : Aim) :
    (proof (.inl (a, x) : Job K A B)).goal = Target.ket (K + 1) (purpose x).target :=
  Kind.goal _ _

theorem area {a b : ℕ} (ha : a ≤ K + 1) (hb : b ≤ K + 1) :
    Fintype.card (Qubit a b) + 1 ≤ 3 * (K + 2) ^ 2 := by
  simp only [Qubit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul ha hb, Nat.mul_le_mul (Nat.succ_le_succ ha) (Nat.succ_le_succ hb)]

theorem capacity (j : Job K A B) :
    Fintype.card (circuit j).Event ≤ 765 * (K + 2) ^ 4 := by
  have h (n : ℕ) (hn : n ≤ 3 * (K + 2) ^ 2) :
      85 * n ^ 2 ≤ 765 * (K + 2) ^ 4 := by
    refine (Nat.mul_le_mul_left 85 (Nat.pow_le_pow_left hn 2)).trans_eq ?_
    ring
  rcases j with ⟨a, x⟩|⟨b, i, p, _|_⟩
  · exact ((purpose x).size _).trans (h _ (area le_rfl le_rfl))
  · exact ((wide i).capacity p).trans ((Nat.mul_le_mul_right _ (by decide : 84 ≤ 85)).trans
      (h _ (area (by omega) (by omega))))
  · exact ((tall i).capacity p).trans ((Nat.mul_le_mul_right _ (by decide : 84 ≤ 85)).trans
      (h _ (area (by omega) (by omega))))

end Job

abbrev Inputs (K : ℕ) (A B : Type) := Lots.State (@Job.Shape K A B)
abbrev Event (K : ℕ) (A B : Type) := Lots.Event (@Job.circuit K A B)

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
