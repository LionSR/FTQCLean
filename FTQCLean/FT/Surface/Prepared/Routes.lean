/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Jobs

/-!
# Fixed routes for the preparation errors

Ordinary Bell inputs go to the two corresponding pulses. An extra
preparation has its own comparison origin whose only pulse is a
feedback mark. This is a proof index, with no extra physical gate.
The two growth strips use opposite sides of the same endpoint.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay.Ledger (Index)
open Bell (Pulse Endpoint)

namespace Route

abbrev Channel (A : Type) := A × Option Extra
abbrev LineIndex (K : ℕ) (A B : Type) := Index K (Channel A) B
abbrev Address (K : ℕ) (A B : Type) := Scanned.Wiring.All K (Channel A) B
abbrev End (K : ℕ) (A B : Type) := Endpoint (LineIndex K A B) (K + 1)
abbrev Point (K : ℕ) (A B : Type) := Σ j : Job K A B, Job.Shape j

variable {K : ℕ} {A B : Type}

def index : Job K A B → LineIndex K A B
  | .inl (a, .inl _) => .inl (a, none)
  | .inl (a, .inr z) => .inl (a, some z)
  | .inr (b, i, _, _) => .inr (b, i)

def side : Job K A B → Bool
  | .inl (_, .inl (_, s)) => s
  | .inl (_, .inr _) => false
  | .inr (_, _, _, s) => s

def basis (p : Bool) : Pulse := if p then .plus else .zero

def pulse : Job K A B → Pulse
  | .inl (_, .inl (p, _)) => basis p
  | .inl (_, .inr _) => .feedback
  | .inr (_, _, p, _) => basis p

def point : (j : Job K A B) → Job.Shape j ↪ Patches (K + 1)
  | .inl (_, .inl (_, false)) => Layout.left _ _
  | .inl (_, .inl (_, true)) => Layout.right _ _
  | .inl (_, .inr _) => Layout.left _ _
  | .inr (_, i, _, false) => Relay.Ledger.Growth.first i
  | .inr (_, i, _, true) => Relay.Ledger.Growth.second i

def leg : Patches (K + 1) → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem at_side (j : Job K A B) (p : Job.Shape j) : leg (point j p) = side j := by
  rcases j with ⟨_, ⟨_, _|_⟩|_⟩|⟨_, _, _, _|_⟩ <;> rfl

def decode : End K A B → Job K A B
  | ((.inl (a, none), u), t) => Job.ancilla a (decide (t = .plus)) (leg u)
  | ((.inl (a, some z), _), _) => Job.extra a z
  | ((.inr (b, i), u), t) => Job.strip b i (decide (t = .plus)) (leg u)

def dest (x : Point K A B) : End K A B := ((index x.1, point x.1 x.2), pulse x.1)

theorem back (j : Job K A B) (p : Job.Shape j) : decode (dest ⟨j, p⟩) = j := by
  rcases j with ⟨_, ⟨_|_, _|_⟩|_⟩|⟨_, _, _|_, _|_⟩ <;> rfl

def bundle : Point K A B ↪ End K A B where
  toFun := dest
  inj' := by
    rintro ⟨j, p⟩ ⟨k, q⟩ h
    have e := congrArg decode h
    rw [back, back] at e
    subst k
    exact congrArg (Sigma.mk j) ((point j).injective (Prod.mk.inj (Prod.mk.inj h).1).2)

def cell : End K A B ↪ Address K A B :=
  (Layout.right _ _).trans (Layout.left _ _)

def wire : Point K A B ↪ Address K A B := bundle.trans cell

theorem used (x : Point K A B) : Scanned.Wiring.Used (wire x) :=
  fun _ _ h => Sum.inr_ne_inl (Sum.inl.inj h)

end Route

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
