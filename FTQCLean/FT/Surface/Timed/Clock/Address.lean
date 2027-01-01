/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Window

/-!
# Joint physical address book of the timed ports

Each static port reserves memory and surgery alternatives. They
have disjoint extraction regions and use the same terminal. The
choice is made by the controller before that layer is run.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Route (Existing Space Address keep core base stamps)
attribute [local instance] Relay.Ledger.Port.eqInstruction
open Memory.Extraction (Plan single)
open Scanned.Wiring (directDraw)

variable {K : ℕ} {Ω A B : Type}
open Bell (Pulse)
open Memory.Extraction (pairRound)
open Scanned.Wiring (original)
open Relay.Ledger (portPath)

abbrev Recovery (K : ℕ) := (pairRound (K + 1)).Events (K + 1)
abbrev Join (K : ℕ) := (Merged.checks (K + 1)).Events (K + 1)
abbrev Local (K : ℕ) := Recovery K ⊕ Join K ⊕ Patches (K + 1) × Pulse

def pairSite (a : A) (e : Recovery K) : Existing K A B :=
  ⟨.inl (.inl (.inl (a, .inr (.inl e)))), fun _ _ h =>
    Sum.inr_ne_inl (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))).2⟩

theorem pair_apart {a b : A} {e f : Recovery K}
    (h : pairSite (B := B) a e = pairSite b f) : a = b ∧ e = f := by
  have v := Prod.mk.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val h))))
  exact ⟨v.1, Sum.inl.inj (Sum.inr.inj v.2)⟩

def place : (A × Local K) ↪ Existing K A B where
  toFun
    | (a, .inl e) => pairSite a e
    | (a, .inr (.inl e)) => Scanned.Wiring.scan a e
    | (a, .inr (.inr (q, t))) => pulse a q t
  inj' := by
    rintro ⟨a, e|e|⟨q, t⟩⟩ ⟨b, f|f|⟨z, u⟩⟩ h
    · obtain ⟨rfl, rfl⟩ := pair_apart h
      rfl
    · exact (Sum.inl_ne_inr (congrArg Subtype.val h)).elim
    · exact (Sum.inl_ne_inr (Sum.inl.inj (congrArg Subtype.val h))).elim
    · exact (Sum.inr_ne_inl (congrArg Subtype.val h)).elim
    · obtain ⟨rfl, rfl⟩ := Scanned.Wiring.distinct h
      rfl
    · exact (Sum.inr_ne_inl (congrArg Subtype.val h)).elim
    · exact (Sum.inr_ne_inl (Sum.inl.inj (congrArg Subtype.val h))).elim
    · exact (Sum.inl_ne_inr (congrArg Subtype.val h)).elim
    · obtain ⟨rfl, rfl, rfl⟩ := separate h
      rfl

def address : (A × Local K) ↪ Space K A B := place.trans (Layout.left _ _)

theorem unchanged (L : Ω → Space K A B → Stamp) (ω : Ω) (a : A) (e : Local K) :
    fuse L ω (address (a, e)) = L ω (address (a, e)) := by
  rcases e with _|_|⟨_, _⟩ <;> rfl

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
