/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Jobs

/-!
# Physical seed addresses

Raw encoders, growth scans and growth terminals have distinct
addresses for each leaf, disjoint from the register, candidate
operations and standby lines. The final-read convention preserves
every seed mark.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Seed
open Route (Existing Space keep base stamps)
open Scanned.Wiring (original)
open Relay.Ledger (seedPort seedPath SeedSpace LeafEvent)
open Relay.Ledger.Growth (First Second)
open Memory.Extraction (rectRound GrowthDraw LeafDraw)
open Bell (Pulse)

variable {K : ℕ} {Ω A B : Type}

def includeSeed (b : B) (e : SeedSpace K) : Existing K A B :=
  ⟨.inl (seedPort b e), fun a o h => by
    cases e with
    | inl e => exact Sum.inr_ne_inl (Sum.inl.inj (Sum.inl.inj h))
    | inr t => exact Sum.inr_ne_inl (Sum.inl.inj h)⟩

def place : (B × SeedSpace K) ↪ Existing K A B where
  toFun x := includeSeed x.1 x.2
  inj' := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    have eq : seedPort (A := A) a x = seedPort b y :=
      Sum.inl.inj (congrArg Subtype.val h)
    have e : a = b := by_contra fun ne => Relay.Ledger.seed_apart ne _ _ eq
    subst b
    exact congrArg (Prod.mk a) ((seedPort a).injective eq)

def address : (B × SeedSpace K) ↪ Space K A B := place.trans (Layout.left _ _)

theorem apart (b : B) (e : SeedSpace K) (a : A) (u : Local K) :
    address (b, e) ≠ Timed.address (a, u) := by
  intro h
  have z := congrArg Subtype.val (Sum.inl.inj h)
  rcases e with _|⟨⟨_, _⟩, _⟩ <;> rcases u with _|_|⟨_, _⟩
  · exact Sum.inr_ne_inl (Sum.inl.inj (Sum.inl.inj z))
  · exact Sum.inl_ne_inr z
  · exact Sum.inl_ne_inr (Sum.inl.inj z)
  · exact Sum.inr_ne_inl (Sum.inl.inj z)
  · exact Sum.inl_ne_inr z
  exact Sum.inr_ne_inl (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj z))).1).1

theorem unchanged (L : Ω → Space K A B → Stamp) (ω : Ω) (b : B) (e : SeedSpace K) :
    fuse L ω (address (b, e)) = L ω (address (b, e)) := by
  cases e <;> rfl

variable [Fintype A] [Fintype B]
    (path : Ω → Finset (Space K A B)) (L : Ω → Space K A B → Stamp)

noncomputable def strike (ω : Ω) (b : B) (e : SeedSpace K) : Stamp :=
  if address (b, e) ∈ path ω then L ω (address (b, e)) else 0

theorem seed_at (ω : Ω) (b : B) (e : SeedSpace K) :
    stamps path (fuse L) ω (keep (includeSeed b e)) = strike path L ω b e := by
  simp only [stamps, Route.retained, Route.saved, strike]
  exact congrArg (fun z => if address (b, e) ∈ path ω then z else 0) (unchanged L ω b e)

end Seed

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
