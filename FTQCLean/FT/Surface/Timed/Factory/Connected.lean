/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Encoder

/-!
# Wiring both strips at each distance

The first rectangular extraction and the second square extraction
use the two sides of the same reserved stage. Each has its own
terminal marks. The two tables cannot alias even at equal coordinates.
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

abbrev firstScan (i : ℕ) := rectRound (i + 2) (i + 1)
abbrev secondScan (i : ℕ) := rectRound (i + 2) (i + 2)

def first (i : Fin K) (q : First i.val) (t : Pulse) : SeedSpace K :=
  .inr ((i, Relay.Ledger.Growth.first i q), t)

def second (i : Fin K) (q : Second i.val) (t : Pulse) : SeedSpace K :=
  .inr ((i, Relay.Ledger.Growth.second i q), t)

theorem apart_sides (i j : Fin K) (q : First i.val) (z : Second j.val) (t u : Pulse) :
    first i q t ≠ second j z u := by
  intro h
  exact Sum.inl_ne_inr (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).1).2

structure Connected (l : SeedSpace K → Stamp) (i : Fin K) (s : Stage i.val) : Prop where
  a : ∀ e : (firstScan i.val).Events (i.val + 1),
    let z := (firstScan i.val).embed (i.val + 1) e
    GrowthDraw.a s.scans z.1 z.2 = l (.inl (.inr ⟨i, .inl e⟩))
  b : ∀ e : (secondScan i.val).Events (i.val + 1),
    let z := (secondScan i.val).embed (i.val + 1) e
    GrowthDraw.b s.scans z.1 z.2 = l (.inl (.inr ⟨i, .inr e⟩))
  left : s.left.base = Bell.packet (fun q t => l (first i q t))
  right : s.right.base = Bell.packet (fun q t => l (second i q t))

structure Wired (l : SeedSpace K → Stamp) (s : Leaf K) : Prop where
  raw : ∀ e, s.raw e = l (.inl (.inl (Raw.Idle.index e)))
  stages : ∀ i, Connected l i (s.path i)

variable [Fintype A] [Fintype B]
    (path : Ω → Finset (Space K A B)) (L : Ω → Space K A B → Stamp)

theorem wired [DecidableEq B] (ω : Ω) (v : Inputs K A B) (b : B) :
    Wired (strike path L ω b) (Route.leaf path (fuse L) ω v b) := by
  refine ⟨raw path L ω v b, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun e => encoder_at path L ω b (.inr ⟨i, .inl e⟩)
  · exact fun e => encoder_at path L ω b (.inr ⟨i, .inr e⟩)
  · apply congrArg Bell.packet
    exact funext fun q => funext fun t => pulse_at path L ω b i (Relay.Ledger.Growth.first i q) t
  · apply congrArg Bell.packet
    exact funext fun q => funext fun t => pulse_at path L ω b i (Relay.Ledger.Growth.second i q) t

end Seed

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
