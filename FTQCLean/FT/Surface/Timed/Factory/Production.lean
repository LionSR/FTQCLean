/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Aligned

/-!
# Elapsed trace of the entire factory law

The indices identify the physical occurrence table at every node
and leaf. Children finish together before the parent round starts.
The retry constructor retains all three attempts, all rejection
tapes and the default state.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Packet)
open Relay.Ledger (SeedSpace)

namespace Clock

variable {K r : ℕ}

abbrev Markers (K r : ℕ) := Relay.Tree.Ports r → Local K → Stamp
abbrev Sources (K r : ℕ) := Relay.Tree.Seeds r → SeedSpace K → Stamp

inductive Production (K : ℕ) :
    (r : ℕ) → Markers K r → Sources K r → ℕ → Draw (Packet (K + 1)) → Prop
  | source (d : Markers K 0) (f : Sources K 0) (s : Leaf K)
      (wired : Seed.Wired (f ()) s)
      (raw : Timing.Encoded s.raw 6 (Raw.Idle.run s.raw))
      (grown : Growth (k := K) (growTime K) (grow K s.path)) :
      Production K 0 d f (6 + growTime K) s.draw
  | parallel {r t : ℕ} (d : Markers K (r + 1)) (f : Sources K (r + 1))
      (D : Retry → Panel (K + 1)) (C : Retry → QRM15Point → Draw (Packet (K + 1)))
      (kids : ∀ c u, Production K r (d ∘ Relay.Tree.branch r c u)
        (f ∘ Relay.Tree.child r c u) t (C c u))
      (plans : ∀ c, Aligned (D c))
      (lines : ∀ c a, Assigned (D c a) (d (Relay.Tree.slot r c a))) :
      Production K (r + 1) d f (t + roundTime K) (retry D C)

theorem produces (d : Markers K r) (f : Sources K r)
    (H : Relay.Tree.Ports r → Line (K + 1)) (F : Relay.Tree.Seeds r → Leaf K)
    (h : ∀ a, Assigned (H a) (d a)) (w : ∀ b, Seed.Wired (f b) (F b)) :
    Production K r d f (duration K r) (Tree.sample r H F) := by
  induction r with
  | zero =>
    rw [Tree.sample, duration_leaf]
    exact .source d f _ (w ()) (Timing.encoder _) (growth _)
  | succ r ih =>
    rw [Tree.sample, duration_next]
    exact .parallel d f _ _ (fun c u => ih _ _ _ _ (fun _ => h _) (fun _ => w _))
      (fun _ => aligned _) (fun _ _ => h _)

theorem Production.time {d : Markers K r} {f : Sources K r}
    {t : ℕ} {p : Draw (Packet (K + 1))} (h : Production K r d f t p) :
    t = duration K r := by
  induction h with
  | source => exact (duration_leaf _).symm
  | parallel _ _ _ _ _ _ _ ih =>
    rw [duration_next, ih 0 ⟨1, one_ne_zero⟩]

end Clock

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
