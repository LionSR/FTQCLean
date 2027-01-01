/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Strip
import FTQCLean.FT.Surface.Timed.Factory.Trace

/-!
# Synchronized implementation of one private round

Each strip occupies its own native scan and Bell layers. The active
address fixes the position of every six-patch step. A child and its
companion are protected through the last pulse of the very step
which consumes that child.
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
open Prepared.Clock (Standby storage_trace)

namespace Clock

variable {K k m r : ℕ}

inductive Growth :
    {k : ℕ} → ℕ → Process (PatchWord 1) (PatchWord (k + 1)) Unit → Prop
  | done : Growth (k := 0) 0 (Process.ret _ ())
  | stage {k t : ℕ} {G : Process (PatchWord 1) (PatchWord (k + 1)) Unit}
      (s : Stage k) (prev : Growth (k := k) t G) :
      Growth (k := k + 1) (t + span (k + 1) + span (k + 1)) (G.thenDo s.process)

theorem growth (s : Stages K) :
    Growth (k := K) (growTime K) (grow K s) := by
  induction K with
  | zero => rw [grow, growTime]; exact .done
  | succ k ih =>
    rw [grow, growTime]
    exact .stage _ (ih _)

structure Aligned (D : Panel (K + 1)) : Prop where
  active : Trace (Prepared.Clock.ports D) Timing.schedule (round D)
  distinct : (Timing.schedule.map Prod.fst).Nodup
  loads : Timing.schedule.filterMap Prod.snd = (univ : Finset QRM15Point).toList.reverse
  atLoad : ∀ u, ∃ l r : List Timing.Slot,
    Timing.schedule = l ++ (Timing.loadPort u, some u) :: r ∧
    l.length + 1 = (Timing.waiting u).length ∧ (Timing.waiting u).Nodup ∧
    Standby D (Timing.waiting u) (Storage.waitFor (Hold.delay u) fun i => D (Hold.address u i))
  waiting : ∀ u i, Calendar.positionAt K (Hold.address u i) = i.val * span (K + 1)
  loadTime : ∀ u i, Calendar.positionAt K (.inl (Timing.loadPort u, i)) + span (K + 1) =
    Hold.delay u * span (K + 1)
  order : ∀ l r a u, Timing.schedule = l ++ (a, u) :: r →
    ∀ i, Calendar.positionAt K (.inl (a, i)) = l.length * span (K + 1)
  elapsed : Timing.schedule.length * span (K + 1) = roundTime K

theorem aligned (D : Panel (K + 1)) : Aligned D := by
  refine ⟨round_trace D, Timing.nodup, Timing.children, ?_, fun _ _ => rfl,
    Calendar.synchronized K, ?_, ?_⟩
  · intro u
    obtain ⟨l, r, h, he⟩ := Timing.release_at u
    exact ⟨l, r, h, he.trans (Timing.waiting_length u).symm, Timing.waiting_nodup u,
      storage_trace D _⟩
  · intro l r a u he i
    rw [Calendar.positionAt, Calendar.active, Calendar.position _ _ _ _ he]
  rw [Timing.length, roundTime]

end Clock

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
