/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Calendar
import FTQCLean.FT.Surface.Factory.Source.Pace

/-!
# Equal completion times for all children and all repeated attempts

The schedule is in ticks of the register-instruction model. It takes
one tick for the parallel raw preparations, one per encoder CNOT,
one per growth strip and one per protected candidate instruction.
A waiting child gets one noisy recovery during each tick up to and
including its injection sweep. Each level runs the three attempts in
parallel on separate patches and selects at their common endpoint.

The indexed object is the complete private draw at the given physical
seed. Its law includes the zero fallback and every rejected attempt.
A product of private instruments at a fixed seed does not require
independence of the physical marks. The tick durations are modeling
conventions. They are not elementary gate or geometric routing times.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Timing

variable {m K r k s : ℕ}

/-- A fixed trace for the active circuit and one standby trace per
label, ending at the sweep just before the load of that label. -/
structure Aligned (D : Addr → Device m) : Prop where
  active : Trace (ports D) schedule (round D)
  distinct : (schedule.map Prod.fst).Nodup
  loads : schedule.filterMap Prod.snd = (univ : Finset QRM15Point).toList.reverse
  atLoad : ∀ u, ∃ l r : List Slot, schedule = l ++ (loadPort u, some u) :: r ∧
    l.length + 1 = (waiting u).length ∧
    (waiting u).Nodup ∧ Standby D (waiting u) (Hold.storage (Hold.delay u) (Hold.faults D u))

theorem aligned (D : Addr → Device m) : Aligned D := by
  refine ⟨round_trace D, nodup, children, ?_⟩
  intro u
  obtain ⟨l, r, h, he⟩ := release_at u
  exact ⟨l, r, h, he.trans (waiting_length u).symm, waiting_nodup u, waiting_trace D u⟩

/-- A timed realization of the actual law. At a node all 45 children
start together and finish at the same time. The child release traces
overlap the candidate as certified by `Aligned`. The simultaneous
three-attempt selector needs no further storage of accepted outputs. -/
inductive Production (K : ℕ) : ℕ → Draw (Patch (K + 1)) → Prop
  | source (P : Raw.Idle.Faults) (F : Expansion.History K) {t : ℕ}
      (raw : Encoded P 6 (Raw.Idle.run P)) (grown : Growth (k := K) t (Expansion.grow K F)) :
      Production K (6 + t) (Raw.Idle.supply F P)
  | parallel {t : ℕ} (D : Retry → Addr → Device (K + 1))
      (C : Retry → QRM15Point → Draw (Patch (K + 1)))
      (kids : ∀ c u, Production K t (C c u)) (plans : ∀ c, Aligned (D c)) :
      Production K (t + schedule.length) (retry D C)

def ticks (K r : ℕ) := 6 + 2 * K + 1146 * r

variable {Ω Loc : Type} [DecidableEq Loc] (path : Ω → Finset Loc)
  (L : Raw.Marks Ω Loc (K + 1))

theorem placed (ω : Ω) (e : Layout.Tree 24 K r ↪ Loc) :
    Production K (ticks K r)
      ((Layout.place path (Raw.Idle.values path L) r e).tree.sample ω) := by
  induction r with
  | zero =>
    rw [Layout.place]
    change Layout.SourceAddr 24 K ↪ Loc at e
    change Production K (ticks K 0)
      ((Layout.source path (Raw.Idle.values path L) e).sample ω)
    rw [Raw.Idle.sample_eq path L e ω, ticks, Nat.mul_zero, Nat.add_zero]
    exact .source _ _ (encoder _) (growth _)
  | succ r ih =>
    rw [Layout.place]
    have clock : ticks K (r + 1) = ticks K r + schedule.length := by
      rw [length, ticks, ticks, Nat.mul_succ]
      omega
    rw [clock]
    exact .parallel
      (fun c => Node.run (Layout.node path (Raw.Idle.values path L) e c) ω)
      (fun c u => (Layout.place path (Raw.Idle.values path L) r
        ((Layout.child 24 K r c u).trans e)).tree.sample ω)
      (fun c u => ih _) (fun c => aligned _)

variable [DecidableEq (Layout.Locations 24 K r k s)]

theorem grid (path : Ω → Finset (Layout.Locations 24 K r k s))
    (L : Raw.Marks Ω (Layout.Locations 24 K r k s) (K + 1))
    (ω : Ω) (i : Fin k) (j : Fin s) :
    Production K (ticks K r)
      ((Layout.grid path (Raw.Idle.values path L) i j).plant.sample ω) :=
  placed path L ω ((Layout.right _ _).trans (Layout.fix (i, j)))

end Timing

end LatticeSurgery.Seam.Parallel.Register.Factory
