/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Attempt.Trace

/-!
# The private law in each protected tick

A growth step uses both strip circuits with their own prepared
ancillas. Standby, load and candidate traces are checked on those
same preparation samples, including all rejected attempt tapes.
The elapsed unit is a protected instruction with its supplies.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (Packet)

namespace Clock

variable {K k m r : ℕ}

inductive Growth :
    {k : ℕ} → ℕ → Process (PatchWord 1) (PatchWord (k + 1)) Unit → Prop
  | done : Growth (k := 0) 0 (Process.ret _ ())
  | stage {k t : ℕ} {G : Process (PatchWord 1) (PatchWord (k + 1)) Unit}
      (s : Stage k) (prev : Growth (k := k) t G) :
      Growth (k := k + 1) (t + 2) (G.thenDo s.process)

theorem growth (s : Stages K) :
    Growth (k := K) (2 * K) (grow K s) := by
  induction K with
  | zero => rw [grow, Nat.mul_zero]; exact .done
  | succ k ih =>
    rw [grow, Nat.mul_succ]
    exact .stage _ (ih _)

inductive Standby (D : Panel m) : List Addr → Hold.PairRun m → Prop
  | done : Standby D [] (Process.ret _ ())
  | idle (i : Addr) {l : List Addr} {G : Hold.PairRun m}
      (early : Standby D l G) :
      Standby D (l ++ [i]) (G.thenDo (Storage.tick (D i)))

theorem storage_trace (D : Panel m) (a : Fin k → Addr) :
    Standby D ((List.finRange k).map a) (Storage.waitFor k fun i => D (a i)) := by
  induction k with
  | zero =>
    rw [List.finRange_zero, List.map_nil, Storage.waitFor]
    exact .done
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, Storage.waitFor]
    exact .idle _ (ih (fun i => a i.castSucc))

structure Aligned (D : Panel m) : Prop where
  active : Trace (ports D) Timing.schedule (round D)
  distinct : (Timing.schedule.map Prod.fst).Nodup
  loads : Timing.schedule.filterMap Prod.snd = (univ : Finset QRM15Point).toList.reverse
  atLoad : ∀ u, ∃ l r : List Timing.Slot,
    Timing.schedule = l ++ (Timing.loadPort u, some u) :: r ∧
    l.length + 1 = (Timing.waiting u).length ∧ (Timing.waiting u).Nodup ∧
    Standby D (Timing.waiting u) (Storage.waitFor (Hold.delay u) fun i => D (Hold.address u i))

theorem aligned (D : Panel m) : Aligned D := by
  refine ⟨round_trace D, Timing.nodup, Timing.children, ?_⟩
  intro u
  obtain ⟨l, r, h, he⟩ := Timing.release_at u
  exact ⟨l, r, h, he.trans (Timing.waiting_length u).symm, Timing.waiting_nodup u,
    storage_trace D _⟩

/-- The clock indexes the entire private law, including rejected tapes. -/
inductive Production (K : ℕ) : ℕ → Draw (Packet (K + 1)) → Prop
  | source (s : Leaf K) {t : ℕ} (raw : Timing.Encoded s.raw 6 (Raw.Idle.run s.raw))
      (grown : Growth (k := K) t (grow K s.path)) :
      Production K (6 + t) s.draw
  | parallel {t : ℕ} (D : Retry → Panel (K + 1))
      (C : Retry → QRM15Point → Draw (Packet (K + 1)))
      (kids : ∀ c u, Production K t (C c u)) (plans : ∀ c, Aligned (D c)) :
      Production K (t + Timing.schedule.length) (retry D C)

theorem produces (H : Relay.Tree.Ports r → Line (K + 1)) (F : Relay.Tree.Seeds r → Leaf K) :
    Production K (Timing.ticks K r) (Tree.sample r H F) := by
  induction r with
  | zero =>
    rw [Tree.sample, Timing.ticks, Nat.mul_zero, Nat.add_zero]
    exact .source _ (Timing.encoder _) (growth _)
  | succ r ih =>
    have clock : Timing.ticks K (r + 1) = Timing.ticks K r + Timing.schedule.length := by
      rw [Timing.length, Timing.ticks, Timing.ticks, Nat.mul_succ]
      omega
    rw [clock, Tree.sample]
    exact .parallel _ _ (fun c u => ih _ _) (fun c => aligned _)

theorem ready {Ω : Type} {n : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (ω : Ω) (v : Stock K r n k) (j : Fin (8 * k)) :
    Production K (Timing.ticks K r) (root path L ω v j) :=
  produces _ _

end Clock

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
