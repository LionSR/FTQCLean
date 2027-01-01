/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Exposed
import FTQCLean.FT.Surface.Live.Relay.Capacity

/-!
# One feedback fault on the first candidate of a physical factory

Fix the candidate, port and corner before any fault or private tape
is drawn. Use exactly one Bernoulli fault on that feedback pulse.
All raw encoder and growth regions are disjoint from this event.
The trial uses the same physical address and label types as the
public output theorem.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

namespace Corner

open Memory.Extraction (DeviceDraw)
open Bell.LastPulse (corner_seen)
open Sweep.Latency.Concurrent.Live (q rate small)
open SurfaceDelivery (injWeight)

variable {k : ℕ}

def position (K r n : ℕ) (j : Fin (8 * k)) (i : Fin 4) : PortIndex K (r + 1) n k :=
  .inr (j, Tree.slot r 0 (finalAddr i))

def pulse (K r n : ℕ) (j : Fin (8 * k)) (i : Fin 4) : Location K (r + 1) n k :=
  .inr ((.inl (position K r n j i), .inr (.inl (0, 0))), .feedback)

def path (K r n : ℕ) (j : Fin (8 * k)) (i : Fin 4) :=
  LastPulse.path (pulse K r n j i)

def labels (K r n k : ℕ) : FaultLabels Bool K (r + 1) n k where
  mark _ _ := ((1, 0), 0)
  merge _ _ := ⟨fun _ => [], 0, 0⟩

def mark (K : ℕ) (u : Patches (K + 1)) (t : Pulse) : Memory.Extraction.Stamp :=
  if t = .feedback then ((if u = .inr (.inl (0, 0)) then 1 else 0, 0), 0) else 0

variable (K r n : ℕ) (j : Fin (8 * k)) (i : Fin 4)

theorem fired :
    (Ledger.row (path K r n j i) (labels K r n k) true (position K r n j i)).last =
      packet (mark K) := by
  change packet (stampAt (path K r n j i true) _
    (.inl (position K r n j i))) = packet (mark K)
  apply congrArg packet
  funext u t
  cases t <;> simp [stampAt, path, LastPulse.path, pulse, mark, labels]
  split <;> rfl

theorem seen :
    Seen (Ledger.row (path K r n j i) (labels K r n k) true (position K r n j i)) := by
  rw [Seen, fired]
  have eq : (side (packet (mark K)).release true).1 = Pi.single (.inl (0, 0)) 1 := by
    funext u
    simp [side, Bell.Draw.release, Bell.Draw.total, packet, Bell.layer, carryNext, carryFirst,
      Bell.residual, create, Bell.consume, mark, Pi.single_apply]
  rw [eq]
  exact corner_seen K

theorem untouched (b : Bool) (a : Seeds (r + 1) k) :
    Ledger.seedPath (path K r n j i) a b = ∅ := by
  ext x
  rw [Ledger.seedPath, Ledger.mem_restrict]
  have ne : Ledger.seedPort a x ≠ pulse K r n j i := by cases x <;> intro h <;> cases h
  cases b <;> simp [path, LastPulse.path, ne]

theorem no_failure {X Ω : Type} {p : Ω → Finset X} {S : Finset X} {E : Ω → Prop}
    {b : ℝ} {ω : Ω} (h : Witnessed p (fun _ => 0) S E b)
    (small : b < 1) (clear : p ω = ∅) : ¬ E ω := by
  intro bad
  obtain ⟨F, _, cover, cost⟩ := h
  obtain ⟨u, hu, sub⟩ := cover ω bad
  rw [clear] at sub
  have e : u = ∅ := subset_empty.mp sub
  have high : (1 : ℝ) ≤ F.enumerator (fun _ => 0) := by
    unfold BadFamily.enumerator
    exact le_trans (by rw [e, prod_empty]) (single_le_sum
      (f := fun v : Finset X => ∏ _x ∈ v, (0 : ℝ))
      (fun _ _ => prod_nonneg fun _ _ => le_rfl) hu)
  exact small.not_ge (high.trans cost)

theorem leaf_clear (b : Bool) (a : Seeds (r + 1) k) :
    ¬ (Ledger.factoryLeaf (path K r n j i) (labels K r n k) b a).Bad := by
  have bound := Ledger.Growth.bound (Ledger.seedPath (path K r n j i) a)
    (Ledger.seedMarks (labels K r n k) a) (ρ := fun _ => 0) (fun _ => le_rfl)
    (fun _ => Sweep.Latency.Concurrent.Live.rate_pos.le)
  have hq : 0 ≤ q := by unfold q; positivity
  have h : injWeight 25 q < 1 := by
    have g := (below (by norm_num) hq small).2.2
    nlinarith [sq_nonneg (injWeight 25 q - 1)]
  exact no_failure (ω := b) bound h (untouched K r n j i b a)

theorem clean_tree {K r : ℕ} (F : Tree.Seeds r → Leaf K)
    (h : ∀ l, ¬ (F l).Bad) : ¬ Tree.Bad r F := by
  induction r with
  | zero => exact h ()
  | succ r ih =>
    rw [Tree.Bad, Unsafe]
    have clear (c : Retry) (i : QRM15Point) : ¬ Tree.Bad r (F ∘ Tree.child r c i) :=
      ih _ (fun l => h _)
    rintro (⟨c, hc⟩ | hall)
    · obtain ⟨S, hs, bad⟩ := hc.resolve_left id
      have ht := (mem_powersetCard.mp hs).2
      obtain ⟨u, hu⟩ := card_pos.mp (show 0 < #S by omega)
      exact clear c u (bad u hu)
    · obtain ⟨i, hi⟩ := (hall 0).resolve_left id
      exact clear 0 i hi

end Corner

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
