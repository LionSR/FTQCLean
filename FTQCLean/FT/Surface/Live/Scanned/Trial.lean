/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Support

/-!
# A fixed faulty feedback pulse in a native factory

The address is in the Bell part of the alphabet. Its activation
does not touch any raw leaf. The pulse leaves a nonzero syndrome on
the packet that will actually be handed to the T load.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Sweep.Latency.Concurrent.Live (rate)
open Relay.Corner (Seen)

namespace Corner

variable {k : ℕ}

def pulse (K r n : ℕ) (j : Fin (8 * k)) (i : Fin 4) : Location K (r + 1) n k :=
  ⟨.inl (Relay.Corner.pulse K r n j i), fun _ _ e => by cases e⟩

def path (K r n : ℕ) (j : Fin (8 * k)) (i : Fin 4) := Bell.LastPulse.path (pulse K r n j i)

def labels (K r n k : ℕ) : FaultLabels Bool K (r + 1) n k :=
  fun _ _ => ((1, 0), 0)

variable (K r n : ℕ) (j : Fin (8 * k)) (i : Fin 4)

theorem original (b : Bool) :
    Wiring.original (Wiring.padded (path K r n j i)) b = Relay.Corner.path K r n j i b := by
  ext u
  rw [Wiring.original, mem_toLeft]
  cases b <;> simp [Wiring.padded, path, Bell.LastPulse.path,
    Relay.Corner.path, pulse, Wiring.forget]

theorem mark_at (t : Bell.Endpoint (Relay.Index K (r + 1) n k) (K + 1)) :
    Wiring.expand (labels K r n k) true (.inl (.inr t)) = ((1, 0), 0) := by
  let a : Location K (r + 1) n k := ⟨.inl (.inr t), fun _ _ e => by cases e⟩
  exact Wiring.expand_at (labels K r n k) true a

theorem seen :
    let f := path K r n j i
    let L := labels K r n k
    Seen (Relay.Ledger.row (comparePath f) (compareLabels f L) true
      (Relay.Corner.position K r n j i)) := by
  intro f L
  have eq : (Relay.Ledger.row (comparePath f) (compareLabels f L) true
        (Relay.Corner.position K r n j i)).last =
      (Relay.Ledger.row (Relay.Corner.path K r n j i) (Relay.Corner.labels K r n k)
        true (Relay.Corner.position K r n j i)).last := by
    refine Eq.trans (Wiring.line_matches (Wiring.padded f) (Wiring.expand L) true
      (Relay.Corner.position K r n j i)).last ?_
    apply congrArg Bell.packet
    funext q t
    simp only [Bell.stampAt, f, L, original, mark_at, Relay.Corner.labels]
    split_ifs <;> rfl
  rw [Seen, eq]
  exact Relay.Corner.seen K r n j i

theorem leaf_clear (a : Relay.Seeds (r + 1) k) :
    let f := path K r n j i
    let L := labels K r n k
    ¬ (Relay.Ledger.factoryLeaf (comparePath f) (compareLabels f L) true a).Bad := by
  intro f L
  have untouched : Relay.Ledger.seedPath (comparePath f) a true = ∅ := by
    rw [comparePath, Wiring.seeds_eq]
    change Relay.Ledger.restrict (Relay.Ledger.seedPort a)
      (Wiring.original (Wiring.padded (path K r n j i))) true = ∅
    rw [show Wiring.original (Wiring.padded (path K r n j i)) =
      Relay.Corner.path K r n j i from funext (original K r n j i)]
    exact Relay.Corner.untouched K r n j i true a
  have bound := Relay.Ledger.Growth.bound (Relay.Ledger.seedPath (comparePath f) a)
    (Relay.Ledger.seedMarks (compareLabels f L) a) (ρ := fun _ => 0)
    (fun _ => le_rfl) (fun _ => Sweep.Latency.Concurrent.Live.rate_pos.le)
  have hq : 0 ≤ q := by unfold q; positivity
  have h : SurfaceDelivery.injWeight 25 q < 1 := by
    have g := (below (by norm_num) hq small).2.2
    nlinarith [sq_nonneg (SurfaceDelivery.injWeight 25 q - 1)]
  exact Relay.Corner.no_failure (ω := true) bound h untouched

theorem certified (pay : Relay.budget K (r + 1) n k < rate) (b : Bool) :
    ¬ Bad (path K r n j i) (labels K r n k) b := by
  apply clear _ _ (d := 1) (by rwa [pow_one])
  cases b <;> simp [path, Bell.LastPulse.path]

end Corner

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
