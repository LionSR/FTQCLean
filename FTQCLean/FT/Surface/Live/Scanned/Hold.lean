/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Round

/-!
# Physical storage at the true private-tape weights

The parity and terminal phases survive here only as ket phases.
We compare the complete raw two-patch evolution and disposal of
the companion before normalizing a returned packet.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay (Packet)
open Relay.Storage (initial initial_unit)

namespace Storage

variable {m k : ℕ}

noncomputable def tick (s : Line m) : Hold.PairRun m :=
  ⟨Bell.MemTape m m, fun _ => (), Bell.memory s.memory s.last, Bell.memory_tp _ _⟩

noncomputable def waitFor : (k : ℕ) → (Fin k → Line m) → Hold.PairRun m
  | 0, _ => Process.ret _ ()
  | k + 1, s => (waitFor k fun i => s i.castSucc).thenDo (tick (s (Fin.last k)))

noncomputable def batch (s : Fin k → Line m) : Batch (Early.Word m) m :=
  (waitFor k s).thenDo (Hold.discardZero m)

noncomputable def release (s : Fin k → Line m) (p : Packet m) : Draw (Packet m) :=
  (batch s).draw (initial p) (initial_unit p) fun r => Packet.pack ((batch s).run (initial p) r)

noncomputable def prepare (s : Panel m) (C : QRM15Point → Draw (Packet m))
    (u : QRM15Point) : Draw (Packet m) :=
  (C u).bind (release fun i => s (Hold.address u i))

theorem tick_same {s : Line m} {t : Relay.Row m} (h : Matches s t) :
    SameProcess (tick s) (Relay.Storage.tick t) := by
  refine ⟨Equiv.refl (Bell.MemTape m m), fun r => ⟨rfl, ?_⟩⟩
  change Phase (Bell.memory s.memory s.last r)
    (Bell.memory (Memory.Extraction.DeviceDraw.memory t.base) t.last r)
  rw [h.memory, h.last]
  exact Phase.refl _

theorem wait_same {s : Fin k → Line m} {t : Fin k → Relay.Row m}
    (ok : ∀ i, Matches (s i) (t i)) :
    SameProcess (waitFor k s) (Relay.Storage.waitFor k t) := by
  induction k with
  | zero => rw [waitFor, Relay.Storage.waitFor]; exact SameProcess.refl _
  | succ k ih =>
    rw [waitFor, Relay.Storage.waitFor]
    exact (ih fun i => ok i.castSucc).seq (tick_same (ok _))

theorem initial_same {p q : Packet m} (h : SamePacket p q) : Phase (initial p) (initial q) := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨c, hc, ?_⟩
  funext x
  simp only [initial, tensorSum, he, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem collect {X : Type} [Fintype X] [DecidableEq X] {P Q : Batch X m}
    (b : SameProcess P Q) {v w : X → ℂ} (h : Phase v w) (uv : mass v = 1) (uw : mass w = 1) :
    Coupled SamePacket (P.draw v uv (fun t => Packet.pack (P.run v t)))
      (Q.draw w uw (fun t => Packet.pack (Q.run w t))) :=
  b.draw h uv uw fun _ _ _ g => g.normalize

theorem release_same {s : Fin k → Line m} {t : Fin k → Relay.Row m}
    (ok : ∀ i, Matches (s i) (t i)) {p q : Packet m} (h : SamePacket p q) :
    Coupled SamePacket (release s p) (Relay.Storage.release t q) := by
  have b : SameProcess (batch s) (Relay.Storage.batch t) :=
    (wait_same ok).seq (SameProcess.refl _)
  exact collect b (initial_same h) (initial_unit p) (initial_unit q)

theorem prepare_same {s : Panel m} {t : Relay.Panel m} (ok : ∀ j, Matches (s j) (t j))
    {C D : QRM15Point → Draw (Packet m)} (h : ∀ u, Coupled SamePacket (C u) (D u))
        (u : QRM15Point) :
    Coupled SamePacket (prepare s C u) (Relay.Storage.prepare t D u) :=
  (h u).bind fun _ _ g => release_same (fun i => ok (Hold.address u i)) g

end Storage

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
