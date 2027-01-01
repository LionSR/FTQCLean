/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Cycle

/-!
# Native six-patch distillation

Fifteen supplied packets are consumed in the reserved order.
The comparison keeps all four check bits and every branch
of the computation, inverse computation and readout.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay (Packet Supplies)

variable {m : ℕ}

abbrev Panel (m : ℕ) := Addr → Line m

noncomputable def toggle (s : Cycles m 8) (u : QRM15Point) (i : Fin 4) : Run 6 m Unit :=
  if u.val i = 0 then padding 6 8 s else
    execute (Logical.Gate.cnot i.succ 0 (Fin.succ_ne_zero i)).gadget s

noncomputable def toggles (s : ToggleAddr → Ports m) (u : QRM15Point) :
    List (Fin 4) → Run 6 m Unit
  | [] => Process.ret _ ()
  | i :: l => (toggle (fun j => s (i, j)) u i).thenDo (toggles s u l)

noncomputable def compute (s : MoveAddr → Ports m) (u : QRM15Point) : Run 6 m Unit :=
  (act (s (.inl ())) (.gate .x (0 : Fin 5).succ 0 (Fin.succ_ne_zero _))).thenDo
    (toggles (fun j => s (.inr j)) u univ.toList)

noncomputable def segment (s : SegmentAddr → Ports m) (u : QRM15Point) (p : Packet m) :
    Run 6 m Unit :=
  (compute (fun j => s (.inl j)) u).thenDo <|
    (consume (fun j => s (.inr (.inl j))) (0 : Fin 5) p).thenDo <|
      compute (fun j => s (.inr (.inr j))) u

noncomputable def accumulate (s : DataAddr → Ports m) (p : Supplies m) :
    List QRM15Point → Run 6 m Unit
  | [] => Process.ret _ ()
  | u :: l => (accumulate s p l).thenDo (segment (fun j => s (u, j)) u (p u))

noncomputable def probe (s : ProbeAddr → Ports m) (i : Fin 4) : Run 6 m F2 :=
  (execute (Logical.Gate.had i.succ).gadget (fun j => s (i, .inl j))).thenDo
    (act (s (i, .inr ())) (.read i.succ.succ .zero))

noncomputable def probes (s : ProbeAddr → Ports m) : List (Fin 4) → Run 6 m Four
  | [] => Process.ret _ 0
  | i :: l => (probes s l).bind fun y => (probe s i).bind fun b =>
      Process.ret _ (Function.update y i b)

noncomputable def round (s : Panel m) (p : Supplies m) : Run 6 m Four :=
  (accumulate (fun j a => s (.inl (.inl j, a))) p univ.toList).thenDo
    (probes (fun j a => s (.inl (.inr j, a))) univ.toList)

theorem toggle_same {s : Cycles m 8} {t : Relay.Cycles m 8}
    (ok : ∀ j, MatchPorts (s j) (t j)) (u : QRM15Point) (i : Fin 4) :
    SameProcess (toggle s u i) (Relay.toggle t u i) := by
  unfold toggle Relay.toggle
  split_ifs
  · exact padding_same _ _ ok
  · exact execute_same _ ok

theorem toggles_same {s : ToggleAddr → Ports m} {t : ToggleAddr → Relay.Ports m}
    (ok : ∀ j, MatchPorts (s j) (t j)) (u : QRM15Point) (l : List (Fin 4)) :
    SameProcess (toggles s u l) (Relay.toggles t u l) := by
  induction l with
  | nil => rw [toggles, Relay.toggles]; exact SameProcess.refl _
  | cons i l ih =>
    rw [toggles, Relay.toggles]
    exact (toggle_same (fun j => ok (i, j)) u i).seq ih

theorem compute_same {s : MoveAddr → Ports m} {t : MoveAddr → Relay.Ports m}
    (ok : ∀ j, MatchPorts (s j) (t j)) (u : QRM15Point) :
    SameProcess (compute s u) (Relay.compute t u) :=
  (act_same (ok (.inl ())) (.gate .x (0 : Fin 5).succ 0 (Fin.succ_ne_zero _))).seq
    (toggles_same (fun j => ok (.inr j)) u univ.toList)

theorem segment_same {s : SegmentAddr → Ports m} {t : SegmentAddr → Relay.Ports m}
    (ok : ∀ j, MatchPorts (s j) (t j)) (u : QRM15Point) {p q : Packet m} (hp : SamePacket p q) :
    SameProcess (segment s u p) (Relay.segment t u q) :=
  (compute_same (fun j => ok (.inl j)) u).seq <|
    (consume_same (fun j => ok (.inr (.inl j))) (0 : Fin 5) hp).seq <|
      compute_same (fun j => ok (.inr (.inr j))) u

theorem accumulate_same {s : DataAddr → Ports m} {t : DataAddr → Relay.Ports m}
    (ok : ∀ j, MatchPorts (s j) (t j)) {p q : Supplies m}
    (hp : ∀ u, SamePacket (p u) (q u)) (l : List QRM15Point) :
    SameProcess (accumulate s p l) (Relay.accumulate t q l) := by
  induction l with
  | nil => rw [accumulate, Relay.accumulate]; exact SameProcess.refl _
  | cons u l ih =>
    rw [accumulate, Relay.accumulate]
    exact ih.seq (segment_same (fun j => ok (u, j)) u (hp u))

theorem probe_same {s : ProbeAddr → Ports m} {t : ProbeAddr → Relay.Ports m}
    (ok : ∀ j, MatchPorts (s j) (t j)) (i : Fin 4) :
    SameProcess (probe s i) (Relay.probe t i) :=
  (execute_same (Logical.Gate.had i.succ).gadget (fun j => ok (i, .inl j))).seq
    (act_same (ok (i, .inr ())) (.read i.succ.succ .zero))

theorem probes_same {s : ProbeAddr → Ports m} {t : ProbeAddr → Relay.Ports m}
    (ok : ∀ j, MatchPorts (s j) (t j)) (l : List (Fin 4)) :
    SameProcess (probes s l) (Relay.probes t l) := by
  induction l with
  | nil => rw [probes, Relay.probes]; exact SameProcess.refl _
  | cons i l ih =>
    rw [probes, Relay.probes]
    refine SameProcess.bind ih (fun y => ?_)
    refine SameProcess.bind (probe_same ok i) (fun b => ?_)
    exact SameProcess.refl _

theorem round_same {s : Panel m} {t : Relay.Panel m} (ok : ∀ j, Matches (s j) (t j))
    {p q : Supplies m} (hp : ∀ u, SamePacket (p u) (q u)) :
    SameProcess (round s p) (Relay.round t q) :=
  (accumulate_same (fun j a => ok (.inl (.inl j, a))) hp univ.toList).seq
    (probes_same (fun j a => ok (.inl (.inr j, a))) univ.toList)

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
