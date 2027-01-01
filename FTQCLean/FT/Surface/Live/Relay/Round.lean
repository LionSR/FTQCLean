/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Cycle

/-!
# A live 15-to-1 attempt

Use the original label order, parity computation, conditional S
correction, inverse parity computation, and four X checks. No new
register action looks at a physical error label. The proof compares
every positive branch with one of the old six-patch computation on
encoded children, preserving the four recorded check values.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

variable {m : ℕ} {R : Type} {D : R → EndDraw m}

abbrev Panel (m : ℕ) := Addr → Row m
abbrev Supplies (m : ℕ) := QRM15Point → Packet m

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

theorem toggle_follows (s : Cycles m 8) (ok : ∀ i, Valid D (s i)) (u : QRM15Point) (i : Fin 4) :
    Follows D (toggle s u i) (Factory.toggle (fun j => devices (s j)) u i) := by
  unfold toggle Factory.toggle
  split_ifs
  · exact padding_follows 6 8 s ok
  · exact execute_follows _ s ok

theorem toggles_follows (s : ToggleAddr → Ports m) (ok : ∀ i, Valid D (s i))
    (u : QRM15Point) (l : List (Fin 4)) :
    Follows D (toggles s u l) (Factory.toggles (fun j => devices (s j)) u l) := by
  induction l with
  | nil => rw [toggles, Factory.toggles]; exact Follows.same _
  | cons i l ih =>
    rw [toggles, Factory.toggles]
    exact (toggle_follows (fun j => s (i, j)) (fun _ => ok _) u i).seq ih

theorem compute_follows (s : MoveAddr → Ports m) (ok : ∀ i, Valid D (s i)) (u : QRM15Point) :
    Follows D (compute s u) (Factory.compute (fun j => devices (s j)) u) :=
  (act_follows (ok (.inl ())) (.gate .x (0 : Fin 5).succ 0 (Fin.succ_ne_zero _))).seq
    (toggles_follows (fun j => s (.inr j)) (fun _ => ok _) u univ.toList)

theorem segment_follows (s : SegmentAddr → Ports m) (ok : ∀ i, Valid D (s i)) (u : QRM15Point)
    {p : Packet m} {q : Patch m} (hp : p.Carries D q) :
    Follows D (segment s u p) (Factory.segment (fun j => devices (s j)) u q) :=
  (compute_follows (fun j => s (.inl j)) (fun _ => ok _) u).seq <|
    (consume_follows (fun j => s (.inr (.inl j))) (fun _ => ok _) (0 : Fin 5) hp).seq <|
      compute_follows (fun j => s (.inr (.inr j))) (fun _ => ok _) u

theorem accumulate_follows (s : DataAddr → Ports m) (ok : ∀ i, Valid D (s i))
    {p : Supplies m} {q : Children m} (hp : ∀ u, (p u).Carries D (q u)) (l : List QRM15Point) :
    Follows D (accumulate s p l) (Factory.accumulate (fun j => devices (s j)) q l) := by
  induction l with
  | nil => rw [accumulate, Factory.accumulate]; exact Follows.same _
  | cons u l ih =>
    rw [accumulate, Factory.accumulate]
    exact ih.seq (segment_follows (fun j => s (u, j)) (fun _ => ok _) u (hp u))

theorem probe_follows (s : ProbeAddr → Ports m) (ok : ∀ i, Valid D (s i)) (i : Fin 4) :
    Follows D (probe s i) (Factory.probe (fun j => devices (s j)) i) :=
  (execute_follows (Logical.Gate.had i.succ).gadget
    (fun j => s (i, .inl j)) (fun _ => ok _)).seq
      (act_follows (ok (i, .inr ())) (.read i.succ.succ .zero))

theorem probes_follows (s : ProbeAddr → Ports m) (ok : ∀ i, Valid D (s i)) (l : List (Fin 4)) :
    Follows D (probes s l) (Factory.probes (fun j => devices (s j)) l) := by
  induction l with
  | nil => rw [probes, Factory.probes]; exact Follows.same _
  | cons i l ih =>
    rw [probes, Factory.probes]
    refine Follows.bind ih (fun y => ?_)
    refine Follows.bind (probe_follows s ok i) (fun b => ?_)
    exact Follows.same _

theorem round_follows {s : Panel m} (ok : ∀ j, (s j).Valid D)
    {p : Supplies m} {q : Children m} (hp : ∀ u, (p u).Carries D (q u)) :
    Follows D (round s p) (Factory.round (fun j => (s j).compare) q) :=
  (accumulate_follows (fun j a => s (.inl (.inl j, a))) (fun _ _ => ok _) hp univ.toList).seq
    (probes_follows (fun j a => s (.inl (.inr j, a))) (fun _ _ => ok _) univ.toList)

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
