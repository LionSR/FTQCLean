/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Trial

/-!
# An accepted, unprojected packet outside the codespace

The first candidate succeeds on every positive tape of this
experiment. Its accepted state has a nontrivial syndrome. The
first-success selector therefore hands that state, including the
physical displacement, to the controller.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

namespace Corner

open Memory.Extraction (DeviceDraw)
open Bell.LastPulse (corner_seen)
open Sweep.Latency.Concurrent.Live (q rate small)

variable {m : ℕ} {R : Type} {D : R → EndDraw m}

theorem attempt_marked (s : Panel m) (C : QRM15Point → Draw (Packet m)) (i : Fin 4)
    (l : List (Fin 4))
    (last : (univ : Finset (Fin 4)).toList = i :: l) (hit : Seen (s (finalAddr i))) :
    (attempt s C).Ensures (fun x => ∀ v, x = some v → OffCode v.ket) := by
  have all : (Draw.all (Storage.prepare s C)).Ensures (fun _ => True) := fun _ _ => trivial
  exact all.bind fun p _ => accepted_marked s i l last hit p

theorem selected (s : Retry → Panel m) (C : Retry → QRM15Point → Draw (Packet m))
    (i : Fin 4) (l : List (Fin 4)) (last : (univ : Finset (Fin 4)).toList = i :: l)
    (hit : Seen (s 0 (finalAddr i))) (ok : ∀ u, (s 0 u).Valid D)
    (child : ∀ u, (C 0 u).Ensures (Packet.Good D)) :
    (retry s C).Ensures (fun v => OffCode v.ket) := by
  have each (c : Retry) : (attempt (s c) (C c)).Ensures (fun x =>
      c = 0 → x ≠ none ∧ ∀ v, x = some v → OffCode v.ket) := by
    intro t ht he
    subst c
    exact ⟨attempt_present ok child t ht, attempt_marked _ _ i l last hit t ht⟩
  have all := Draw.ensures_all (F := fun c : Retry => attempt (s c) (C c))
    (P := fun (c : Retry) (x : Option (Packet m)) =>
    c = 0 → x ≠ none ∧ ∀ v, x = some v → OffCode v.ket) each
  refine all.map fun x hx => ?_
  obtain ⟨live, good⟩ := hx 0 rfl
  cases e : x 0 with
  | none => exact (live e).elim
  | some p =>
    have a : first x = p := by simp [first, e]
    rw [a]
    exact good p e

theorem tree_marked {K r : ℕ} (E : R → EndDraw (K + 1))
    (H : Tree.Ports (r + 1) → Row (K + 1)) (F : Tree.Seeds (r + 1) → Leaf K)
    (i : Fin 4) (l : List (Fin 4)) (last : (univ : Finset (Fin 4)).toList = i :: l)
    (hit : Seen (H (Tree.slot r 0 (finalAddr i)))) (internal : ∀ a, (H a).Valid E)
    (frames : ∀ a, Allowed E (Stages.outputFrame (F a).path)) (clean : ∀ a, ¬ (F a).Bad) :
    (Tree.sample (r + 1) H F).Ensures
      (fun v => v.ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace) := by
  have kids (u : QRM15Point) := Tree.good E (H ∘ Tree.branch r 0 u) (F ∘ Tree.child r 0 u)
    (fun _ => internal _) (fun _ => frames _) (clean_tree _ (fun _ => clean _))
  rw [Tree.sample]
  refine (selected (fun c => H ∘ Tree.slot r c)
    (fun c u => Tree.sample r (H ∘ Tree.branch r c u) (F ∘ Tree.child r c u))
    i l last hit (fun _ => internal _) kids).mono ?_
  intro v hv
  exact hv.outside (fun h => zero_ne_one (((mass_eq_zero_iff _).mpr h).symm.trans v.unit))

variable {k : ℕ} (K r n : ℕ) (j : Fin (8 * k)) (i : Fin 4)
    (l : List (Fin 4)) (last : (univ : Finset (Fin 4)).toList = i :: l)

include last in
theorem shipped (ok : ¬ Bad (path K r n j i) (labels K r n k) true) :
    (root (path K r n j i) (labels K r n k) true j).Ensures
      (fun v => v.ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace) := by
  let f := path K r n j i
  let L := labels K r n k
  have all := Ledger.valid f L (not_or.mp ok).1
  let H := panel f L true j
  let F := leaves f L true j
  have internal (a : Tree.Ports (r + 1)) : (H a).Valid (ends f L true) := all _
  have ready (a : Tree.Seeds (r + 1)) : Allowed (ends f L true) (Stages.outputFrame (F a).path) :=
    Ledger.leaf_frame f L true _
  exact tree_marked (ends f L true) H F i l last (seen K r n j i)
    internal ready (fun _ => leaf_clear K r n j i true _)

end Corner

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
