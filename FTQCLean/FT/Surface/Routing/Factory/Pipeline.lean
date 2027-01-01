/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Rack

/-!
# Every register cut is driven by its actual predecessor

The first cut receives the initial supply. Every subsequent cut
takes the deliverable outputs of the preceding simultaneous step.
The last outputs can be consumed by a parent or discarded.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace PatchWire

open Calendar (Key)

variable {p w t : ℕ}

def Offer.byTime {t' : ℕ} (S : Offer K r n k p t) (h : t = t') : Offer K r n k p t' :=
  ⟨S.source, S.label, fun i => (S.done i).trans h⟩

variable {d : ℕ}

structure Pipeline (K r n k p w t d : ℕ) where
  size : p = (w + 1) * 2
  input : Offer K r n k p t
  rack : ∀ j : Fin d, Rack K r n k w (cut K t d j)
  step : Fin d → Step p

namespace Pipeline

variable (F : Pipeline K r n k p w t d)

def after (j : Fin d) := (F.rack j).outputs F.size (F.step j)

def before : ∀ j : Fin d, Offer K r n k p (cut K t d j)
  | ⟨0, _⟩ => F.input.byTime (show t = t + 0 * span (K + 1) by simp)
  | ⟨i + 1, h⟩ => (F.after ⟨i, by omega⟩).byTime (by
      change t + i * span (K + 1) + span (K + 1) = t + (i + 1) * span (K + 1)
      rw [Nat.succ_mul, Nat.add_assoc])

def accept (j : Fin d) := (F.rack j).inputs F.size (F.step j)

noncomputable def route : Contacts K r n k (Fin d × Fin p) :=
  series (cut K t d) F.before F.accept

theorem first (j : Fin d) (h : j.val = 0) (i : Fin p) :
    F.route.fromPatch (j, i) = F.input.source i := by
  rcases j with ⟨a, ha⟩
  change a = 0 at h
  subst a
  rfl

theorem next {j l : Fin d} (h : j.val + 1 = l.val) (i : Fin p) :
    F.route.fromPatch (l, i) = (F.after j).source i := by
  rcases j with ⟨a, ha⟩
  rcases l with ⟨b, hb⟩
  change a + 1 = b at h
  subst b
  rfl

theorem request (j : Fin d) (i : Fin p) :
    F.route.toPatch (j, i) = (F.rack j).pairs F.size (F.step j) i := rfl

def final (hd : 0 < d) : Offer K r n k p (t + d * span (K + 1)) :=
  (F.after ⟨d - 1, by omega⟩).byTime (by
    change t + (d - 1) * span (K + 1) + span (K + 1) = _
    rw [add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd])

end Pipeline

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
