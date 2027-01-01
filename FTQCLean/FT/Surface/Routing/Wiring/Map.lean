/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Start

/-!
# One-instruction indices for all scheduled occurrences

A joint pulse keeps its entire local label under the bijection.
The tree path and the growth index of a factory seed also remain
unchanged. This partition is independent of the physical draw.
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

namespace Epoch

variable {A A' B B' : Type}

def carry (f : A ≃ Fin k × A') (X : Type) : A × X ≃ Fin k × A' × X :=
  (Equiv.prodCongr f (Equiv.refl X)).trans (Equiv.prodAssoc ..)

def joint (f : A ≃ Fin k × A') (g : B ≃ Fin k × B') :
    (A ⊕ B) ≃ Fin k × (A' ⊕ B') :=
  (Equiv.sumCongr f g).trans (Equiv.prodSumDistrib ..).symm

noncomputable def port (K r n k : ℕ) : PortIndex K r n k ≃ Fin k × PortIndex K r n 1 :=
  joint (row K r n k) (carry (split k) _)

def seed (r k : ℕ) : Seeds r k ≃ Fin k × Seeds r 1 := carry (split k) _

noncomputable def job (K r n k : ℕ) : Basis.Slot K r n k ≃ Fin k × Basis.Slot K r n 1 :=
  joint (carry (port K r n k) _) (carry (seed r k) _)

theorem port_row (a : RowIndex K r n k) :
    port K r n k (.inl a) = ((row K r n k a).1, .inl (row K r n k a).2) := rfl

theorem port_tree (K r n : ℕ) (j : Fin (8 * k)) (p : Relay.Tree.Ports r) :
    port K r n k (.inr (j, p)) =
      ((split k j).1, .inr ((split k j).2, p)) := rfl

theorem job_port (a : PortIndex K r n k) (x : Aim) :
    job K r n k (.inl (a, x)) = ((port K r n k a).1, .inl ((port K r n k a).2, x)) := rfl

theorem job_seed (n : ℕ) (b : Seeds r k) (i : Fin K) (p t : Bool) :
    job K r n k (.inr (b, i, p, t)) = ((seed r k b).1, .inr ((seed r k b).2, i, p, t)) := rfl

theorem same_cost (j : Basis.Slot K r n k) :
    Calendar.cost (job K r n k j).2 = Calendar.cost j := by
  rcases j with ⟨a, x⟩|⟨b, i, p, _|_⟩ <;> rfl

abbrev Events (K r n k : ℕ) := Event K (PortIndex K r n k) (Seeds r k)

noncomputable def transport (j : Basis.Slot K r n k) :
    (Job.circuit j).Event ≃ (Job.circuit (job K r n k j).2).Event := by
  rcases j with ⟨a, x⟩|⟨b, i, p, _|_⟩ <;> exact Equiv.refl _

theorem same_time (j : Basis.Slot K r n k) (e : (Job.circuit j).Event) :
    (Calendar.jobTime (job K r n k j).2 (transport j e)).val =
      (Calendar.jobTime j e).val := by
  rcases j with ⟨a, x⟩|⟨b, i, p, _|_⟩ <;> rfl

end Epoch

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
