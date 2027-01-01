/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Blocks

/-!
# Fixed classical addresses for overlapping preparation jobs

Each data qubit gets one address from the output pins on the
existing physical calendar. A job reserves its addresses from
launch until its final pulse, including all local fits. The
epoch allocation prevents conflicts even for unselected jobs.
Classical storage is separate from quantum wires.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

namespace Buffered

open Timed.SpaceTime Timed.SpaceTime.Epoch
open Timed.SpaceTime.Wiring.Global (jobPin tag)
open Timed.SpaceTime.Wiring

namespace Feedback

variable {K r n k : ℕ}

def active (j : Basis.Slot K r n k) (t : ℕ) := beginAt j ≤ t ∧ t < due j

theorem reserved {j : Basis.Slot K r n k} {t : ℕ} (h : active j t)
    (p : Wiring.Pin (Job.circuit j).Event) : live K r (owner (jobPin j p).1) t := by
  change live K r (owner (.inr (.inr ⟨j, p.1⟩))) t
  rw [owner, at_job]
  refine ⟨(Nat.le_add_right _ _).trans h.1, h.2.trans_le ?_⟩
  exact Nat.add_le_add_left (Timed.Calendar.in_time Nat.one_pos _).2 _

noncomputable def address (j : Basis.Slot K r n k) (q : Job.Shape j) :=
  place (jobPin j (Preparation.output j q))

theorem no_alias {j l : Basis.Slot K r n k} {t : ℕ}
    (hj : active j t) (hl : active l t)
    {q : Job.Shape j} {v : Job.Shape l} (h : address j q = address l v) :
    j = l ∧ HEq q v := by
  have a : jobPin j (Preparation.output j q) =
      jobPin l (Preparation.output l v) :=
    Prod.ext (exclusive (reserved hj _) (reserved hl _) (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have b : j = l := Sum.inr.inj (Sum.inr.inj (congrArg tag a))
  subst l
  exact ⟨rfl, heq_of_eq ((Preparation.output j).injective ((jobPin j).injective a))⟩

theorem nonempty (j : Basis.Slot K r n k) : Nonempty (Job.Shape j) := by
  rcases j with ⟨_, _⟩|⟨_, _, _, _|_⟩ <;> exact ⟨.inl (0, 0)⟩

end Feedback

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
