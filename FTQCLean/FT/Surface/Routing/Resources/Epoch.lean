/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Overlap

/-!
# Partition the physical reservation into source instructions

Each instruction has eight controller slots. The epoch of a used
register row is fixed by its slot. The additional comparison rows
may be assigned arbitrarily to fill out equal-sized banks.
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

/-- Split a slot into its instruction and offset. -/
def split (k : ℕ) : Fin (8 * k) ≃ Fin k × Fin (8 * 1) :=
  (finCongr (by ring : 8 * k = k * (8 * 1))).trans finProdFinEquiv.symm

theorem decompose (j : Fin (8 * k)) :
    j.val = (split k j).2.val + 8 * (split k j).1.val := by
  have h := finProdFinEquiv.apply_symm_apply
    (finCongr (by ring : 8 * k = k * (8 * 1)) j)
  exact congrArg Fin.val h.symm

def used (K r n k : ℕ) :
    (Fin (8 * k) × Fin (n / 2 + 2)) ↪ Fin k × RowIndex K r n 1 where
  toFun x := ((split k x.1).1, reserve K r n 1 ((split k x.1).2, x.2))
  inj' := by
    rintro ⟨j, a⟩ ⟨i, b⟩ e
    obtain ⟨h, t⟩ := Prod.mk.inj e
    obtain ⟨s, rfl⟩ := (reserved ..).mp t
    exact Prod.ext ((split k).injective (Prod.ext h s)) rfl

theorem balance (K r n k : ℕ) :
    ∃ f : RowIndex K r n k ≃ Fin k × RowIndex K r n 1,
      ∀ j i, f (reserve K r n k (j, i)) =
        ((split k j).1, reserve K r n 1 ((split k j).2, i)) := by
  let e : RowIndex K r n k ≃ Fin k × RowIndex K r n 1 :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Sweep.Latency.steps,
        Sweep.Latency.count]
      ring)
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair (e ∘ reserve K r n k) (used K r n k)
    (e.injective.comp (reserve K r n k).injective) (used K r n k).injective
  exact ⟨e.trans g, fun j i => hg (j, i)⟩

noncomputable def row (K r n k : ℕ) := (balance K r n k).choose

theorem row_used (K r n k : ℕ) (j : Fin (8 * k)) (i : Fin (n / 2 + 2)) :
    row K r n k (reserve K r n k (j, i)) =
      ((split k j).1, reserve K r n 1 ((split k j).2, i)) :=
  (balance K r n k).choose_spec j i

end Epoch

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
