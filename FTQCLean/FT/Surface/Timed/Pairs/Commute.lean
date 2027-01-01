/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs

/-!
# Independent pair operations commute on the full register

The statement is pointwise in all Kraus records. It applies to
arbitrary physical states, including states outside the code and
inputs entangled with spectator pairs.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Pairs

open _root_.PatchRegister renaming glue → writeAt

variable {n w : ℕ} (e : Pairs n w) {i j : Fin (w + 1)} {α : Type}

theorem distinct (h : i ≠ j) (p q : Bool) : e (i, p) ≠ e (j, q) :=
  fun eq => h (Prod.mk.inj (e.injective eq)).1

theorem pick_other (h : i ≠ j) (x : Reg n α) (v : α ⊕ α → F2) :
    pick (e (i, false)) (e (i, true)) (writeAt (e (j, false)) (e (j, true)) x v) =
      pick (e (i, false)) (e (i, true)) x := by
  funext q
  rcases q with q|q <;> simp [pick, writeAt, pe, e.distinct h]

theorem glue_other (h : i ≠ j) (x : Reg n α) (v u : α ⊕ α → F2) :
    writeAt (e (i, false)) (e (i, true)) (writeAt (e (j, false)) (e (j, true)) x u) v =
      writeAt (e (j, false)) (e (j, true)) (writeAt (e (i, false)) (e (i, true)) x v) u := by
  funext ⟨a, q⟩
  by_cases a₁ : a = e (i, false)
  · subst a
    simp [writeAt, e.distinct h]
  by_cases a₂ : a = e (i, true)
  · subst a
    simp [writeAt, e.distinct h]
  simp [writeAt, a₁, a₂]

variable [Fintype α] [DecidableEq α]

noncomputable def placed (i : Fin (w + 1)) (A : QubitOp (α ⊕ α)) :=
  lift (e (i, false)) (e (i, true)) A

theorem value (i : Fin (w + 1)) (A : QubitOp (α ⊕ α)) (ψ : Reg n α → ℂ) (x : Reg n α) :
    (e.placed i A *ᵥ ψ) x =
      ∑ v, A (pick (e (i, false)) (e (i, true)) x) v *
        ψ (writeAt (e (i, false)) (e (i, true)) x v) := lift_mulVec (e.apart i) _ _ _

theorem commute (h : i ≠ j) (A B : QubitOp (α ⊕ α)) :
    Commute (e.placed i A) (e.placed j B) := by
  change _ * _ = _ * _
  apply Matrix.mulVec_injective
  funext ψ x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [value, e.pick_other h, e.pick_other h.symm, e.glue_other h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Pairs

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
