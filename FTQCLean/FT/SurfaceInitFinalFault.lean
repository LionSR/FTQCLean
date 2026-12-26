/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceInitKinds
import FTQCLean.FT.SurfaceScannedSupport

/-!
# An actual final preparation fault

The empty draw has exactly zero comparison residual, by the support
bound at zero noise. A fault at a last feedback location cannot affect
an earlier round. It acts directly on the prepared output, including
on branches of zero weight.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open Memory.Extraction (Stamp Plan Reservation atRound frameOrder finalMark single)
open Bell (pa Mask)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

theorem no_residual : B.residual plus 0 = 0 := by
  let f : Unit → Finset B.Location := fun _ => ∅
  let g : Unit → B.Location → Stamp := fun _ _ => 0
  have w := B.charges plus f g (ρ := fun _ => 0) (r := 0) (fun _ => le_rfl)
    (fun _ => by simp [rate, loss, Charges.sideRate]) le_rfl zero_le_one
  have e : B.draw f g () = 0 := by
    funext i j
    simp [draw, Plan.draw, Reservation.path, f]
  have none (u : P) : u ∉ support (B.residual plus 0) := by
    have h := Scanned.supported (w {u}) le_rfl zero_le_one
      (d := 0) (by simp) (ω := ()) (by simp [f])
    simpa only [e, singleton_subset_iff] using h
  apply Prod.ext <;> funext q
  · exact of_not_not fun h => none q (mem_union_left _ (F2.mem_support.mpr h))
  exact of_not_not fun h => none q (mem_union_right _ (F2.mem_support.mpr h))

def last (q : P) : B.Location := Sum.inr q

def pulse : Stamp := ((1, 0), 0)

noncomputable def fired (q : P) :=
  B.draw (fun _ : Unit => {B.last q}) (fun _ _ => pulse) ()

theorem unaffected (q : P) (i : Fin (Fintype.card P + 1)) :
    atRound (B.fired q) i = atRound (0 : Pulse P X Z) i := by
  funext v t
  unfold fired atRound draw Plan.draw
  refine ite_eq_right ?_
  intro h
  obtain ⟨x, hx, he⟩ := mem_map.mp h
  obtain rfl := mem_singleton.mp hx
  have e := (frameOrder P Z X (Fintype.card P)).injective (Prod.mk.inj he).1
  exact Sum.inr_ne_inl e

theorem mark (q : P) : finalFault (B.fired q) = (Pi.single q 1, 0) := by
  have h (p : P) : finalMark (B.fired q) p = if p = q then (1, 0) else 0 := by
    have e := B.occurs (fun _ : Unit => {B.last q}) (fun _ _ => pulse) () (B.last p)
    change B.fired q (.inl (Fin.last _, p)) single = _ at e
    rw [finalMark, e]
    have inj : Function.Injective B.last := Sum.inr_injective
    by_cases hp : p = q <;> simp [inj.eq_iff, hp, pulse]
  apply Prod.ext <;> funext p <;> by_cases hp : p = q <;> simp [finalFault, h, hp]

theorem final_act (q : P) (r : Tape P X Z) :
    B.prepare plus (B.fired q) r = pa (Pi.single q 1, 0) *ᵥ B.prepare plus 0 r := by
  have e : B.R.run (B.fired q) r (Fin.last _) = B.R.run 0 r (Fin.last _) := by
    simp only [Memory.Extraction.Round.run, unaffected]
  have hz : finalFault (0 : Pulse P X Z) = 0 := rfl
  rw [prepare, op, mark, e, prepare, op, hz, Bell.pa_zero, Matrix.one_mul,
    Matrix.mulVec_mulVec]

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
