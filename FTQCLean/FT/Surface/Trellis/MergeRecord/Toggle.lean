/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.ReadFault
import FTQCLean.FT.Surface.Syndrome.Round

/-!
# Toggling readouts inside an arbitrary faulty round

Add a first-port X only at the requested Z-ancilla readouts.
Data errors and X outcomes are unchanged for every background
pattern of gate faults. The global phase may depend on that
pattern. The statement tracks the measured bits explicitly.
-/

open Finset Matrix ZFrame SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]

namespace Scan

variable (S : Scan P Z) (f : Draw P Z) (u : Z → F2)

theorem amend_track (ts : List Color) : S.track (f + readFault u) ts = S.track f ts := by
  have same (a : Pulse) (h : a ≠ last) : S.hit (f + readFault u) a = S.hit f a := by
    have e (w : Z ⊕ P) : readFault u w a = 0 := by
      rcases a with _ | t | t
      · cases w <;> rfl
      · cases w <;> rfl
      exact (h rfl).elim
    simp [hit, mark, e]
  induction ts with
  | nil => rw [track, track, same _ (by decide)]
  | cons t ts ih => rw [track, track, same _ (by simp [link, last]), ih]

theorem amend (α : Draw P Z) (h : α = f + readFault u) :
    (S.frame α).x = (S.frame f).x ∧ (S.frame α).z = (S.frame f).z ∧
    (S.frame α).flip = (S.frame f).flip + u := by
  subst α
  have e (g : Draw P Z) (w : Z ⊕ P) := (S.endpoint_marks g w).2
  simp only [frame, amend_track, Frame.update, hit, e, Pi.add_apply, Prod.fst_add,
    Prod.snd_add, readFault, add_zero, true_and]
  funext c
  simp only [Pi.add_apply]
  abel

end Scan

def toggle (u : Z → F2) (f : Pattern P Z X) : Pattern P Z X
  | .inr (.inl c), .inr (.inl (.inr (.inr _))) =>
      f (.inr (.inl c)) (zBeat last) + ((u c, 0), 0)
  | v, a => f v a

omit [Fintype P] [Fintype Z] [Fintype X] in
theorem toggle_z (u : Z → F2) (f : Pattern P Z X) :
    zDraw (toggle u f) = zDraw f + readFault u := by
  funext v t
  rcases v with c|q <;> rcases t with _|i|_ <;> simp [toggle, zDraw, zBeat, readFault, last]

omit [Fintype P] [Fintype Z] [Fintype X] in
theorem toggle_x (u : Z → F2) (f : Pattern P Z X) :
    xDraw (toggle u f) = xDraw f := by
  funext v t
  cases v <;> rfl

structure Response (R : Round P Z X) (f g : Pattern P Z X) (u : Z → F2) : Prop where
  dx : R.dataX g = R.dataX f
  dz : R.dataZ g = R.dataZ f
  fx : R.xFlip g = R.xFlip f
  fz : R.zFlip g = R.zFlip f + u

theorem response (R : Round P Z X) (u : Z → F2) (f : Pattern P Z X) :
    Response R f (toggle u f) u := by
  obtain ⟨a, b, c⟩ := R.sz.amend (zDraw f) u _ (toggle_z u f)
  constructor
  · rw [Round.dataX, Round.scanX, toggle_x, a]
    rfl
  · rw [Round.dataZ, Round.scanZ, toggle_x, b]
    rfl
  · rw [Round.xFlip, toggle_x]
    rfl
  rw [Round.zFlip, toggle_x, c, add_right_comm]
  rfl

end LatticeSurgery.Seam.Parallel.Memory.Extraction
