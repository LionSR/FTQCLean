/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeInjection

/-!
# Padded marks do not affect any reported matrix or syndrome history

Only stamps on actual preparations, reads, gates and waits are used.
Changing all other stamps, even adversarially, leaves the physical
matrices and the full effective decoder history unchanged.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

variable {P C Z X : Type} [Fintype P] [Fintype C] [Fintype Z] [Fintype X]
  [DecidableEq P] [DecidableEq C] [DecidableEq Z] [DecidableEq X] {T : ℕ}

theorem Scan.frame_congr (S : Scan P C) {f g : Draw P C}
    (h : ∀ a e, f (S.locate a e) a = g (S.locate a e) a) :
    S.frame f = S.frame g := by
  have k (a) : S.hit f a = S.hit g a := S.depends_on a (h a)
  have p (ts) : S.track f ts = S.track g ts := by
    induction ts with
    | nil => rw [track, track, k]
    | cons t ts ih => rw [track, track, k, ih]
  rw [frame, frame, p, k]

namespace Round

variable (R : Round P Z X) {f g : Ledger P Z X T}

def Agree (f g : Ledger P Z X T) : Prop :=
  ∀ e, f (R.embed T e).1 (R.embed T e).2 = g (R.embed T e).1 (R.embed T e).2

variable (h : R.Agree f g)

include h

theorem final_congr : finalMark f = finalMark g :=
  funext fun q => congrArg Prod.fst (h (.inr q))

theorem summary (i : Fin (T + 1)) :
    R.sz.frame (zDraw (atRound f i)) = R.sz.frame (zDraw (atRound g i)) ∧
    R.sx.frame (xDraw (atRound f i)) = R.sx.frame (xDraw (atRound g i)) ∧
    beforeX (atRound f i) = beforeX (atRound g i) ∧
    beforeZ (atRound f i) = beforeZ (atRound g i) := by
  refine ⟨R.sz.frame_congr ?_, R.sx.frame_congr ?_, ?_, ?_⟩
  · intro a e
    have k (x : Pattern P Z X) (w : Z ⊕ P) : zDraw x w a = x (atZ w) (zBeat a) := by
      cases w <;> rfl
    rw [k, k]
    exact h (.inl ⟨(i, zBeat a), e⟩)
  · intro a e
    have k (x : Pattern P Z X) (w : X ⊕ P) : xDraw x w a = x (atX w) (xBeat a) := by
      cases w <;> rfl
    rw [k, k]
    exact h (.inl ⟨(i, xBeat a), e⟩)
  · exact funext fun q => congrArg (fun t : Stamp => t.1.1) (h (.inl ⟨(i, single), q⟩))
  · exact funext fun q => congrArg (fun t : Stamp => t.1.2) (h (.inl ⟨(i, single), q⟩))

theorem series_congr : (R.series T).values f = (R.series T).values g := by
  funext v
  obtain ⟨⟨i, u⟩|q, rfl⟩ := (frameOrder P Z X T).surjective v
  · rw [active_round, active_round]
    obtain ⟨z, x, a, b⟩ := R.summary h i
    rcases u with q|c|c <;>
      simp [effective, dataX, dataZ, xFlip, zFlip, scanX, scanZ, z, x, a, b]
  · change (R.series T).values f (.inl (Fin.last _, q)) = _
    rw [final_value, R.final_congr h]
    exact (R.final_value _ _).symm

theorem record_congr (i : Fin (T + 1)) (s : Z → F2) (t : X → F2) :
    R.record (atRound f i) s t = R.record (atRound g i) s t := by
  obtain ⟨z, x, a, b⟩ := R.summary h i
  simp only [record, scans, Scan.recordX_eq, Scan.record_eq, z, x, a, b]

theorem run_congr (r : Fin (T + 1) → (Z → F2) × (X → F2)) (i : Fin (T + 1)) :
    R.run f r i = R.run g r i := by
  induction i using Fin.induction with
  | zero => simp only [run, Fin.induction_zero, R.record_congr h]
  | succ j ih =>
    simp only [run, Fin.induction_succ] at ih ⊢
    rw [R.record_congr h, ih]

end Round

end LatticeSurgery.Seam.Parallel.Memory.Extraction
