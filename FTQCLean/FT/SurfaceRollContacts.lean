/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceRollWiring

/-!
# Entry, final and ancilla readout addresses

These are elements of the preparation reservation. In particular
opportunities at distinct times have distinct addresses.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring

open SurfaceComputation.Window FrameDem

open Memory.Extraction

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (M : PatternOf P Z)
    (S : Finset B.Location)

def startAt (i : Fin (Fintype.card P + 1)) (q : P) : B.Location :=
  .inl ⟨(i, single), q⟩

def finishAt (q : P) : B.Location := .inr q

def readAt (i : Fin (Fintype.card P + 1)) (c : Z) : B.Location :=
  .inl ⟨(i, zBeat last), Sum.inl c⟩

theorem distinct (c : Z) : Function.Injective (fun i => readAt B i c) := by
  intro i j h
  exact (Prod.mk.inj (Sigma.mk.inj (Sum.inl.inj h)).1).1

def Ends : Prop :=
  (∀ q, M.entry q ≠ 0 → startAt B 0 q ∈ S) ∧
  (∀ q, M.exit q ≠ 0 → finishAt B q ∈ S)

def reported (i : Fin (Fintype.card P + 1)) (c : Z) := readAt B i c ∈ S

open Classical in
noncomputable def spikes (i : Fin (Fintype.card P + 1)) (c : Z) : F2 :=
  if M.spot i c ∧ reported B S i c then 1 else 0

variable (i : Fin (Fintype.card P + 1))

theorem at_entry (ends : Ends B M S) :
    beforeX (atRound (physical B M S) i) = if i = 0 then M.entry else 0 := by
  funext q
  change (physical B M S (B.table.place (startAt B i q)).1
    (B.table.place (startAt B i q)).2).1.1 = _
  rw [located]
  have e : label B M (startAt B i q) =
      stamp (if i.castSucc = 0 then M.entry q
        else if i.castSucc = Fin.last _ then M.exit q else 0) := rfl
  by_cases h : i = 0
  · subst i
    rw [e]
    by_cases a : startAt B 0 q ∈ S
    · simp [a, stamp]
    simp [a, mt (ends.1 q) a |> not_ne_iff.mp]
  rw [e]
  split <;> simp [h, stamp]

theorem at_exit (ends : Ends B M S) (q : P) :
    (finalMark (physical B M S) q).1 = M.exit q := by
  change (physical B M S (B.table.place (finishAt B q)).1
    (B.table.place (finishAt B q)).2).1.1 = _
  rw [located]
  have e : label B M (finishAt B q) =
      stamp (if Fin.last (Fintype.card P + 1) = 0 then M.entry q
        else if Fin.last (Fintype.card P + 1) = Fin.last _ then M.exit q else 0) := rfl
  rw [e]
  by_cases a : finishAt B q ∈ S
  · simp [a, stamp]
  simp [a, mt (ends.2 q) a |> not_ne_iff.mp]

theorem at_readout (c : Z) :
    (zDraw (atRound (physical B M S) i) (.inl c) last).1.1 = spikes B M S i c := by
  classical
  change (physical B M S (B.table.place (readAt B i c)).1
    (B.table.place (readAt B i c)).2).1.1 = _
  rw [located]
  have e : label B M (readAt B i c) = stamp (if M.spot i c then 1 else 0) := rfl
  rw [e]
  by_cases h : readAt B i c ∈ S <;> simp [spikes, reported, h, stamp]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring
