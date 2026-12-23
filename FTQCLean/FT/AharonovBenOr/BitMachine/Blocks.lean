/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

/-!
# Finite two-state code blocks for the compiler

The four stacks contain individual bits. One block consists of
a finite set of labels with an entry and a single continuation.
Runs count Mathlib TM2 steps in every enclosing program.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

inductive Lane where
  | main | keep | tmp | aux
  deriving DecidableEq, Fintype

abbrev Bits := List Bool
abbrev Store := Lane → Bits
abbrev Statement (L : Type) := TM2.Stmt (fun _ : Lane => Bool) L Bool
abbrev State (L : Type) := TM2.Cfg (fun _ : Lane => Bool) L Bool

structure Block where
  Lab : Type
  [finite : Fintype Lab]
  entry : Lab
  code : ∀ {L : Type}, (Lab → L) → L → Lab → Statement L

attribute [instance] Block.finite

def atLabel {L : Type} (j : L) (s : Store) : State L := ⟨some j, false, s⟩

def Reaches {L : Type} (M : L → Statement L) (a b : State L) (n : ℕ) :=
  Nonempty (EvalsToInTime (TM2.step M) a (some b) n)

def Runs (B : Block) (s t : Store) (n : ℕ) :=
  ∀ ⦃L : Type⦄ (M : L → Statement L) (f : B.Lab → L) (z : L),
    (∀ i, M (f i) = B.code f z i) →
      Reaches M (atLabel (f B.entry) s) (atLabel z t) n

variable {L : Type} {M : L → Statement L} {a b c : State L}
    {B : Block} {s u : Store}

theorem Reaches.once (he : TM2.step M a = some b) : Reaches M a b 1 :=
  ⟨⟨⟨1, he⟩, le_rfl⟩⟩

theorem Reaches.mono (h : Reaches M a b n) (hn : n ≤ m) : Reaches M a b m := by
  obtain ⟨v⟩ := h
  exact ⟨⟨v.toEvalsTo, v.steps_le_m.trans hn⟩⟩

theorem Reaches.then (h : Reaches M a b n) (g : Reaches M b c m) :
    Reaches M a c (n + m) := by
  obtain ⟨v⟩ := h
  obtain ⟨w⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ v w⟩

theorem Runs.mono (h : Runs B s u n) (hn : n ≤ m) : Runs B s u m := by
  intro T Q f z he
  exact (h Q f z he).mono hn

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
