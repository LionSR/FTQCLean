/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Solve

/-!
# Streaming decoder with an explicit cut state

Each step emits just the first slice of a fresh fit and feeds
only its future detector endpoints into the next step. No later
fit can revise the emitted slice. Observations at time i through
i+b are supplied to that step as a function on the row subtype.
-/

open Finset Matrix

namespace SurfaceComputation.Window

variable {J O V : Type} [Fintype J] [Fintype O] [Fintype V]
  {P : DistProblem J O V}

namespace Band

variable (B : Band P)

def stamp (i : ℕ) (z : B.Layer i → F2) (v : V) : F2 :=
  if h : B.time v = i then z ⟨v, h⟩ else 0

def pass (i : ℕ) (z : B.Layer i → F2) (j : B.Edge (i + 1)) : F2 :=
  (P.H *ᵥ B.stamp i z) j.val

noncomputable def emit (i b : ℕ) (c : B.Edge i → F2) (y : B.Rows i b → F2)
    (v : B.Layer i) : F2 :=
  B.fit i b c y ⟨v.val, by have := v.property; omega⟩

/-- Streaming state immediately before choosing slice i. -/
noncomputable def state (b : ℕ) (y : J → F2) : (i : ℕ) → B.Edge i → F2
  | 0 => 0
  | i + 1 => B.pass i (B.emit i b (state b y i) (fun j => y j.val))

/-- The sequence of emitted slices written as a word. -/
noncomputable def decode (b : ℕ) (y : J → F2) (v : V) :=
  B.emit (B.time v) b (B.state b y (B.time v)) (fun j => y j.val) ⟨v, rfl⟩

theorem emitted (b i : ℕ) (y : J → F2) (v : B.Layer i) :
    B.decode b y v.val = B.emit i b (B.state b y i) (fun j => y j.val) v := by
  obtain ⟨v, rfl⟩ := v
  rfl

theorem carry_succ (i : ℕ) (a : V → F2) :
    B.carry (i + 1) a = B.pass i (fun v => a v.val) := by
  funext j
  apply check_congr
  intro v hv
  have := B.span j.val v hv
  have := j.property
  by_cases h : B.time v = i
  · simp [stamp, past, h]
  simp [stamp, past, h, show ¬ B.time v < i + 1 by omega]

/-- The accumulated past affects the next subproblem exactly through
the state, even on inputs outside the decoding guarantee. -/
theorem state_eq (b i : ℕ) (y : J → F2) : B.state b y i = B.carry i (B.decode b y) := by
  cases i with
  | zero =>
    have z : B.past 0 (B.decode b y) = 0 := by ext; simp [past]
    funext j
    simp [state, carry, z]
  | succ i =>
    rw [state, carry_succ]
    exact congrArg (B.pass i) (funext fun v => (B.emitted b i y v).symm)

theorem agrees_candidate (b i : ℕ) (y : J → F2) :
    B.Agrees (i + 1) (B.decode b y) (B.candidate i b (B.decode b y) y) := by
  intro v hv
  by_cases h : B.time v < i
  · exact B.fill_past _ _ v h
  have e : B.time v = i := by omega
  have hv' : i ≤ B.time v ∧ B.time v < i + b + 1 := by omega
  have t := B.emitted b i y ⟨v, e⟩
  rw [state_eq] at t
  rw [candidate, fill, dite_eq_left hv']
  exact t

variable [DecidableEq V] {B} {b : ℕ} {f : V → F2}

theorem invariant (sparse : ¬ Dense P b f) (i : ℕ) :
    B.Extendible i (P.H *ᵥ f) (B.decode b (P.H *ᵥ f)) := by
  induction i with
  | zero =>
    have opt := P.isMinWeight_minWeightDecoder
    exact ⟨_, ⟨opt.1 f, opt.2 f⟩, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ i ih =>
    obtain ⟨g, o, agr⟩ := advance_extends sparse ih
    exact ⟨g, o, fun v h => (B.agrees_candidate _ _ _ v h).trans (agr v h)⟩

/-- One forbidden family covers all irreversible decisions. -/
theorem optimal (B : Band P) (sparse : ¬ Dense P b f) :
    Optimal P (P.H *ᵥ f) (B.decode b (P.H *ᵥ f)) := by
  obtain ⟨g, opt, eq⟩ := B.invariant sparse (univ.sup B.time + 1)
  have h : B.decode b (P.H *ᵥ f) = g :=
    funext fun v => eq v (Nat.lt_succ_of_le (le_sup (f := B.time) (mem_univ v)))
  rwa [h]

end Band

end SurfaceComputation.Window
