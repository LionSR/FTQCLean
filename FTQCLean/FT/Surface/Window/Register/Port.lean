/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Limits

/-!
# An autonomous input port for rolling feedback

Fill the queue, try candidates, retire one slice at a time and
eventually hold the output. The finite register selects its own
next action. A pulse receives one word, with zeros for padding
and steps without input. Only the test harness `step` has a tape.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

abbrev Machine := (Fin (b + 2) × Queue Q b) ⊕ A.Active known b ⊕ (P → F2)

def idle : A.Machine known b := .inl (0, 0)

noncomputable def launch (i : ℕ) (s : A.Store known b i) : A.Machine known b :=
  if h : i < Fintype.card P + 2 then
    .inr (.inl ⟨⟨i, h⟩, A.beginAt known b i s⟩)
  else if e : i = Fintype.card P + 2 then
    .inr (.inr (A.finish known b (e ▸ s)))
  else A.idle known b

def cursor : A.Machine known b → ℕ
  | .inl (k, _) => k.val
  | .inr (.inl ⟨i, _⟩) => i.val + b + 1
  | .inr (.inr _) => Fintype.card P + 2 + b + 1

def wants : A.Machine known b → Bool
  | .inl (k, _) => decide (k.val < b + 1)
  | .inr (.inl ⟨i, u⟩) => !decide (u.2.2.1.val < A.tests known b i.val)
  | .inr (.inr _) => false

def request (s : A.Machine known b) : Option (Fin (Fintype.card P + 1)) :=
  if A.wants known b s then
    if h : A.cursor known b s < Fintype.card P + 1 then some ⟨_, h⟩ else none
  else none

noncomputable def pulse (s : A.Machine known b) (fresh : Q → F2) : A.Machine known b :=
  match s with
  | .inl (k, w) =>
    if h : k.val < b + 1 then .inl (⟨k.val + 1, by omega⟩, slide w fresh)
    else A.launch known b 0 (A.load known b w)
  | .inr (.inl ⟨i, u⟩) =>
    if u.2.2.1.val < A.tests known b i.val then
      .inr (.inl ⟨i, A.testNext known b i.val u⟩)
    else A.launch known b (i.val + 1) (A.commitAt known b i.val u fresh)
  | .inr (.inr z) => .inr (.inr z)

noncomputable def step (r : Reports P Q) (s : A.Machine known b) : A.Machine known b :=
  A.pulse known b s ((A.request known b s).elim 0 r)

theorem terminal (r : Reports P Q) (z : P → F2) :
    A.step known b r (.inr (.inr z)) = .inr (.inr z) := rfl

theorem offered (r : Reports P Q) {s : A.Machine known b} (h : A.wants known b s) :
    A.step known b r s = A.pulse known b s (stream r (A.cursor known b s + 1)) := by
  unfold step request
  rw [ite_eq_left h, stream]
  split <;> rfl

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
