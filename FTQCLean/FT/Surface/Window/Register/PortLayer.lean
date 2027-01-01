/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Device

/-!
# A feedback port with only current readouts

The port stores its initial bits and one fixed transition at each
time. Before a transition, the physical calendar masks every
occurrence outside the current layer. All other reported bits are
unavailable, even when comparing tapes with different futures.
The tape in the verification of this interface need not be possible.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Patch

structure Port (P E : Type) (d : ℕ) where
  start : P → Slots d
  react : ℕ → (E → F2) → (P → Slots d) → P → Slots d

variable {P X Z E : Type} {d : ℕ}

def gate (t : E → ℕ) (v : E → F2) (i : ℕ) := fun a => if t a = i then v a else 0

def Port.connect (B : Port P E d) (t : E → ℕ) (v : E → F2) : Controller P d where
  start := B.start
  next i := B.react i (gate t v i)

theorem Port.present (B : Port P E d) (t : E → ℕ) (v w : E → F2)
    (i : ℕ) (h : ∀ a, t a = i → v a = w a) :
    (B.connect t v).next i = (B.connect t w).next i := by
  apply congrArg (B.react i)
  funext a
  unfold gate
  split
  · exact h a ‹_›
  rfl

variable [Fintype P]

abbrev Sensor (P X Z : Type) [Fintype P] :=
  (Fin (Fintype.card P + 1) × Z) ⊕ (Fin (Fintype.card P + 1) × X)

def bit (w : Tape P X Z) : Sensor P X Z → F2
  | .inl (i, c) => (w i).1 c
  | .inr (i, c) => (w i).2 c

noncomputable def emitted (f : Sensor P X Z ↪ E) (w : Tape P X Z) : E → F2 :=
  Function.extend f (bit w) 0

def extract (f : Sensor P X Z ↪ E) (v : E → F2) : Tape P X Z :=
  fun i => (fun c => v (f (.inl (i, c))), fun c => v (f (.inr (i, c))))

variable [DecidableEq P] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (G : Patch P X Z) (plus : Bool) (d : ℕ) (e : G.Registers plus d ↪ (P → Slots d))
    (f : Sensor P X Z ↪ E)

noncomputable def panel : Port P E d where
  start := e (G.initial plus d)
  react i v := (G.device plus d e (extract f v)).next i

theorem connected (t : E → ℕ)
    (hz : ∀ i c, t (f (.inl (i, c))) = i.val * 21 + 10)
    (hx : ∀ i c, t (f (.inr (i, c))) = i.val * 21 + 20) (w : Tape P X Z) :
    (G.panel plus d e f).connect t (emitted f w) = G.device plus d e w := by
  have eq (i : ℕ) :
      G.arrive plus d (extract f (gate t (emitted f w) i)) i = G.arrive plus d w i := by
    funext s
    unfold arrive
    split
    · next hi =>
      split
      · next h =>
        have a : (extract f (gate t (emitted f w) i) ⟨_, hi⟩).1 = (w ⟨_, hi⟩).1 := by
          funext c
          have u : t (f (.inl (⟨_, hi⟩, c))) = i := by rw [hz]; simp only; omega
          simp only [extract, gate, u, ↓reduceIte, emitted, f.injective.extend_apply, bit]
        rw [a]
      split
      · next h =>
        have a : (extract f (gate t (emitted f w) i) ⟨_, hi⟩).2 = (w ⟨_, hi⟩).2 := by
          funext c
          have u : t (f (.inr (⟨_, hi⟩, c))) = i := by rw [hx]; simp only; omega
          simp only [extract, gate, u, ↓reduceIte, emitted, f.injective.extend_apply, bit]
        rw [a]
      rfl
    rfl
  simp only [Port.connect, panel, device, eq]

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
