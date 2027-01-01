/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Local
import FTQCLean.FT.Surface.Window.Preparation.Patch

/-!
# Packing and driving both finite registers

The first check word is ready at offset 10 of a 21-layer round.
The other follows at offset 20. Each advances its own controller.
The bank need never keep a separate copy of the earlier word.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (G : Patch P X Z) (plus : Bool) (d : ℕ)

abbrev Slots (d : ℕ) := Fin (12 * d + 28) → F2

theorem pack (q : Nonempty P) :
    Nonempty (G.Registers plus d ↪ (P → Slots d)) := by
  apply Function.Embedding.nonempty_iff_card_le.mpr
  simp only [Registers, Slots, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card F2 = 2 from rfl, ← pow_mul]
  refine (Nat.mul_le_mul (G.x.machine_area (!plus) d q)
    (G.z.machine_area plus d q)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [Fintype.card_pos_iff.mpr q])

structure Controller (P : Type) (d : ℕ) where
  start : P → Slots d
  next : ℕ → (P → Slots d) → P → Slots d

def Controller.run {P : Type} {d : ℕ} (C : Controller P d) : ℕ → P → Slots d
  | 0 => C.start
  | i + 1 => C.next i (C.run i)

noncomputable def arrive (r : Tape P X Z) (t : ℕ) (s : G.Registers plus d) :
    G.Registers plus d :=
  if h : t / 21 < Fintype.card P + 1 then
    if t % 21 = 10 then (G.x.receive (!plus) d s.1 (r ⟨_, h⟩).1, s.2)
    else if t % 21 = 20 then (s.1, G.z.receive plus d s.2 (r ⟨_, h⟩).2)
    else s
  else s

variable (e : G.Registers plus d ↪ (P → Slots d))

noncomputable def device (r : Tape P X Z) : Controller P d where
  start := e (G.initial plus d)
  next t := Function.extend e (e ∘ G.arrive plus d r t) id

noncomputable def answer : (P → Slots d) → Bell.Mask P :=
  Function.extend e
    (fun s => (G.x.result (!plus) d s.1, G.z.result plus d s.2)) 0

theorem update (r : Tape P X Z) (t : ℕ) (s : G.Registers plus d) :
    (G.device plus d e r).next t (e s) = e (G.arrive plus d r t s) :=
  e.injective.extend_apply _ _ _

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
