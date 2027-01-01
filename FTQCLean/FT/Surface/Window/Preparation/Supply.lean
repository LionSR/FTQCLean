/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Test

/-!
# Substituting the physical preparation law

A supply exports a physical draw on the existing alphabet. The
separate comparison only appears in proofs of correctness and cost.
It can be used unchanged when naming a target by a different phase.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open Register.Factory
open Register.Factory.Sweep.Latency.Concurrent.Live (q)
open Relay.Ledger (restrict)
open Bell (pa Mask)
open Memory.Extraction (Stamp)

namespace Buffer

variable {P : Type} [Fintype P] [DecidableEq P]

structure Supply (b : ℕ) {C : Recipe P} (D : C.Model) where
  run : {Ω : Type} → (Ω → Finset C.Event) → (Ω → C.Event → Stamp) → Ω → Draw (Block P)
  test : {Ω : Type} → (Ω → Finset C.Event) → (Ω → C.Event → Stamp) → Test Ω C.Event
  sound : ∀ {Ω : Type} f M (ω : Ω),
    let a := test f M
    ¬ a.fails ω → (run f M ω).Ensures
      (fun u => Scanned.Phase u.ket (pa (D.error a.path a.mark ω) *ᵥ D.goal))
  paid : ∀ {Ω : Type} (f : Ω → Finset C.Event) M {ρ : C.Event → ℝ} {r : ℝ},
    (∀ i, 0 ≤ ρ i) → (∀ i, ρ i ≤ limit r) → 0 ≤ r → r ≤ 1 →
      (test f M).Paid b f ρ r

noncomputable def Supply.restate {b : ℕ} {C : Recipe P} {D : C.Model} (S : Supply b D)
    {v : (P → F2) → ℂ} (h : Scanned.Phase D.goal v) : Supply b (D.restate h) where
  run := S.run
  test := S.test
  sound f M ω ok :=
    (S.sound f M ω ok).mono (fun _ e => chain e (displace _ h))
  paid := S.paid

end Buffer

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

noncomputable def supply {b : ℕ} (hb : 1 ≤ b) (size : Fintype.card P + 1 ≤ 3 * b ^ 2) :
    Buffer.Supply b (B.model plus) where
  run f M ω := B.buffered plus b (B.draw f M ω)
  test f M := B.test plus b f M
  sound f M ω := B.compared plus b f M ω
  paid f M := fun {_ _} pos bound hr hu => B.paid plus b f M pos bound hr hu hb size

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
