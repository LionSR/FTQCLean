/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Supply

/-!
# Folded Y states retain their physical phase-layer faults

Run sliding feedback on the noisy plus preparation. The subsequent
S, inverse S and controlled-Z layer is the original layer on the
same addresses. The comparison changes no mark on that layer.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open Register.Factory
open Register.Factory.Sweep.Latency.Concurrent.Live (q)
open Relay.Ledger (restrict)
open Bell (pa Mask)
open Memory.Extraction (Stamp)
open SurfaceUniversal PatchRegister

namespace Fold

variable {m b : ℕ} {Ω : Type}

noncomputable def test (b : ℕ) (path : Ω → Finset (Event m)) (M : Ω → Event m → Stamp) :=
  ((square m).test true b (restrict (Layout.left _ _) path)
    (fun ω => M ω ∘ Sum.inl)).beside path M

theorem test_eq (path : Ω → Finset (Event m)) (M : Ω → Event m → Stamp) (ω : Ω) :
    let a := test b path M
    let d := (square m).test true b (restrict (Layout.left _ _) path) (fun t => M t ∘ Sum.inl)
    input a.path a.mark ω = (square m).draw d.path d.mark ω ∧
      after a.path a.mark ω = after path M ω := by
  intro a d
  constructor
  · rw [input]
    have e : restrict (Layout.left _ _) a.path = d.path := d.earlier path M
    rw [e]
    rfl
  funext j
  simp only [after, show Sum.inr j ∈ a.path ω ↔ Sum.inr j ∈ path ω from d.present path M ω j]
  rfl

noncomputable def supply (hb : 1 ≤ b) (size : Fintype.card (SurfaceQubit m) + 1 ≤ 3 * b ^ 2) :
    Buffer.Supply b (model m) where
  run f M ω := ((square m).buffered true b (input f M ω)).map (finish (after f M ω))
  test := test b
  sound := by
    intro Ω f M ω a ok
    have ha := (square m).compared true b (restrict (Layout.left _ _) f)
      (fun t => M t ∘ Sum.inl) ω ok
    refine ha.map ?_
    intro u hu
    change Scanned.Phase (finish (after f M ω) u).ket
      (pa (error a.path a.mark ω) *ᵥ Target.ket m .y)
    obtain ⟨e, h⟩ := test_eq (b := b) f M ω
    unfold Fold.error
    rw [e, h]
    exact delivered _ _ _ (chain hu (displace _ (plus_phase m)))
  paid := by
    intro Ω f M ρ r pos bound hr hu
    exact Buffer.Test.beside_paid _ f M pos bound hr hu
      ((square m).paid true b _ _ (fun i => pos _) (fun i => bound _) hr hu hb size)

end Fold

namespace Kind

noncomputable def supply (m : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (size : Fintype.card (SurfaceQubit m) + 1 ≤ 3 * b ^ 2) :
    (a : Kind) → Buffer.Supply b (a.model m)
  | .basis false => ((square m).supply false hb size).restate (zero_phase m)
  | .basis true => ((square m).supply true hb size).restate (plus_phase m)
  | .y => Fold.supply hb size

end Kind

end LatticeSurgery.Seam.Parallel.Initialization
