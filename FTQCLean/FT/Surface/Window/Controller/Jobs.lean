/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Folded
import FTQCLean.FT.Surface.Prepared.Jobs

/-!
# Buffered preparations for each reserved job

Every job uses the final distance for its lookahead, including a strip
in an earlier growth step. The supply type retains that job's patch,
target, phase convention and complete occurrence alphabet.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Job

variable {K : ℕ} {A B : Type}

noncomputable def buffered : (j : Job K A B) → Buffer.Supply (K + 2) (proof j)
  | .inl (_, x) => Kind.supply _ (by omega) (area le_rfl le_rfl) (purpose x)
  | .inr (_, i, p, false) => (wide i).supply p (by omega) (area (by omega) (by omega))
  | .inr (_, i, p, true) => (tall i).supply p (by omega) (area (by omega) (by omega))

variable {Ω : Type}

/-- The recipe supplies only the location alphabet. There is no
model, residual frame or failure predicate in the physical draw. -/
noncomputable def squareDraw (m : ℕ) : (x : Kind) → (Ω → Finset (x.prepare m).Event) →
    (Ω → (x.prepare m).Event → Stamp) → Ω → Draw (Initialization.Square m)
  | .basis p, f, l, ω => (square m).buffered p (m + 1) ((square m).draw f l ω)
  | .y, f, l, ω =>
    ((square m).buffered true (m + 1) (Fold.input f l ω)).map (Fold.finish (Fold.after f l ω))

noncomputable def perform : (j : Job K A B) → (Ω → Finset (circuit j).Event) →
    (Ω → (circuit j).Event → Stamp) → Ω → Draw (Initialization.Block (Shape j))
  | .inl (_, x) => squareDraw (K + 1) (purpose x)
  | .inr (_, i, p, false) => fun f l ω => (wide i).buffered p (K + 2) ((wide i).draw f l ω)
  | .inr (_, i, p, true) => fun f l ω => (tall i).buffered p (K + 2) ((tall i).draw f l ω)

theorem perform_eq (j : Job K A B) (f : Ω → Finset (circuit j).Event)
    (l : Ω → (circuit j).Event → Stamp) (ω : Ω) :
    perform j f l ω = (buffered j).run f l ω := by
  rcases j with ⟨a, x⟩|⟨c, i, p, _|_⟩
  · have h (kind : Kind) (u : Ω → Finset (kind.prepare (K + 1)).Event)
        (v : Ω → (kind.prepare (K + 1)).Event → Stamp) :
        squareDraw (K + 1) kind u v ω =
          (Kind.supply _ (b := K + 2) (by omega) (area le_rfl le_rfl) kind).run u v ω := by
      rcases kind with ⟨_|_⟩|_ <;> rfl
    exact h (purpose x) f l
  · rfl
  · rfl

end Job

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
