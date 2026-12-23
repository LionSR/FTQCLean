/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Physical

/-!
# Repeated input pins have a fixed originating wire
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Selector

def origin (S : Ports) : (r : ℕ) → {A : Ports} → region S r A → A
  | 0, _, i => i
  | r + 1, A, i => (origin S r (A := grid A S) i).1

theorem repeated_origin (S : Ports) (r : ℕ) (b : Wire A Q) (i : region S r A) :
    Entrance.repetition S r b i = b (origin S r i) := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => exact ih (Entrance.duplicate b) i

def fromPin (S A : Ports) (r : ℕ) {x : Q} (z : Stored.Relay x t) :
    side (grid z.pins (region S r A)) (region S r start) → A :=
  Sum.elim (fun i => origin S r i.2)
    (fun i => ((region_empty S start r ⟨fun i => Empty.elim i⟩).false i).elim)

theorem atPins (S : Ports) (r : ℕ) {x : Q} (z : Stored.Relay x t)
    (b : Wire A Q) (y : Wire (region S r start) Q) :
    Sum.elim (z.coding _ (Entrance.repetition S r b)) y = b ∘ fromPin S A r z := by
  funext i
  rcases i with i | i
  · exact repeated_origin S r b i.2
  exact ((region_empty S start r ⟨fun i => Empty.elim i⟩).false i).elim

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
