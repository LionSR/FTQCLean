/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Budget

/-!
# Physical timeline with repeated input wires and a fixed vote
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

structure LoadedRun (W : SetUp Q) (S A B : Ports) where
  level : ℕ
  names : Ports
  rows : Rows (alphabet W).clocked names (region S level A) (region S level B)
  vote : Wire (region S level B) Q → Wire B Q

namespace LoadedRun

variable (z : LoadedRun W S A B)

structure Costed (u : Net K J A B) (C : Budget) (E : Polylog) (ε : ℝ) : Prop where
  once : z.rows.net.events.Nodup
  timed : z.rows.net.Timed
  cost : C.Holds u z.rows.net u.space ε
  registers : ∀ X : Ports, (Fintype.card (region S z.level X) : ℝ) ≤
    Fintype.card X * E.cost u.events.length ε

def Output (u : Net K J A B) (μ ε : ℝ) : Prop :=
  ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    z.rows.Accurate (repetition S z.level x) (f ∘ z.vote) (expected u x f) μ (ε / 2) ∧
    z.rows.net.LocalOutput (repetition S z.level x) (f ∘ z.vote) (expected u x f) μ (ε / 2)

structure Simulates (u : Net K J A B) (C : Budget) (E : Polylog) (μ ε : ℝ) : Prop
    extends z.Costed u C E ε where
  output : z.Output u μ ε

end LoadedRun

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
