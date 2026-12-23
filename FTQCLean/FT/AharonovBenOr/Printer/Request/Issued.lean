/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Request.Runtime
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Bounds

/-!
# A polynomial clock for a measured hardware file
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime
attribute [local instance] rawSites

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

open Turing CircuitCode PhysicalClock FinitePrecision.BitTime

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}
variable {M : Printer K W} {C : Entrance.Budget} {u : Net K J A B}
    {a : Adapter T (words T Q₁)} {g : Adapter Q₁ (words Q₁ T)}
    {s : ℕ} {l : List (Token W.Symbol)} {p : CircuitCode.Wiring W}
    {L R : Processor}

open CircuitCode.Concise

variable {n : ℕ}

/-- The printer and the two terminal programs run on the compact
description. The interpretation below concerns the original source. -/
structure Delivery (M : Printer K W) (L R : Processor) (C : Entrance.Budget)
    (u : Net K J A B) (s k n : ℕ) (l : List (Token W.Symbol))
    (p : CircuitCode.Wiring W) (μ ε : ℝ) : Prop where
  issued : ∃ r g a, QuditIssued M L R C (compact u) s k r g a l p μ ε
  total : Concise.spent M L R (query (compact u) k) l ≤ n

variable (h : Delivery M L R C u s k n l p μ ε)

include h in
theorem Delivery.printed :
    let q := query (compact u) k
    (input M.read q).length + (file M.write l).length ≤ n ∧
    Nonempty (TM2OutputsInTime M.program.bundle (input M.read q) (some (file M.write l)) n) ∧
    OnMenu M.menu l ∧ l.foldl CircuitCode.Wiring.next [] = [p] ∧
    CircuitCode.count l = p.size ∧
    ∃ (I X Y : Ports) (z : Rows W I X Y) (x : X → ℕ) (y : Y → ℕ),
      FitsTable p.table z x y := by
  obtain ⟨r, g, a, v⟩ := h.issued
  obtain ⟨I, z, hz⟩ := v.file.realized
  have hc := h.total
  dsimp only [Concise.spent] at hc
  refine ⟨?_, Concise.raise (M := M.program) ?_ v.file.printed.2, v.file.printed.1,
    v.file.parsed, v.file.volume, I, _, _, z, _, _, hz⟩ <;> omega

include h in
theorem Delivery.resources :
    (p.inputs : ℝ) ≤ s * C.space.cost u.events.length ε ∧
    (p.outputs : ℝ) ≤ s * C.space.cost u.events.length ε ∧
    (p.size : ℝ) ≤ u.events.length * C.size.cost u.events.length ε ∧
    (p.ticks : ℝ) ≤ u.ticks * C.time.cost u.events.length ε := by
  obtain ⟨_, _, _, v⟩ := h.issued
  simpa only [(compact_cost u).1, (compact_cost u).2.1, v.file.volume] using v.resources

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
