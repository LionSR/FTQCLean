/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Bounds

/-!
# Theorem 14 as an executable specification on ordered qudit words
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

/-- The measured universal threshold with the three classical programs.
The hardware file is realizable. Every conforming layout, every run of
the terminal programs and every finite postprocessing of the measured
word are covered by the same budget and variation estimate. -/
theorem theorem14_qudit_executable (W : Target.SetUp T) (hw : W.Valid) :
    ∃ μ : ℝ, 0 < μ ∧
    ∀ K : Target.SetUp T, K.Valid → K.letters.Finite → FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W))
      (L R : Processor) (C : Entrance.Budget),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
    ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let n := Fintype.card A
      let v := u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize v ε ∧
      ∃ (l : List (Token (Target.alphabet W).Symbol))
        (p : CircuitCode.Wiring (Target.alphabet W)),
        M.Halts (query u k) l ∧ l.foldl CircuitCode.Wiring.next [] = [p] ∧
        CircuitCode.count l = p.size ∧
        (p.inputs : ℝ) ≤ n * C.space.cost v ε ∧ (p.outputs : ℝ) ≤ n * C.space.cost v ε ∧
        (p.size : ℝ) ≤ v * C.size.cost v ε ∧ (p.ticks : ℝ) ≤ u.ticks * C.time.cost v ε ∧
        (∃ (I X Y : Ports) (z : Rows (Target.alphabet W) I X Y) (x : X → ℕ) (y : Y → ℕ),
          FitsTable p.table z x y) ∧
        ∀ (I : Type) [DecidableEq I] (X Y : Ports) (z : Rows (Target.alphabet W) I X Y)
          (x : X → ℕ) (y : Y → ℕ) (h : FitsTable p.table z x y),
          QuditInstalled M L R C u n k p z h μ ε := by
  obtain ⟨g, a, μ, hμ, hs⟩ := theorem14_qudit_universal W hw
  refine ⟨μ, hμ, fun K hk hf hp => ?_⟩
  obtain ⟨M, L, R, C, c, ht⟩ := hs K hk hf hp
  refine ⟨M, L, R, C, ?_⟩
  intro J A B u hu ε he
  obtain ⟨hk, l, p, hl⟩ := ht J A B u hu ε he
  obtain ⟨hi, ho, hs, hd⟩ := hl.resources
  rw [hl.file.volume] at hs
  obtain ⟨I, z, hz⟩ := hl.file.realized
  refine ⟨hk, l, p, hl.file.printed, hl.file.parsed, hl.file.volume, hi, ho, hs, hd,
    ⟨I, _, _, z, _, _, hz⟩, ?_⟩
  intro I _ X Y z x y h
  exact hl.installed h

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
