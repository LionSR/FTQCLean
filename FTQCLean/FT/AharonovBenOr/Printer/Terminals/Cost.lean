/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Words
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Requests

/-!
# Polynomial-time grouping and broadcasting with the original circuit request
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

variable {E : Type} (b : E → Bits) (c : ℕ)

theorem word_height (T : Ports) :
    Bound (FinitePrecision.BitTime.length (wordInput T b))
      (fun p => 2 ^ levels c p.1) := by
  have h : Fast (wordInput T b) (input b) Prod.fst := Fast.fst
  exact h.size.trans ((height_bound b c).pull Prod.fst)

theorem copying_fast (T : Ports) :
    Fast (wordInput T b) (lists (letterCode T))
      (fun p => copyLetters (T := T) (levels c p.1) p.2) := by
  have hl : Fast (wordInput T b) (lists (letterCode T)) Prod.snd := Fast.snd
  have hh := (height_fast b c).comp (Fast.fst (b := lists (letterCode T)))
  have hf := (broadcast_fast _ (Fintype.card T)).comp hl
  have hr := broadcast_levels_fast (Fintype.card Sites) Fintype.card_pos hf hh
    (word_height b c T)
  exact (broadcast_fast _ (Fintype.card Q₁)).comp hr

theorem decoding_fast [Nonempty T] (g : Adapter Q₁ (words Q₁ T))
    (a : Adapter T (words T Q₁)) (zero : T) :
    Fast (wordInput T b) (lists (letterCode T))
      (fun p => decodeLetters g a zero (levels c p.1) p.2) := by
  let : Nonempty Q₁ := ⟨(0 : ZMod 17)⟩
  let e := Fintype.equivFin Q₁
  have hl : Fast (wordInput T b) (lists (letterCode T)) Prod.snd := Fast.snd
  have h := (height_fast b c).comp (Fast.fst (b := lists (letterCode T)))
  have hf := (groups_fast Q₁ (symbol_tests (Fintype.equivFin T))
    (symbol e) g.report zero).comp hl
  have hr := ballot_fast sourceDecoder (0 : ZMod 17) e hf h
  exact (groups_fast T (symbol_tests e) (letterCode T) a.report (0 : ZMod 17)).comp hr

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
