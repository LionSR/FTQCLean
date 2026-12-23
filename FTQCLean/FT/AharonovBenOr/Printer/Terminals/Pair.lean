/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Cost

/-!
# The two terminal programs run in time bounded by the job description alone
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

variable [Nonempty T] (K : Alphabet T) (b : K.Symbol → Bits) (c : ℕ)

theorem raw_fits (u : Net K J A B) (k : ℕ) (x : LevelReduction.Wire A T) :
    (rawWord x).length ≤ wordCapacity T b c (query u k) := by
  rw [rawWord, symbols_length, wordCapacity, query_length]
  have hc : 0 < Fintype.card T := Fintype.card_pos
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by decide : 0 < 17))
  apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < (13 : ℕ) ^ _ by positivity))
  apply le_trans _ (Nat.le_mul_of_pos_right _ hc)
  omega

omit [Nonempty T] in
theorem pins_fit (u : Net K J A B) (k : ℕ)
    (x : LevelReduction.Wire (ports T (rounds c k u.events.length) B) T) :
    (pinWord (A := B) _ x).length ≤ wordCapacity T b c (query u k) := by
  have hx : (pinWord (A := B) _ x).length = Fintype.card (ports T
      (rounds c k u.events.length) B) :=
    symbols_length (rawOrder T _ B) x
  rw [hx, ports_size, wordCapacity, levels_query, query_length]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  omega

theorem qudit_endpoints (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁)) :
    ∃ L R : Processor, ∀ {J : Type} {A B : Ports} (u : Net K J A B) (k : ℕ),
      let r := rounds c k u.events.length
      (∀ x : LevelReduction.Wire A T, L.applies (T := T) b (query u k) (rawWord x)
        (pinWord (A := A) (T := T) r (Entrance.copies Sites T Q₁ r x))) ∧
      (∀ y : LevelReduction.Wire (ports T r B) T,
        R.applies (T := T) b (query u k) (pinWord (A := B) r y)
          (rawWord (readQudits g a r B y))) := by
  obtain ⟨z⟩ := ‹Nonempty T›
  obtain ⟨L, hl⟩ := word_processor T b c (copying_fast b c T)
  obtain ⟨R, hr⟩ := word_processor T b c (decoding_fast b c g a z)
  refine ⟨L, R, fun u k => ⟨fun x => ?_, fun y => ?_⟩⟩
  · have h := hl _ _ (raw_fits K b c u k x)
    rw [levels_query, copy_letters] at h
    exact h
  have h := hr _ _ (pins_fit K b c u k y)
  rw [levels_query, decode_letters] at h
  exact h

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
