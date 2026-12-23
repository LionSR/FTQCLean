/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Pairs

/-!
# Delays and shared time boundaries

The duration is an actual number of paid ticks. Each column has a
distinct occurrence at every tick, even while a target is prepared.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable (L : Layout (fieldPorts p) X) [Occupied L]
  (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]

def delayBank (n : ℕ) :
    Program.Batch (fun _ : I => extraWait (hold L) n) (n + 1) :=
  Program.Batch.assemble _ fun _ => by rw [wait_time, hold_time, Nat.add_comm]

def delay (n : ℕ) : Program G₁ (L.many I) (L.many I) := (delayBank L I n).program

theorem delay_time (n : ℕ) : (delay L I n).time = n + 1 := (delayBank L I n).time

variable {I} [Fintype X] [DecidableEq X] {n a : ℕ}

theorem delay_spread {A : Matrix (I → X) (I → X) ℂ}
    (h : (delay L I n).act a A) :
    ∃ s : Finset I, s.card ≤ a ∧ ∀ {t} (U T : Matrix (I → X) J ℂ),
      T ∈ Window t U → A * T ∈ Window (s ∪ t) U := by
  have h0 : ∀ _ : I, (1 : Matrix X X ℂ)ᴴ * 1 = 1 := by simp
  obtain ⟨s, hs, hu⟩ := window_batch (J := J) (delayBank L I n) (F := fun _ => 1)
    h0 (fun _ => (wait_exact _ (hold_exact L) n).line) h
  refine ⟨s, hs, fun {_} U T ht => ?_⟩
  simpa only [Matrix.piKron_one, Matrix.one_mul] using hu U T ht

def Source {L : Layout Σp X} (P : Program G₁ ∅ₚ (L.many I))
    (U : Matrix (I → X) Unit ℂ) (k : ℕ) : Prop :=
  ∀ {n A}, n ≤ k → P.act n A → ∃ s : Finset I, s.card ≤ n ∧ A ∈ Window s U

theorem Source.pad {P : Program G₁ ∅ₚ (L.many I)} {U : Matrix (I → X) Unit ℂ} {k : ℕ}
    (hp : Source P U k) (n : ℕ) : Source (P.seq (delay L I n)) U k := by
  intro a A ha h
  obtain ⟨b, c, B, C, rfl, hb, hc, rfl⟩ := Program.seq_act h
  obtain ⟨s, hs, hm⟩ := hp (by omega) hb
  obtain ⟨t, ht, ht'⟩ := delay_spread (J := Unit) L hc
  exact ⟨t ∪ s, (card_union_le _ _).trans (by omega), ht' _ _ hm⟩

end

end FTQCLean.AharonovBenOr.PolynomialMachine
