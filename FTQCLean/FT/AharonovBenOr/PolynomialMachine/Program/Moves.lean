/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Delay

/-!
# Composing charged procedures on logical columns

A procedure may be applied to disturbed inputs. The new bad set
depends on the actual charged branch, before choosing any incoming
error or logical reference.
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

variable [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}
  {N : Layout (fieldPorts p) Z} {k : ℕ}

def Moves (P : Program G₁ (L.many I) (M.many I)) (k : ℕ)
    (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) J ℂ) : Prop :=
  ∀ {n A}, n ≤ k → P.act n A → ∃ s : Finset I, s.card ≤ n ∧
    ∀ {t : Finset I} (T : Matrix (I → X) J ℂ), t.card + n ≤ k →
      T ∈ Window t U → A * T ∈ Window (s ∪ t) V

variable {P : Program (polynomialAlphabet p) (L.many I) (M.many I)}
  {R : Program (polynomialAlphabet p) (M.many I) (N.many I)}
  {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ} {W : Matrix (I → Z) J ℂ}

theorem Moves.seq (h : Moves P k U V) (g : Moves R k V W) : Moves (P.seq R) k U W := by
  intro n A hn ha
  obtain ⟨a, b, B, C, rfl, hb, hc, rfl⟩ := Program.seq_act ha
  obtain ⟨s, hs, hs'⟩ := h (by omega) hb
  obtain ⟨t, ht, ht'⟩ := g (by omega) hc
  refine ⟨t ∪ s, (card_union_le _ _).trans (by omega), ?_⟩
  intro d T hd hm
  rw [Matrix.mul_assoc, Finset.union_assoc]
  exact ht' _ (by have := card_union_le s d; omega) (hs' _ (by omega) hm)

theorem Moves.line (h : Moves P k U V) {A} (ha : P.act 0 A) :
    ∃ c : ℂ, A * U = c • V := by
  obtain ⟨s, hs, hu⟩ := h (Nat.zero_le _) ha
  have he := hu U (t := ∅) (by simp) (window_unit _ _)
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs), empty_union] at he
  exact empty_window he

theorem batch_moves {D : I → Program G₁ L M} {n : ℕ} (b : Program.Batch D n)
    {F : I → Matrix Y X ℂ} (hf : ∀ i, (F i)ᴴ * F i = 1)
    (hd : ∀ i, (D i).Line (F i)) (U : Matrix (I → X) J ℂ) :
    Moves b.program k U (Matrix.piKron F * U) := by
  intro m R _ h
  obtain ⟨s, hs, hc⟩ := window_batch (J := J) b hf hd h
  exact ⟨_, hs, fun _ _ ht => hc _ _ ht⟩

theorem delay_moves [Nonempty I] [Occupied L] (n : ℕ) (U : Matrix (I → X) J ℂ) :
    Moves (delay L I n) k U U := by
  intro m A _ h
  obtain ⟨s, hs, hc⟩ := delay_spread (J := J) L h
  exact ⟨_, hs, fun _ _ ht => hc _ _ ht⟩

end

end FTQCLean.AharonovBenOr.PolynomialMachine
