/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Validation

/-!
# A physically timed verified uniform linear-code source

Every occurrence, including a failed blank, arithmetic primitive,
wait, or discard, contributes to one shared charge. No assumption is
made on the matrix at a marked location. Both acceptance and rejection
are retained. No clean reserve is supplied from outside the device.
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

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

local notation "Pairs" => (I → κ × κ)
local notation "Records" => (I → TripleField p)
local notation "Words" => (I → FiveField p)
local notation "χ" => QuditPauli.phaseChar p

variable [Nonempty I] (C : LinearCode (ZMod p) I)

def beforeErase : Program G₁ ∅ₚ ((duo p).many I) :=
  (fiveSeed C).seq (validate C)

def verified : Program G₁ ∅ₚ Letters :=
  (beforeErase C).seq (eraseRight (cell p) (cell p) I)

theorem before_erase {n A} (hn : n ≤ 1) (h : (beforeErase C).act n A) :
    ∃ s : Finset I, s.card ≤ n ∧ ∀ y, rows A y ∈ Window s (uniformColumn C) := by
  obtain ⟨a, b, D, V, rfl, hd, hv, rfl⟩ := Program.seq_act h
  by_cases ha : a = 0
  · subst a
    obtain ⟨u, rfl⟩ := five_clean C _ hd
    obtain ⟨s, hs, hV⟩ := validate_moves (C := C) (by omega) hv
    have hh := hV _ (t := ∅) (by simpa using hn) (window_unit _ _)
    rw [union_empty] at hh
    refine ⟨s, by omega, ?_⟩
    intro y
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ u (keep_rows hh y)
  obtain ⟨lot, rfl, hlot⟩ := five_alternatives C hd (by omega)
  have hb : b = 0 := by omega
  subst b
  obtain ⟨s, hs, hs'⟩ := validated_rows hlot hv
  exact ⟨s, by omega, hs'⟩

theorem verified_source : Source (verified C) (uniformColumn C) 1 := by
  intro n A hn ha
  obtain ⟨a, b, B, D, rfl, hb, hd, rfl⟩ := Program.seq_act ha
  obtain ⟨s, hs, hx⟩ := before_erase C (by omega) hb
  obtain ⟨t, ht, hm⟩ := erase_spread (cell p) (cell p) hd hx
  exact ⟨_, (card_union_le t s).trans (by omega), hm⟩

theorem verified_clean : (verified C).Line (uniformColumn C) := by
  intro A ha
  obtain ⟨s, hs, hm⟩ := verified_source C (n := 0) (by decide) ha
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)] at hm
  exact empty_window hm

end

end FTQCLean.AharonovBenOr.PolynomialMachine
