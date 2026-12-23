/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Coset

/-!
# Bounding candidate errors after any one corrupted preparation

The same exceptional set must explain both the computational records
and the phase record. Passing separate tests with unrelated sets would
not give this support bound.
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

def Accepted (C : LinearCode κ I) (r : Records) : Prop :=
  ∃ s : Finset I, s.card ≤ 1 ∧ Near C s (viewData r) ∧ Near C s (viewGuard r) ∧
    Near C.dual s (viewPhase r)

variable {C : LinearCode (ZMod p) I} {a : Lot I p} {r : I → TripleField p}

theorem MainOk.eigen (h : MainOk C a) (r : Records) : Eigen C 0 (candidate a r) := by
  intro x d hd
  rw [h.invariant r x hd]
  simp [phase]

theorem data_control (hd : CleanSeed C a.data) (hb : CleanSeed C a.control) (r : Records) :
    SupportCoset C 0 (candidate a r) := by
  intro x hx
  obtain ⟨b, h₁, _, _, h₂⟩ := term_present hx
  simpa using C.add_mem (hd.mem h₁) (hb.mem h₂)

theorem data_guard (hd : CleanSeed C a.data) (he : CleanSeed C a.guard) (r : Records) :
    SupportCoset C (viewGuard r) (candidate a r) := by
  intro x hx
  obtain ⟨b, h₁, _, h₂, _⟩ := term_present hx
  simpa using C.sub_mem (hd.mem h₁) (he.mem h₂)

theorem tap_control (ha : CleanSeed C a.tap) (hb : CleanSeed C a.control) (r : Records) :
    SupportCoset C (viewData r) (candidate a r) := by
  intro x hx
  obtain ⟨b, _, h₁, _, h₂⟩ := term_present hx
  rw [show x - viewData r = b - (viewData r - (x - b)) by abel]
  exact C.sub_mem (hb.mem h₂) (ha.mem h₁)

theorem perfect_candidate (h : MainOk C a) (g : CheckOk C a) (r : Records) :
    CleanSeed C (candidate a r) :=
  empty_window (eigen_window (data_control h.1 g.1 r) (h.eigen r) near_zero near_zero)

theorem accepted_candidate (h : AtMostOne C a) (ha : Accepted C r) :
    ∃ s : Finset I, s.card ≤ 1 ∧ candidate a r ∈ Window s (uniformColumn C) := by
  obtain ⟨s, hs, hv, hw, hz⟩ := ha
  refine ⟨s, hs, ?_⟩
  rcases h with ⟨hm, hc⟩ | ⟨_, ⟨hc, hd | ht⟩ | ⟨hm, hb | he⟩⟩
  · exact eigen_window (data_control hm.1 hc.1 r) (hm.eigen r) near_zero near_zero
  · exact eigen_window (data_control hd hc.1 r) (fun x _ h => hc.eigen r x h) near_zero hz
  · exact eigen_window (tap_control ht hc.1 r) (fun x _ h => hc.eigen r x h) hv hz
  · exact eigen_window (data_control hm.1 hb r) (hm.eigen r) near_zero near_zero
  exact eigen_window (data_guard hm.1 he r) (hm.eigen r) hw near_zero

end

end FTQCLean.AharonovBenOr.PolynomialMachine
