/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Moves

/-!
# Charging a fresh prepared block alongside live data

The original input is held throughout the preparation. Both branches
include the last tick before grouping corresponding columns.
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

def besideFresh (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) Unit ℂ) :
    Matrix (I → X × Y) J ℂ := zipped U (V.submatrix id fun _ => ())

variable [Fintype I] [DecidableEq I] [Nonempty I]
  (L : Layout (fieldPorts p) X) [Occupied L]
  {M : Layout (fieldPorts p) Y} [Occupied M]

def attachFresh (P : Program G₁ ∅ₚ (M.many I)) :
    Program G₁ (L.many I) ((L.pair M).many I) :=
  ((delay L I P.time).par (P.seq (delay M I 0)) (by
    rw [delay_time, Program.seq_time, delay_time])).route
      (Wiring.addRight _) (Wiring.separate L M I)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {P : Program (polynomialAlphabet p) (vacuum p) (M.many I)}
  {V : Matrix (I → Y) Unit ℂ} {k : ℕ}

theorem Source.live (hp : Source P V k) (U : Matrix (I → X) J ℂ) :
    Moves (attachFresh L P) k U (besideFresh U V) := by
  intro n A hn h
  obtain ⟨B, hb, rfl⟩ := Program.route_act h
  obtain ⟨a, b, C, D, rfl, hc, hd, rfl⟩ := Program.par_act hb
  obtain ⟨s, hs, hm⟩ := delay_spread (J := J) L hc
  obtain ⟨t, ht, ht'⟩ := hp.pad M 0 (by omega) hd
  refine ⟨s ∪ t, (card_union_le s t).trans (Nat.add_le_add hs ht), ?_⟩
  intro d T _ hT
  have he : ((C ⊗ₖ D).submatrix (Wiring.separate L M I).basis
      (Wiring.addRight (L.many I)).basis) * T = besideFresh (C * T) D := by
    ext x j
    rw [Matrix.mul_apply]
    change (∑ y, (C (fun i => (x i).1) y * D (fun i => (x i).2) ()) * T y j) =
      (C * T) (fun i => (x i).1) j * D (fun i => (x i).2) ()
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [he, show s ∪ t ∪ d = s ∪ d ∪ t from union_right_comm _ _ _]
  exact zip_window (hm U T hT) (pull_window ht' (fun _ => ()))

end

end FTQCLean.AharonovBenOr.PolynomialMachine
