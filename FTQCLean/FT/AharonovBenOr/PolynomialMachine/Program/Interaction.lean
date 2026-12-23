/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Attach

/-!
# Connecting the charged program to the record criterion

The criterion is an algebraic statement on clean slices of a specified
input matrix. It has no noisy-circuit or global success premise.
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

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {k : ℕ}

omit [DecidableEq I] [Fintype X] in
theorem perm_tensor (e : I → Equiv.Perm X) :
    Matrix.piKron (fun i => forwardMatrix (e i)) =
      forwardMatrix (Equiv.piCongrRight e) := by
  ext x y
  rw [Matrix.piKron_apply, fwd]
  simp only [fwd]
  exact delta_product x (fun i => e i (y i))

theorem perm_pull (e : I → Equiv.Perm X) (T : Matrix (I → X) J ℂ)
    (x : I → X) (j : J) :
    (Matrix.piKron (fun i => forwardMatrix (e i)) * T) x j =
      T (fun i => (e i).symm (x i)) j := by
  rw [perm_tensor, pre_map]
  rfl

variable [Nonempty I] (L : Layout (fieldPorts p) X) [Occupied L]

def applyAll (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (e : Equiv.Perm X) :
    Program G₁ (L.many I) (L.many I) :=
  (Program.Batch.assemble (t := (reversible L e).time)
    (fun _ : I => reversible L e) (fun _ => rfl)).program

theorem apply_moves (e : Equiv.Perm X) (U : Matrix (I → X) J ℂ) :
    Moves (applyAll L I e) k U (Matrix.piKron (fun _ : I => forwardMatrix e) * U) :=
  batch_moves _ (fun _ => forward_gram e) (fun _ => reversible_line L e) U

variable (M : Layout (fieldPorts p) Y) [Occupied M] [Fintype Y] [DecidableEq Y]
  (f : Decision I X Y)

def Effective (k : ℕ) (U : Matrix (I → X × Y) J ℂ) (V : Matrix (I → X) J ℂ) : Prop :=
  ∀ (s : Finset I), s.card ≤ k → ∀ r, rows U r = 0 ∨
    (Reliable s f r ∧ decided f r * rows U r ∈ Window s V)

theorem feed_moves {U : Matrix (I → X × Y) J ℂ} {V : Matrix (I → X) J ℂ}
    (he : Effective f k U V) : Moves (feed L M f) k U V := by
  intro n A _ h
  obtain ⟨s, hs, ha⟩ := feed_spread L M f h
  refine ⟨s, hs, ?_⟩
  intro t T ht hm
  exact ha.transfer hm V (he (s ∪ t) ((card_union_le _ _).trans (by omega)))

def couple (e : Equiv.Perm (X × Y)) (U : Matrix (I → X × Y) J ℂ) :=
  Matrix.piKron (fun _ : I => forwardMatrix e) * U

def interact (P : Program G₁ ∅ₚ (M.many I)) (e : Equiv.Perm (X × Y)) :
    Program G₁ (L.many I) (L.many I) :=
  ((attachFresh L P).seq (applyAll (L.pair M) I e)).seq (feed L M f)

theorem interact_moves {P : Program G₁ ∅ₚ (M.many I)} {V : Matrix (I → Y) Unit ℂ}
    (hp : Source P V k) (e : Equiv.Perm (X × Y)) {U T : Matrix (I → X) J ℂ}
    (he : Effective f k (couple e (besideFresh U V)) T) :
    Moves (interact L M f P e) k U T :=
  Moves.seq (Moves.seq (hp.live L U) (apply_moves (L.pair M) e _)) (feed_moves L M f he)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
