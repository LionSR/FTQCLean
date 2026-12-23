/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Total
import FTQCLean.FT.AharonovBenOr.Network.Response.Completion
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.PairedBatch

/-!
# The trace and idle symbols in the polynomial alphabet

A discard is paired with the identity on its input. This choice
is made syntactically and is independent of physical noise.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

def idleLabel (p : ℕ) [Fact p.Prime] : (polynomialAlphabet p).Symbol :=
  Sum.inl ⟨false, .idle⟩

def traceLabel (p : ℕ) [Fact p.Prime] : (polynomialAlphabet p).Symbol :=
  Sum.inr Extra.discard

def emptyView : LevelReduction.start → one := Empty.elim

inductive ReleasePair (p : ℕ) [Fact p.Prime] :
    ∀ g e : (polynomialAlphabet p).Symbol,
      ((polynomialAlphabet p).input g → (polynomialAlphabet p).input e) →
      ((polynomialAlphabet p).output g → (polynomialAlphabet p).output e) → Prop
  | trace : ReleasePair p (traceLabel p) (idleLabel p) id emptyView

def companion (p : ℕ) [Fact p.Prime] : Companion (polynomialAlphabet p) where
  paired := ReleasePair p
  empty := by
    intro g e i o h
    cases h
    exact ⟨fun x => Empty.elim x⟩

theorem paired_leaf : PairedScript (companion p) (drop p).net
    (PolynomialMachine.single (.idle : FieldGate p false)).net := by
  refine ⟨⟨fun x => Empty.elim x⟩, ?_⟩
  intro m e
  refine ⟨fun _ => e (), rfl, ?_⟩
  intro o
  have he : o = emptyView := funext fun x => Empty.elim x
  rw [he]
  exact Shadow.sink (R := companion p) (e ()) (ReleasePair.trace (p := p))

theorem polynomial_complete {A B : Ports} (u : Net G₁ J A B) : Completed (companion p) u := by
  apply Completed.of_symbols _ u
  intro j g
  let idle : Net G₁ J one one := .gate (G := G₁) j (idleLabel p)
  have hi : idle.Simple := pure_symbol (p := p) (idleLabel p) (by intro h; cases h)
  by_cases he : g = Sum.inr Extra.discard
  · subst g
    refine ⟨one, .wires idle (Equiv.refl _) (hideAll one), hi, ?_, idle, hi⟩
    have ht : Shadow (companion p) id emptyView (Net.gate (G := G₁) j (traceLabel p)) idle :=
      Shadow.sink (R := companion p) j (ReleasePair.trace (p := p))
    exact ht.reroute _ _ (fun _ => rfl) (fun x => Empty.elim x)
  exact Spare.simple (pure_symbol g he) (.gate (G := G₁) j (Sum.inr Extra.blank))
    (pure_symbol (p := p) (Sum.inr Extra.blank) (by intro h; cases h)) idle hi

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
