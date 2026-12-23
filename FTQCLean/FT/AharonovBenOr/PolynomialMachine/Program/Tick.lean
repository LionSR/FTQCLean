/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Focus

/-!
# A paid tick for each addressed feedback operation

Only the target of the addressed gate changes in the clean branch.
The remaining ports are controlled or explicitly delayed.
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

def pin (i : I) : Unit ↪ I := ⟨fun _ => i, fun _ _ _ => rfl⟩

def pinTwo (i j : I) (h : i ≠ j) : Option Unit ↪ I where
  toFun := doublet i j
  inj' a b := by cases a <;> cases b <;> simp [doublet, h, h.symm]

def pinThree (i j k : I) (h : i ≠ j) (u : i ≠ k) (v : j ≠ k) :
    (Option Unit ⊕ Unit) ↪ I where
  toFun := Sum.elim (doublet i j) fun _ => k
  inj' := by
    rintro ((_ | _) | _) ((_ | _) | _) <;>
      intro he <;> first | rfl | exact (h he).elim | exact (u he).elim | exact (v he).elim |
        exact (h.symm he).elim | exact (u.symm he).elim | exact (v.symm he).elim

variable [Fintype I] [DecidableEq I] {L : Layout (fieldPorts p) X}

theorem untouched (e : L.ports ↪ I) (g : FeedbackGate I p) (ht : g.target ∈ Set.range e)
    (x : I → κ) : ((focus e).basis (g.perm x)).2 = ((focus e).basis x).2 := by
  funext i
  have hi : i.val ≠ g.target := fun h => i.property (h.symm ▸ ht)
  change g.perm x i.val = x i.val
  simp [hi]

def tick (h : 4 ≤ Fintype.card I) (g : FeedbackGate I p) : Program G₁ (Wₚ I) (Wₚ I) :=
  match g with
  | .shift t a => addressed (single (.shift a)) rfl (pin t) (by
      exact lt_of_lt_of_le (show Fintype.card Unit < 4 by decide) h)
  | .sum c t d => addressed (double .plus) rfl (pinTwo c t d) (by
      exact lt_of_lt_of_le (show Fintype.card (Option Unit) < 4 by decide) h)
  | .multiplyAdd l r t u v w =>
    addressed (multiply p) rfl (pinThree l r t u v w) (by
      exact lt_of_lt_of_le (show Fintype.card (Option Unit ⊕ Unit) < 4 by decide) h)

theorem addressed_time (u : Program G₁ L L) (hu : u.time = 1)
    (e : L.ports ↪ I) (h : Fintype.card L.ports < Fintype.card I) :
    (addressed u hu e h).time = 1 := by
  unfold addressed
  rw [Program.route_time, Program.par_time, hu]

theorem tick_time (h : 4 ≤ Fintype.card I) (g : FeedbackGate I p) :
    (tick h g).time = 1 := by
  cases g <;> simp only [tick, addressed, Program.route_time, Program.par_time] <;> rfl

theorem tick_exact (h : 4 ≤ Fintype.card I) (g : FeedbackGate I p) :
    (tick h g).Exact (forwardMatrix g.perm) := by
  cases g with
  | shift t a =>
    apply addressed_exact _ rfl _ (lt_of_lt_of_le
      (show Fintype.card Unit < 4 by decide) h) _ _ (shift_matrix _)
    intro x
    refine Prod.ext ?_ ?_
    swap
    · apply untouched
      exact ⟨(), rfl⟩
    change Function.update x t (x t + a) t = x t + a
    rw [Function.update_self]
  | sum c t d =>
    apply addressed_exact _ rfl _ (lt_of_lt_of_le
      (show Fintype.card (Option Unit) < 4 by decide) h) _ _ sum_matrix
    intro x
    refine Prod.ext ?_ ?_
    swap
    · apply untouched
      exact ⟨some (), rfl⟩
    let y := Function.update x t (x t + x c)
    change (y c, y t) = (x c, x t + x c)
    simp [y, d]
  | multiplyAdd l r t u v w =>
    apply addressed_exact _ rfl _ (lt_of_lt_of_le
      (show Fintype.card (Option Unit ⊕ Unit) < 4 by decide) h) _ _ multiply_matrix
    intro x
    refine Prod.ext ?_ ?_
    swap
    · apply untouched
      exact ⟨Sum.inr (), rfl⟩
    let y := Function.update x t (x t + x l * x r)
    change ((y l, y r), y t) = ((x l, x r), x t + x l * x r)
    simp [y, v, w]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
