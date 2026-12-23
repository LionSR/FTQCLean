/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.ScriptBook

/-!
# Joining equal-duration banks and protected bodies

The common duration is paid in primitive ticks. A body receives
the same budget as the second pass, so a single bad column is
never treated as two independent boundary failures.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

structure BankPlan (G : Alphabet Q) (c : Coding Q S) (A : Ports) (t : ℕ) where
  net : Draft G S A A
  timed : net.Timed
  ticks : net.ticks = t
  repairs : RepairBank c net

structure TimedPart (G : Alphabet Q) (c : Coding Q S) (U : Space Q B A) (w : ℕ) where
  net : Draft G S A B
  timed : net.Timed
  ticks : net.ticks = w
  checks : Checks c U net

variable {c : Coding Q S} {t w : ℕ}

namespace BankPlan

def join (x : BankPlan G c A t) (y : BankPlan G c B t) : BankPlan G c (side A B) t where
  net := joinBank x.net y.net
  timed := ⟨x.timed, y.timed, x.ticks.trans y.ticks.symm⟩
  ticks := by
    change max x.net.ticks y.net.ticks = t
    rw [x.ticks, y.ticks, max_self]
  repairs := RepairBank.join x.repairs y.repairs

def route (i : B ≃ A) (x : BankPlan G c A t) : BankPlan G c B t where
  net := routeBank i x.net
  timed := x.timed
  ticks := x.ticks
  repairs := RepairBank.route i x.repairs

def guard (x : BankPlan G c A t) (hc : SiteCode c 1)
    (U : Space Q B A) (v : Draft G S A B) (ht : v.Timed) (hw : v.ticks = w)
    (h : LaneBody c U v) : TimedPart G c U (t + (t + w)) where
  net := x.net.thenDo (x.net.thenDo v)
  timed := ⟨x.timed, x.timed, ht⟩
  ticks := by rw [Net.ticks, Net.ticks, x.ticks, hw]
  checks := LaneBody.protect h hc x.repairs

end BankPlan

namespace TimedPart

def fresh (ha : IsEmpty A) (U : Space Q B A) (v : Draft G S A B)
    (ht : v.Timed) (hw : v.ticks = w) (h : LaneBody c U v) :
    TimedPart G c U w := ⟨v, ht, hw, LaneBody.fresh h ha⟩

def collect (r : ∀ g, TimedPart G c (alphabetSpace G g) w) : ScriptBook G S w where
  code g := (r g).net
  timed g := (r g).timed
  ticks g := (r g).ticks

theorem procedures [Fintype G.Symbol] (r : ∀ g, TimedPart G c (alphabetSpace G g) w) :
    Procedures (collect r).book c :=
  ScriptBook.procedures (D := collect r) fun g => (r g).checks

end TimedPart

end

end FTQCLean.AharonovBenOr.LevelReduction
