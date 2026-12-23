/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialThreshold

/-!
# Regression tests for recursive level reduction and native boundaries
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open PhysicalClock

variable {S : Ports} {G : Alphabet Q} {m k r : ℕ} {J L : Type}
    {P : Book G S m} {c : Coding Q S}

example (h : P.LocalRule c.cut k) (u : Net G J A B) (a : J → Labels m r)
    (d : Hardware G (sites m r J)) (i : (P.decoded c r u a d).Index) :
    (P.decoded c r u a d).op i ∈ u.path (fun x => Labels.bad k (a x)) :=
  h.decoded_mem r u a d i

example [Fintype J] [DecidableEq J] [DecidableEq L]
    (wire : J × Address m r → Option L) (F : Finset L)
    (x y : sites m r J) (hw : wire (address m r J x) = wire (address m r J y)) :
    flatten m r (marks (pull wire F)) x = flatten m r (marks (pull wire F)) y := by
  rw [Bool.eq_iff_iff, physical_hit, physical_hit, hw]

example (h : P.LocalRule c.cut k) (u : Net G J start B) (hu : u.Simple)
    (a : J → Labels m r) (d : Hardware G (sites m r J))
    (ha : ∀ j, Labels.Sparse k (a j)) :
    P.output c r u id a d = u.expected id :=
  h.output_eq u hu id a d ha

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame
open TwoBlockSumBoundary.PolynomialFrame.Thirteen

attribute [local instance] Thirteen.prime

local notation "Q₁₇" => fieldPorts 17
local notation "Block₁₃" => words (positionsOf (Fin 13)) Q₁₇

example (x : Fin 13 → ZMod 17) :
    (frame.polynomialCoding positive (by rw [Thirteen.single]; decide)).report x =
      polynomialReadLabel coordinate 4 x := rfl

example (U : Space Q₁₇ one one) :
    (1 : Act Block₁₃ one one) ∉ frame.nativeBoundary.through (Clean one) (Clean one) U :=
  frame.raw_delay_excluded positive U

open RecoveryFaultSets

example [DecidableEq L] (e : frame.GuardClock (withTurns waits) ↪ L)
    (F : Finset L) (h : (hits e F).card ≤ 1) :
    grouping (frame.nativeResponse positive e F) ≤ frame.sumContract :=
  frame.native_local_rule positive e F (by rw [Thirteen.single]; decide) h

end

end FTQCLean.AharonovBenOr.LevelReduction
