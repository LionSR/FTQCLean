/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.NativeLibrary
import FTQCLean.FT.AharonovBenOr.Network.Basis.Canonical

/-!
# A single timed execution and deterministic vote before either noise experiment
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

structure Execution (W : SetUp Q) (S B : Ports) where
  level : ℕ
  names : Ports
  rows : Rows (alphabet W).clocked names (region S level start) (region S level B)
  vote : Wire (region S level B) Q → Wire B Q

namespace Execution

variable (z : Execution W S B)

def blank : Wire (region S z.level start) Q := fun _ => W.blank

structure Simulates (u : Net (alphabet W).clocked J start B)
    (C : Entrance.Budget) (η ε : ℝ) : Prop where
  once : z.rows.net.events.Nodup
  timed : z.rows.net.Timed
  cost : C.Holds u z.rows.net u.space ε
  output : ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    z.rows.Accurate z.blank (f ∘ z.vote) (u.expected f) η (ε / 2) ∧
    z.rows.net.LocalOutput z.blank (f ∘ z.vote) (u.expected f) η (ε / 2)

end Execution

def labelsAt (m r : ℕ) (J : Type) [Fintype J] : Ports :=
  let _ := Fintype.ofEquiv (J × Address m r) (address m r J).symm
  let _ := Classical.typeDecidableEq (sites m r J)
  Ports.of (sites m r J)

def precision (ε : ℝ) : ℝ := min ε 1 / 2 / 2

theorem precision_pos (hε : 0 < ε) : 0 < precision ε := by unfold precision; positivity

theorem signed_level (k b : ℕ) (ε : ℝ) :
    SignedClock.depth k b (min ε 1 / 2) = depth k b (precision ε) := by
  rw [SignedClock.depth, min_eq_left (by linarith [min_le_right ε (1 : ℝ)])]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
