/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Presentation
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.ReplacementComplete

/-!
# The nine operations of section 5.2 and the charged one-site idle

The two width-changing operations are distinct locations. The
controlled phase on a pair has sign minus one at 11, while the
one-wire phase sends the amplitude at 1 to i times itself.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity
open ClosedSubgroupTangent

local notation "U₁" => Matrix.unitaryGroup Bool ℂ
local notation "U₂" => Matrix.unitaryGroup (Bool × Bool) ℂ
local notation "U₃" => Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ

open LevelReduction

inductive Unary
  | wait
  | bitFlip
  | phase
  | hadamard
  deriving Fintype, DecidableEq

inductive Binary
  | cnot
  | swap
  | controlledPhase
  deriving Fintype, DecidableEq

def cnot : Equiv.Perm Pair where
  toFun x := (x.1, x.1 ^^ x.2)
  invFun x := (x.1, x.1 ^^ x.2)
  left_inv := by rintro ⟨x, y⟩; cases x <;> cases y <;> rfl
  right_inv := by rintro ⟨x, y⟩; cases x <;> cases y <;> rfl

def unary : Unary → U₁
  | .wait => 1
  | .bitFlip => permutation flip
  | .phase => phase
  | .hadamard => had

def binary : Binary → U₂
  | .cnot => permutation cnot
  | .swap => permutation (Equiv.prodComm Bool Bool)
  | .controlledPhase => axis (true, true) (-1) (by simp)

inductive Gate
  | single (g : Unary)
  | pair (g : Binary)
  | toffoli
  | blank
  | discard
  deriving Fintype, DecidableEq

namespace Gate

def input : Gate → Ports
  | .single _ => cell.ports
  | .pair _ => duo.ports
  | .toffoli => triple.ports
  | .blank => start
  | .discard => one

def output : Gate → Ports
  | .single _ => cell.ports
  | .pair _ => duo.ports
  | .toffoli => triple.ports
  | .blank => one
  | .discard => start

def step {X : Type} [Fintype X] [DecidableEq X] (L : Layout bit X)
    (u : Matrix.unitaryGroup X ℂ) : Device bit L.ports L.ports :=
  KrausFamily.single (relabel L.unpack u).val

theorem step_tp {X : Type} [Fintype X] [DecidableEq X] (L : Layout bit X)
    (u : Matrix.unitaryGroup X ℂ) : (step L u).IsTP := by
  rw [step, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  exact conjTranspose_mul_self' (relabel L.unpack u).property

def action : (g : Gate) → Device bit g.input g.output
  | .single g => step cell (unary g)
  | .pair g => step duo (binary g)
  | .toffoli => step triple (permutation CSSGates.toffoli)
  | .blank => KrausFamily.single (loadWord (A := one) (Q := bit) (fun _ => false))
  | .discard => traceWord bit one

theorem tp : ∀ g : Gate, g.action.IsTP
  | .single g => step_tp cell (unary g)
  | .pair g => step_tp duo (binary g)
  | .toffoli => step_tp triple (permutation CSSGates.toffoli)
  | .blank => loadWord_tp (A := one) (Q := bit) (fun _ => false)
  | .discard => traceWord_tp bit one

end Gate

def alphabet : Alphabet bit :=
  ⟨Gate, Gate.input, Gate.output, Gate.action, Gate.tp⟩

theorem bounded : alphabet.Bounded 3 := by
  intro g
  change Gate at g
  cases g <;> simp only [alphabet, Gate.input, Gate.output] <;> decide

end

end FTQCLean.AharonovBenOr.CSSGates
