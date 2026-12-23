/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Extension
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerLibrary
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Turns

/-!
# The target hardware of Section 9

The only unitary operations are letters of the given set and a paid
one-site wait. Preparing a blank and discarding a site are separate
locations, as required on page 1273.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {I J O X Y Z : Type}

open PolynomialDensity

namespace Target

structure SetUp (Q : Ports) where
  blank : Q
  arity : Ports
  letters : Set (Matrix.unitaryGroup (Wire arity Q) ℂ)

structure SetUp.Valid (T : SetUp Q) : Prop where
  alphabet_size : Nontrivial Q
  fan_in : Nontrivial T.arity
  universal : Universal T.letters

inductive Instruction (T : SetUp Q)
  | apply (u : T.letters)
  | wait
  | fresh
  | discard

namespace Instruction

variable {T : SetUp Q}

def input : Instruction T → Ports
  | .apply _ => T.arity
  | .wait => one
  | .fresh => start
  | .discard => one

def output : Instruction T → Ports
  | .apply _ => T.arity
  | .wait => one
  | .fresh => one
  | .discard => start

def operation : (g : Instruction T) → Device Q g.input g.output
  | .apply u => KrausFamily.single u.val.val
  | .wait => KrausFamily.single (1 : Act Q one one)
  | .fresh => KrausFamily.single (loadWord (A := one) (Q := Q) (fun _ => T.blank))
  | .discard => traceWord Q one

theorem tp : ∀ g : Instruction T, g.operation.IsTP
  | .apply u => by
    change (KrausFamily.single u.val.val).IsTP
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    exact ClosedSubgroupTangent.conjTranspose_mul_self' u.val.property
  | .wait => by
    change (KrausFamily.single (1 : Act Q one one)).IsTP
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    simp
  | .fresh => loadWord_tp (A := one) (Q := Q) (fun _ => T.blank)
  | .discard => traceWord_tp Q one

end Instruction

def alphabet (T : SetUp Q) : Alphabet Q :=
  ⟨Instruction T, Instruction.input, Instruction.output, Instruction.operation, Instruction.tp⟩

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
