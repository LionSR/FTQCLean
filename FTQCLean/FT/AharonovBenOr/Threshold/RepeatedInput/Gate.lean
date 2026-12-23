/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerMenu
import FTQCLean.FT.AharonovBenOr.Network.Channel.Align

/-!
# Classical input conversion at the first occupied transition

A choice of a function on each external port is part of the
symbol. Only the first gate touching the input applies it. A vacant
choice leaves the gate unchanged, including on superpositions.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace InputMap

abbrev Plan (Q A : Ports) := Option (A → Q → Q)

def value (v : Plan Q A) (x : Wire A Q) : Wire A Q :=
  match v with
  | none => x
  | some p => fun i => p i (x i)

def along (v : Plan Q A) (f : B → A) : Plan Q B := v.map (· ∘ f)

theorem restrict (v : Plan Q A) (f : B → A) (x : Wire A Q) :
    value (along v f) (x ∘ f) = value v x ∘ f := by
  cases v <;> rfl

def recode (p : A → Q → Q) : Device Q A A where
  Index := Wire A Q
  op x := Matrix.single (value (some p) x) x 1

theorem recode_tp (p : A → Q → Q) : (recode p).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  ext i j
  change (∑ x : Wire A Q, ((recode p).op x)ᴴ * (recode p).op x) i j = _
  simp [Matrix.sum_apply, recode, Matrix.single_apply,
    Matrix.one_apply, ite_and, eq_comm]

theorem recode_pull (p : A → Q → Q) (X : Act Q A A) (x : Wire A Q) :
    (recode p).adjoint.map X x x = X (value (some p) x) (value (some p) x) := by
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  change (∑ y : Wire A Q,
    (((recode p).op y)ᴴ * X * (((recode p).op y)ᴴ)ᴴ) x x) = _
  simp [Matrix.mul_apply, recode, Matrix.single_apply, ite_and]

def first (U : Device Q A B) : Plan Q A → Device Q A B
  | none => U
  | some p => U.comp (recode p)

theorem first_tp {U : Device Q A B} (h : U.IsTP) (v : Plan Q A) : (first U v).IsTP := by
  cases v with
  | none => exact h
  | some p => exact h.comp (recode_tp p)

theorem first_pull (U : Device Q A B) (v : Plan Q A) (X : Act Q B B) (x : Wire A Q) :
    (first U v).adjoint.map X x x = U.adjoint.map X (value v x) (value v x) := by
  cases v with
  | none => rfl
  | some p =>
    rw [first, pull_comp, recode_pull]

def alphabet (G : Alphabet Q) : Alphabet Q where
  Symbol := Σ g : G.Symbol, Plan Q (G.input g)
  input g := G.input g.1
  output g := G.output g.1
  gate g := first (G.gate g.1) g.2
  complete g := first_tp (G.complete _) g.2

theorem bounded (h : G.Bounded b) : (alphabet G).Bounded b := fun g => h g.1

end InputMap

end

end FTQCLean.AharonovBenOr.LevelReduction
