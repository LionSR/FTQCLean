/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Majority
import FTQCLean.FT.AharonovBenOr.Network.Induction.UniformLine
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerMenu

/-!
# Charging a measured copy and a five-input majority as separate locations
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

abbrev Cell := Ports.of (Fin 5)

inductive Op
  | copy
  | vote
  | rest
  deriving Fintype, DecidableEq

namespace Op

def take : Op → Ports
  | .vote => Cell
  | _ => one

def give : Op → Ports
  | .copy => Cell
  | _ => one

def value (x : Q) : (g : Op) → Wire g.take Q → Wire g.give Q
  | .copy, b => fun _ => b ()
  | .vote, b => fun _ => Reader.voteRow Cell x b
  | .rest, b => b

theorem bounded (g : Op) : 0 < arity g.take g.give ∧ arity g.take g.give ≤ 5 := by
  cases g <;> decide

end Op

def alphabet (x : Q) : Alphabet Q where
  Symbol := Op
  input := Op.take
  output := Op.give
  gate g := (SupportedChannel.compute (Op.value x g)).channel
  complete g := (SupportedChannel.compute (Op.value x g)).tp

theorem bounded (x : Q) : (alphabet x).Bounded 5 := Op.bounded

/-- Enough coordinates are certified, irrespective of the state on the
other coordinates. A guarantee is a sufficient condition for carrying
the specified classical value. False means no assertion at that pin. -/
def Except (n : ℕ) (p : Cell → Prop) :=
  ∃ e : Finset Cell, e.card ≤ n ∧ ∀ i ∉ e, p i

theorem Except.weaken {p q : Cell → Prop} (hp : Except n p) (h : ∀ i, p i → q i)
    (hn : n ≤ m) : Except m q := by
  obtain ⟨e, he, hx⟩ := hp
  exact ⟨e, he.trans hn, fun i hi => h i (hx i hi)⟩

def Op.need : (g : Op) → (g.take → Prop) → Prop
  | .copy, p => p ()
  | .vote, p => Except 2 p
  | .rest, p => p ()

def Carries (a : Q) (p : A → Prop) (b : Wire A Q) := ∀ i, p i → b i = a

theorem Op.correct (x : Q) (g : Op) {p : g.take → Prop} {b : Wire g.take Q}
    (hb : Carries a p b) (hp : g.need p) (i : g.give) : g.value x b i = a := by
  cases g with
  | copy => exact hb () hp
  | rest => exact hb i hp
  | vote =>
    obtain ⟨s, hs, h⟩ := hp
    exact Reader.voted_row (S := Cell) x a b s (by
      have : Fintype.card Cell = 5 := by decide
      omega) fun j hj => hb j (h j hj)

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
