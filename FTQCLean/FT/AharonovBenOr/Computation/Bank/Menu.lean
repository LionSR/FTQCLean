/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Density

/-!
# Two constant-arity source symbols for the candidate bank
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

def initial (Q : Ports) (_ : Wire start Q) : Wire Q Q := id

def sample (x : Q) (w : Wire Q Q) : Wire one Q := fun _ => w x

def symbols (G : Alphabet Q) (x : Q) : Alphabet Q where
  Symbol := G.Symbol ⊕ Bool
  input
    | .inl g => G.input g
    | .inr false => start
    | .inr true => Q
  output
    | .inl g => G.output g
    | .inr false => Q
    | .inr true => one
  gate
    | .inl g => G.gate g
    | .inr false => (compute (initial Q)).channel
    | .inr true => (compute (sample x)).channel
  complete
    | .inl g => G.complete g
    | .inr false => (compute (initial Q)).tp
    | .inr true => (compute (sample x)).tp

theorem bounded (x : Q) (hg : G.Bounded k) :
    (symbols G x).Bounded (max k (Fintype.card Q)) := by
  let _ : Nonempty Q := ⟨x⟩
  have ha : 1 ≤ Fintype.card Q := Fintype.card_pos
  rintro (g | (_ | _))
  · exact ⟨(hg g).1, (hg g).2.trans (le_max_left _ _)⟩
  · have hs : Fintype.card start = 0 := by decide
    change 0 < max (Fintype.card start) (Fintype.card Q) ∧
      max (Fintype.card start) (Fintype.card Q) ≤ _
    omega
  have ho : Fintype.card one = 1 := by decide
  change 0 < max (Fintype.card Q) (Fintype.card one) ∧
    max (Fintype.card Q) (Fintype.card one) ≤ _
  omega

def initGate (G : Alphabet Q) (x : Q) : Net (symbols G x) Unit start Q :=
  Net.gate (G := symbols G x) () (Sum.inr false)

def readGate (G : Alphabet Q) (x : Q) : Net (symbols G x) Unit Q one :=
  Net.gate (G := symbols G x) () (Sum.inr true)

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
