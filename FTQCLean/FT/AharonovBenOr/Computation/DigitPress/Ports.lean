/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Relay
import FTQCLean.FT.AharonovBenOr.Printer.File.Digits
import FTQCLean.FT.AharonovBenOr.Computation.Press.Menus

/-!
# Applying a digit conversion only at flagged relay inputs
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Selector Stored

variable (G : Alphabet Q) (x : Q) (g : Adapter Q (words E T)) (f : E → T → T)

def plan (A : Ports) (b : Bool) : InputMap.Plan T (grid A E) :=
  if b then some (fun i => f i.2) else none

def letter (j : (stamped (alphabet x)).Symbol) :
    (InputMap.alphabet (g.gates (menu G x))).Symbol :=
  ⟨Sum.inr (some j.1), plan f ((alphabet x).input j.1) j.2⟩

def replaceFlag : {A B : Ports} → Net (stamped (alphabet x)) J A B →
    Net (InputMap.alphabet (g.gates (menu G x))) J (grid A E) (grid B E)
  | _, _, .gate j a => .gate (G := InputMap.alphabet (g.gates (menu G x))) j (letter G x g f a)
  | _, _, .thenDo u v => .thenDo (replaceFlag u) (replaceFlag v)
  | _, _, .both u v =>
    .wires (.both (replaceFlag u) (replaceFlag v)) (splitGrid _ _ E) (splitGrid _ _ E)
  | _, _, .wires u i o => .wires (replaceFlag u) (gridMove E i) (gridMove E o)

def enlarge : Widen (stamped (alphabet x)) (InputMap.alphabet (g.gates (menu G x))) E id where
  net := replaceFlag G x g f
  label i := i
  index u i := by
    induction u <;> simp_all only [Net.index, replaceFlag]
    rfl
  serial _ _ := rfl
  parallel _ _ := rfl
  wires _ _ _ := rfl

def gateFile (j : (stamped (alphabet x)).Symbol) :=
  specify (Net.gate (G := InputMap.alphabet (g.gates (menu G x))) () (letter G x g f j))
    ((natural_order ((stamped (alphabet x)).input j)).blocks E)
    ((natural_order ((stamped (alphabet x)).output j)).blocks E)

def relayFile (t : ℕ) := replace (gateFile G x g f) (Fintype.card E) (tape x t)

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
