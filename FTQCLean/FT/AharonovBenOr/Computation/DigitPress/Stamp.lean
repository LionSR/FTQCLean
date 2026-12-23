/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Tape

/-!
# Computing first-layer flags through arbitrary recursive growth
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

/-- The extra bit is purely syntactic. A true flag marks a gate
incident to the external boundary, even under parallel growth. -/
def stamped (G : Alphabet Q) : Alphabet Q where
  Symbol := G.Symbol × Bool
  input g := G.input g.1
  output g := G.output g.1
  gate g := G.gate g.1
  complete g := G.complete g.1

def flag : {A B : Ports} → Net G J A B → Bool → Net (stamped G) J A B
  | _, _, .gate j g, b => .gate (G := stamped G) j (g, b)
  | _, _, .thenDo u v, b => (flag u b).thenDo (flag v false)
  | _, _, .both u v, b => (flag u b).both (flag v b)
  | _, _, .wires u i o, b => (flag u b).wires i o

theorem flag_index (u : Net G J A B) (f : J → I) (b : Bool) :
    flag (u.index f) b = (flag u b).index f := by
  induction u generalizing b <;> simp_all only [Net.index, flag]
  rfl

def marked (P : Book G S m) : Book (stamped G) S m where
  recipe g := flag (P.recipe g.1) g.2

theorem flag_grow (P : Book G S m) (u : Net G J A B) (b : Bool) :
    flag (P.grow u) b = (marked P).grow (flag u b) := by
  induction u generalizing b with
  | gate j g =>
    rw [Book.grow, flag_index]
    rfl
  | thenDo u v hu hv | both u v hu hv =>
    simp only [Book.grow, flag, hu, hv]
  | wires u i o hu => simp only [Book.grow, flag, hu]

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
