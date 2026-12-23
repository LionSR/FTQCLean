/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.ComputableLibrary
import FTQCLean.FT.AharonovBenOr.Computation.Code.Source

/-!
# Effective source descriptions for a computation code and its occupied waits
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open FinitePrecision

theorem finite_clock [Finite G.Symbol] : Finite G.clocked.Symbol :=
  inferInstanceAs (Finite (Option G.Symbol))

theorem PolySource.clocked (h : PolySource G) : PolySource G.clocked := by
  intro g
  rcases g with _ | g
  · exact ⟨show 0 < arity one one by decide, fun _ => (Algebraic.one _).polynomial⟩
  exact h g

theorem finite_letters [Finite G.Symbol] (w : ℕ) : Finite (G.letters w).Symbol := by
  let f : (G.letters w).Symbol → G.Symbol := fun g => g.val
  exact Finite.of_injective f fun _ _ he => Subtype.ext he

theorem writable_letters (w : ℕ)
    (h : ∀ g : (G.letters w).Symbol, Program.PolyKraus (G.gate g.val)) :
    PolySource (G.letters w).clocked := by
  apply PolySource.clocked
  exact fun g => ⟨(G.letters_bounded w (some g)).1, h g⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
