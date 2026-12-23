/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Loader

/-!
# The final pass prints the input conversions and the actual vote
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open InputMap Entrance

variable (g : Adapter Q (words Y T)) {W : Alphabet T}
    (Z : Implementation (alphabet (g.gates G)) W n)
    (a : Adapter T (words X Q)) (L : Reader G S m)
    (P : Book G S m) (R : Reader G S m)

variable [Nonempty X]

def rawPass (b k : ℕ) (u : Buffer G.Symbol) :=
  registerFile (firstFile g a L) b k ++ laterFile g G (growFile P u.2.1) ++ [serial] ++
    laterFile g G (endFile P R u.1.2 u.2.2) ++ [serial]

variable [Nonempty A] [Nonempty B] {u : Net G J A B} {v : Terminal G J B}
    {x : A → ℕ} {y : B → ℕ} {f : A → X} {l d' : List (Token G.Symbol)} {b k : ℕ}

theorem raw_pass (e : A ↪ J) (ht : Z.Fits t w) (hf : Tags X x f b k)
    (hu : Spells u x y l) (hv : tailFile v y d') :
    RawRead g Z ((v.expand P R).finish (step P L e u))
      (copyPlan g a S 1 f) (blocksOf S x) (blocksOf S y)
      (rawPass g a L P R b k ((Fintype.card A, Fintype.card B), l, d')) := by
  have ha := (first_read g Z a L e ht hu.numbered.1 hf).seq (grow_file P hu)
  have he := hv.more P R hu.numbered.2
  rcases v with ⟨_ | v, e'⟩
  · exact ha.seq (v := (R.panel e').net) he
  exact ha.seq (v := (P.grow v).thenDo (R.panel e').net) he

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
