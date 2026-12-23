/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.File
import FTQCLean.FT.AharonovBenOr.Printer.File.Panel

/-!
# Digit-addressed hardware operations at the first recursive panel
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

def fetchDigit (j : X) (i : grid S Y) (v : T) := g.embed (a.embed v j) i.2

def firstFile (j : X) :=
  specify ((g.expand L.body).primeInputs (some (fetchDigit (S := S) g a j)))
    ((natural_order S).blocks Y) ((natural_order S).blocks Y)

def copyPlan (S : Ports) (r : ℕ) (f : A → X) : Plan T (grid (region S r A) Y) :=
  some (fun i v => g.embed (a.embed v (f (original S r i.1))) i.2)

variable [Nonempty A] [Nonempty X] {z : A → ℕ} {f : A → X} {b k : ℕ}

theorem first_read (e : A ↪ J) (ht : Z.Fits t w)
    (hz : Numbering (A := A) z) (hf : Tags X z f b k) :
    RawRead g Z (L.panel e).net
      (some (fun i v => g.embed (a.embed v (f i.1.1)) i.2))
      (blocksOf S z) (blocksOf S z) (registerFile (firstFile g a L) b k) := by
  have h := Tiling.panel L.body (fun i => Prod.mk (e i))
  have hr := ((digits g G).tiles h).choices Z (fetchDigit (S := S) g a)
    ((natural_order S).blocks Y) ht hz hf
  obtain ⟨p, hp, he⟩ := hr
  erw [product_blocks (C := grid A S) (X := A) (A := S) Y z (position S) id] at he
  refine ⟨p, ?_, he⟩
  rw [expand_register]
  exact hp

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
