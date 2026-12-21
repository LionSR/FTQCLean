/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitBlocks

/-!
# Composition and branching on the top symbol of a stack
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

namespace Block

def seq (A B : Block) : Block where
  Lab := A.Lab ⊕ B.Lab
  entry := .inl A.entry
  code f z :=
    Sum.elim (A.code (f ∘ .inl) (f (.inr B.entry))) (B.code (f ∘ .inr) z)

def test {L : Type} (i : Lane) (p : Option Bool → Bool) (j k : L) : Statement L :=
  .peek i (fun _ b => p b) (.branch id (.load (fun _ => false) (.goto (fun _ => j)))
    (.load (fun _ => false) (.goto (fun _ => k))))

def branch (i : Lane) (p : Option Bool → Bool) (A B : Block) : Block where
  Lab := Option (A.Lab ⊕ B.Lab)
  entry := none
  code f z
    | none => test i p (f (some (.inl A.entry))) (f (some (.inr B.entry)))
    | some (.inl a) => A.code (fun j => f (some (.inl j))) z a
    | some (.inr b) => B.code (fun j => f (some (.inr j))) z b

end Block

variable {A B : Block} {s u v : Store} {i : Lane} {p : Option Bool → Bool}

theorem Runs.seq (h : Runs A s u n) (k : Runs B u v m) :
    Runs (A.seq B) s v (n + m) := by
  intro L M f z he
  exact (h M (fun j => f (.inl j)) (f (.inr B.entry)) (fun j => he (.inl j))).then
    (k M (fun j => f (.inr j)) z (fun j => he (.inr j)))

theorem Runs.left (hp : p (s i).head? = true) (h : Runs A s u n) :
    Runs (Block.branch i p A B) s u (1 + n) := by
  intro L M f z he
  refine Reaches.then (Reaches.once ?_) (h M (fun j => f (some (.inl j))) z
    (fun j => he (some (.inl j))))
  change TM2.step M (atLabel (f none) s) = _
  simp only [atLabel, TM2.step, he none]
  simp [Block.branch, Block.test, hp]

theorem Runs.right (hp : p (s i).head? = false) (h : Runs B s u n) :
    Runs (Block.branch i p A B) s u (1 + n) := by
  intro L M f z he
  refine Reaches.then (Reaches.once ?_) (h M (fun j => f (some (.inr j))) z
    (fun j => he (some (.inr j))))
  change TM2.step M (atLabel (f none) s) = _
  simp only [atLabel, TM2.step, he none]
  simp [Block.branch, Block.test, hp]

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
