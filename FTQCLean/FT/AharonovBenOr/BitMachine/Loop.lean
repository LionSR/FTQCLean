/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Branch

/-!
# Bounded runs of a finite loop and single-symbol instructions
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

namespace Block

def loop (i : Lane) (p : Option Bool → Bool) (B : Block) : Block where
  Lab := Option B.Lab
  entry := none
  code f z
    | none => test i p (f (some B.entry)) z
    | some b => B.code (f ∘ some) (f none) b

def push (i : Lane) (b : Bool) : Block where
  Lab := Unit
  entry := ()
  code _ z _ := .push i (fun _ => b) (.goto (fun _ => z))

def pop (i : Lane) : Block where
  Lab := Unit
  entry := ()
  code _ z _ := .pop i (fun _ _ => false) (.goto (fun _ => z))

end Block

variable {B : Block} {s u v : Store} {i : Lane} {p : Option Bool → Bool}

theorem Runs.stop (hp : p (s i).head? = false) : Runs (Block.loop i p B) s s 1 := by
  intro L M f z he
  apply Reaches.once
  change TM2.step M (atLabel (f none) s) = _
  simp only [atLabel, TM2.step, he none]
  simp [Block.loop, Block.test, hp]

theorem Runs.more (hp : p (s i).head? = true) (h : Runs B s u n)
    (g : Runs (Block.loop i p B) u v m) :
    Runs (Block.loop i p B) s v (1 + (n + m)) := by
  intro L M f z he
  refine Reaches.then (Reaches.once ?_) ((h M (fun i => f (some i)) (f none)
    (fun j => he (some j))).then (g M f z he))
  change TM2.step M (atLabel (f none) s) = _
  simp only [atLabel, TM2.step, he none]
  simp [Block.loop, Block.test, hp]

theorem Runs.push (s : Store) (i : Lane) (b : Bool) :
    Runs (Block.push i b) s (Function.update s i (b :: s i)) 1 := by
  intro L M f z he
  apply Reaches.once
  change TM2.step M (atLabel (f ()) s) = _
  simp only [atLabel, TM2.step, he ()]
  rfl

theorem Runs.pop (s : Store) (i : Lane) :
    Runs (Block.pop i) s (Function.update s i (s i).tail) 1 := by
  intro L M f z he
  apply Reaches.once
  change TM2.step M (atLabel (f ()) s) = _
  simp only [atLabel, TM2.step, he ()]
  rfl

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
