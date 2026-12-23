/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Request.Emission
import FTQCLean.FT.AharonovBenOr.Printer.Request.Cubic
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Program
import FTQCLean.FT.AharonovBenOr.Printer.File.Machine

/-!
# One common polynomial for the output and three physical programs
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace Concise

/-- The measured source length and the bit length of the physical
file include every permutation. The three time bounds are added. -/
def spent (M : Printer G K) (P R : Processor) (p : Request G.Symbol)
    (l : List (Token K.Symbol)) :=
  let n := (input M.read p).length
  n + (file M.write l).length + M.cost.eval n + P.cost.eval n + R.cost.eval n

theorem running_time [Finite G.Symbol] (M : Printer G K) (P R : Processor)
    (hg : G.Bounded w) :
    ∃ b : Polynomial ℕ, ∀ (J : Type) (A B : Ports) (u : Net G J A B) (k : ℕ)
      (l : List (Token K.Symbol)), M.Halts (query (compact u) k) l →
      spent M P R (query (compact u) k) l ≤ b.eval (u.events.length + k) := by
  obtain ⟨p, hp⟩ := compact_length M.read hg
  let z := Polynomial.X + (Polynomial.X + M.cost * Polynomial.C (speed M.program))
    + M.cost + P.cost + R.cost
  refine ⟨z.comp p, ?_⟩
  intro J A B u k l h
  have he := emits M.program h.2
  rw [Polynomial.eval_comp]
  apply le_trans _ (monotone_eval z (hp J A B u k))
  simp only [spent, z, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

theorem raise {M : FinitePrecision.BitTime.Block} {x y : Bits} (h : n ≤ m)
    (g : Nonempty (TM2OutputsInTime M.bundle x (some y) n)) :
    Nonempty (TM2OutputsInTime M.bundle x (some y) m) := by
  obtain ⟨c⟩ := g
  exact ⟨⟨c.toEvalsTo, c.steps_le_m.trans h⟩⟩

def RunsIn (P : Processor) (a : E → Bits) (p : Request E) (x y : List T) (n : ℕ) :=
  Nonempty (TM2OutputsInTime P.program.bundle (wordInput T a (p, x))
    (some (lists (letterCode T) y)) n)

theorem enlarge {P : Processor} {a : E → Bits} {p : Request E} {x y : List T}
    (h : P.applies (T := T) a p x y) (hn : P.cost.eval (input a p).length ≤ n) :
    RunsIn (T := T) P a p x y n := raise (M := P.program) hn h

theorem runs_unique {P : Processor} {a : E → Bits} {p : Request E} {x y z : List T}
    (h : RunsIn (T := T) P a p x y n) (g : RunsIn (T := T) P a p x z m) : y = z := by
  obtain ⟨hy⟩ := h
  obtain ⟨hz⟩ := g
  have he := terminal_unique (y := haltList P.program.bundle (lists (letterCode T) y))
    (z := haltList P.program.bundle (lists (letterCode T) z)) hy.toEvalsTo hz.toEvalsTo rfl rfl
  exact lists_inj (symbol_inj _) (congrArg (fun d : P.program.bundle.Cfg => d.stk Lane.main) he)

end Concise

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
