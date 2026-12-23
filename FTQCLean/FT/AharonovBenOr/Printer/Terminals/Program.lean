/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Budget
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Contraction

/-!
# Classical terminal programs over arbitrary finite symbol alphabets
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def letterCode (T : Ports) := symbol (Fintype.equivFin T)

def wordInput (T : Ports) (a : E → Bits) := both (input a) (lists (letterCode T))

theorem wordInput_injective (M : Printer G K) (U : Ports) :
    Function.Injective (wordInput U M.read) :=
  both_inj M.request_unique (lists_inj (symbol_inj _))

def Processor.applies (P : Processor) (a : E → Bits) (p : Request E) (x y : List T) :=
  Nonempty (TM2OutputsInTime P.program.bundle (wordInput T a (p, x))
    (some (lists (letterCode T) y)) (P.cost.eval (input a p).length))

theorem Processor.deterministic {P : Processor} {a : E → Bits} {p : Request E} {x y z : List T}
    (h : P.applies (T := T) a p x y) (g : P.applies (T := T) a p x z) : y = z := by
  obtain ⟨hy⟩ := h
  obtain ⟨hz⟩ := g
  have he := terminal_unique (y := haltList P.program.bundle (lists (letterCode T) y))
    (z := haltList P.program.bundle (lists (letterCode T) z)) hy.toEvalsTo hz.toEvalsTo rfl rfl
  exact lists_inj (symbol_inj _) (congrArg (fun d : P.program.bundle.Cfg => d.stk Lane.main) he)

def wordCapacity (T : Ports) (a : E → Bits) (c : ℕ) (p : Request E) :=
  (input a p).length * Fintype.card T * 13 ^ levels c p * 17

theorem word_capacity (T : Ports) (a : E → Bits) (c : ℕ) :
    Bound (FinitePrecision.BitTime.length (input a)) (wordCapacity T a c) :=
  (((Bound.same _).mul (Bound.const _ (Fintype.card T))).mul
    (fixed_exp 13 (height_bound a c))).mul (Bound.const _ 17)

theorem word_processor (T : Ports) (a : E → Bits) (c : ℕ)
    {f : Request E × List T → List T} (h : Fast (wordInput T a) (lists (letterCode T)) f) :
    ∃ P : Processor, ∀ p (s : List T), s.length ≤ wordCapacity T a c p →
      P.applies (T := T) a p s (f (p, s)) := by
  have hd := (Bound.affine (FinitePrecision.BitTime.length (input a)) 2 1).add
    (((word_capacity T a c).mul (Bound.const _ (stride (letterCode T)))).succ)
  obtain ⟨q, hq⟩ := hd
  obtain ⟨_, M, _, ⟨r, hr⟩, hf⟩ := h
  refine ⟨⟨M, r.comp q + 1⟩, ?_⟩
  intro p s hs
  have hk : (wordInput T a (p, s)).length ≤ q.eval (input a p).length := by
    rw [wordInput, both, pair_length]
    apply le_trans _ (hq p)
    exact Nat.add_le_add_left ((list_bound _ _).trans
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ hs))) _
  unfold Processor.applies
  dsimp only
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp]
  exact ((hf (p, s) []).mono ((hr _).trans (monotone_eval r hk))).finish

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
