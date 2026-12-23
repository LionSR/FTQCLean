/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Requests

/-!
# Both classical machines are polynomial in the original circuit request
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def terminalCapacity (a : E → Bits) (c : ℕ) (p : Request E) :=
  (input a p).length * (13 ^ levels c p * 5)

theorem capacity_bound (a : E → Bits) (c : ℕ) :
    Bound (FinitePrecision.BitTime.length (input a)) (terminalCapacity a c) :=
  (Bound.same _).mul ((fixed_exp 13 (height_bound a c)).mul (Bound.const _ 5))

structure Processor where
  program : FinitePrecision.BitTime.Block
  cost : Polynomial ℕ

def Processor.Runs (P : Processor) (a : E → Bits) (p : Request E) (x y : Bits) :=
  Nonempty (TM2OutputsInTime P.program.bundle (payload a (p, x))
    (some (lists flag y)) (P.cost.eval (input a p).length))

theorem Processor.unique {P : Processor} {a : E → Bits} {p : Request E} {x y z : Bits}
    (h : P.Runs a p x y) (g : P.Runs a p x z) : y = z := by
  obtain ⟨hy⟩ := h
  obtain ⟨hz⟩ := g
  have he := terminal_unique (y := haltList P.program.bundle (lists flag y))
    (z := haltList P.program.bundle (lists flag z)) hy.toEvalsTo hz.toEvalsTo rfl rfl
  exact lists_inj flag_injective (congrArg (fun d : P.program.bundle.Cfg => d.stk Lane.main) he)

theorem processor (a : E → Bits) (c : ℕ) {f : Request E × Bits → Bits}
    (h : Fast (payload a) (lists flag) f) :
    ∃ P : Processor, ∀ p (s : Bits), s.length ≤ terminalCapacity a c p →
      P.Runs a p s (f (p, s)) := by
  have hd := (Bound.affine (FinitePrecision.BitTime.length (input a)) 2 0).add
    ((Bound.const _ 4).mul (capacity_bound a c))
  obtain ⟨q, hq⟩ := hd.add (Bound.const _ 2)
  obtain ⟨_, M, _, ⟨r, hr⟩, hf⟩ := h
  refine ⟨⟨M, r.comp q + 1⟩, ?_⟩
  intro p s hs
  have hk : (payload a (p, s)).length ≤ q.eval (input a p).length := by
    rw [payload_length]
    apply le_trans _ (hq p)
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 4 hs)) 2
  unfold Processor.Runs
  dsimp only
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp]
  exact ((hf (p, s) []).mono ((hr _).trans (monotone_eval r hk))).finish

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
