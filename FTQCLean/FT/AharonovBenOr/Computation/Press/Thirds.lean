/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.OpenGrowth
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Headline

/-!
# Polynomial stack computation of a bijective ternary predecessor
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

theorem thirds_fast : Fast unary (both unary unary) fun j => (j / 3, j % 3) := by
  let c (_ : ℕ) (i : ℕ) := (i / 3, i % 3)
  let f (p : ℕ × ℕ) :=
    if decide (p.2 = 2) then (p.1 + 1, 0) else (p.1, p.2 + 1)
  let e := both unary unary
  have hf : Fast e e f := (Fast₂.eq.comp Fast.snd (Fast.const 2)).cond
    ((Fast.succ.comp Fast.fst).pair (Fast.const 0)) (Fast.fst.pair (Fast.succ.comp Fast.snd))
  have he (x i : ℕ) (_ : i < x) : f (c x i) = c x (i + 1) := by
    simp only [c, f, decide_eq_true_eq]
    split <;> apply Prod.ext <;> dsimp only <;> omega
  have hz : Fast unary e fun x => c x 0 := Fast.const (0, 0)
  have hh (x i : ℕ) (hi : i ≤ x) : (e (c x i)).length ≤ 3 * length unary x + 1 := by
    simp only [e, c, both, pair_length, unary_length, length]
    omega
  exact Fast.iterate (s := c) (Fast.identity unary) hz hf he (Bound.affine _ _ _) hh

def prior (n : ℕ) := (n - 1) / 3

def digit (n : ℕ) : Fin 3 := ⟨(n - 1) % 3, by omega⟩

theorem prior_fast : Fast unary unary prior :=
  Fast.fst.comp (thirds_fast.comp Fast.pred)

theorem prior_small (n i : ℕ) : prior^[i] n ≤ n - i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', prior]
    omega

theorem prior_many : Fast₂ unary unary unary fun n i => prior^[i] n := by
  have h : Fast (both unary unary) unary Prod.fst := Fast.fst
  refine Fast.iterate (s := fun p i => prior^[i] p.1) Fast.snd h prior_fast
    (fun _ _ _ => (Function.iterate_succ_apply' ..).symm) h.size ?_
  intro p i _
  simp only [unary_length]
  exact (prior_small p.1 i).trans (Nat.sub_le _ _)

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
