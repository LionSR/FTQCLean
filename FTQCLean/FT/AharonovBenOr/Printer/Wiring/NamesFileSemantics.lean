/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.NamesKraus
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Parser

/-!
# The bit file determines the ideal channel even across hidden port types
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def Conforms (u : Net G J A B) (v : Net G I C D) :=
  ∃ (i : A ≃ C) (o : B ≃ D), Aligned i ∧ Aligned o ∧ Relates u.ideal v.ideal i o

theorem conforms {u : Net G J A B} {v : Net G I C D}
    (h : ordered u = ordered v) : Conforms u v := by
  induction u generalizing C D with
  | gate j g =>
    cases v <;> simp only [ordered, reduceCtorEq, Tree.gate.injEq] at h
    subst g
    exact ⟨_, _, .refl _, .refl _, Relates.refl _⟩
  | thenDo u u' hu hv =>
    cases v <;> simp only [ordered, reduceCtorEq, Tree.thenDo.injEq] at h
    obtain ⟨i, j, hi, hj, hk⟩ := hu h.1
    obtain ⟨j', o, hj', ho, hl⟩ := hv h.2
    obtain rfl := hj.unique hj'
    refine ⟨_, _, hi, ho, ?_⟩
    rw [Net.ideal, Net.ideal, Net.run, Net.run]
    exact hk.seq hl
  | both u u' hu hv =>
    cases v <;> simp only [ordered, reduceCtorEq, Tree.both.injEq] at h
    obtain ⟨i, j, hi, hj, hk⟩ := hu h.1
    obtain ⟨a, b, ha, hb, hl⟩ := hv h.2.1
    refine ⟨_, _, hi.sum ha h.2.2.1, hj.sum hb h.2.2.2, ?_⟩
    rw [Net.ideal, Net.ideal, Net.run, Net.run]
    exact hk.par hl
  | wires u a b hu =>
    cases v <;> simp only [ordered, reduceCtorEq, Tree.wires.injEq] at h
    obtain ⟨i, j, hi, hj, hk⟩ := hu h.1
    refine ⟨_, _, hi.wires h.2.1, hj.wires h.2.2, ?_⟩
    rw [Net.ideal, Net.ideal, Net.run, Net.run]
    exact hk.wires _ _ _ _

theorem same_ideal {u : Net G J A B} {v : Net G I A B}
    {a : G.Symbol → Bits} (ha : Function.Injective (file a))
    (h : file a (encode u) = file a (encode v)) : u.ideal.map = v.ideal.map := by
  have he := congrArg (fun t => List.foldl push [] t) (ha h)
  simp only [parse, List.cons.injEq, and_true] at he
  obtain ⟨i, j, hi, hj, hk⟩ := conforms he
  rw [hi.unique (.refl _), hj.unique (.refl _)] at hk
  exact hk.equal

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
