/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PrinterDictionary
import FTQCLean.FT.AharonovBenOr.PrinterChecked

/-!
# The physical Turing machine and the dictionary are fixed before the circuit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

structure Printer (G : Alphabet Q) (K : Alphabet T) where
  read : G.Symbol → Bits
  write : K.Symbol → Bits
  menu : Set K.Symbol
  program : FinitePrecision.BitTime.Block
  cost : Polynomial ℕ
  request_unique : Function.Injective (input read)
  finite : menu.Finite
  unique : Set.InjOn (file write) {l | OnMenu menu l}

def Printer.Halts (M : Printer G K) (p : Request G.Symbol) (l : List (Token K.Symbol)) :=
  OnMenu M.menu l ∧
    Nonempty (TM2OutputsInTime M.program.bundle (input M.read p)
      (some (file M.write l)) (M.cost.eval (input M.read p).length))

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d)
    (P : Book K S m) (D L' : Reader K S m)
    (Z : Implementation (g.gates K) W t)


theorem hardware_machine [Finite G.Symbol] [Finite K.Symbol] (c : ℕ) :
    ∃ M : Printer G W,
      ∀ p, M.Halts p (printHardware a g R P D L' Z c p) := by
  let := Fintype.ofFinite G.Symbol
  let e := Fintype.equivFin G.Symbol
  let : Finite (g.gates K).Symbol := inferInstanceAs (Finite K.Symbol)
  obtain ⟨S', hs, hv⟩ := finite_menu (bodyFile Z)
  obtain ⟨b, hb⟩ := dictionary hs
  have h := hardware_fast a g R P D L' Z e c b
  obtain ⟨M, q, hq⟩ := h.budget (Bound.same _)
  exact ⟨⟨symbol e, b, S', M, q, input_inj (symbol_inj e), hs, restricted_file hb⟩,
    fun p => ⟨hv 1 _, hq p⟩⟩

open StateTransition

theorem terminal_unique {f : E → Option E} {x y z : E}
    (h : EvalsTo f x (some y)) (g : EvalsTo f x (some z))
    (hy : f y = none) (hz : f z = none) : y = z := by
  let step (a : Option E) := a.bind f
  have aux (a b : E) (p : EvalsTo f x (some a)) (q : EvalsTo f x (some b))
      (ha : f a = none) (hle : p.steps ≤ q.steps) : a = b := by
    have hp : step^[p.steps] (some x) = some a := p.evals_in_steps
    have hq : step^[q.steps] (some x) = some b := q.evals_in_steps
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hp] at hq
    generalize q.steps - p.steps = i at hq
    cases i with
    | zero => exact Option.some.inj hq
    | succ i =>
      have hn (j : ℕ) : step^[j] none = none := by
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
      have hs : step (some a) = none := ha
      rw [Function.iterate_succ_apply, hs, hn] at hq
      cases hq
  rcases le_total h.steps g.steps with hl | hl
  · exact aux y z h g hy hl
  exact (aux z y g h hz hl).symm

theorem Printer.Halts.canonical {M : Printer G K} {p : Request G.Symbol}
    {l l' : List (Token K.Symbol)} (h : M.Halts p l) (h' : M.Halts p l') : l = l' := by
  obtain ⟨hl, ⟨a⟩⟩ := h
  obtain ⟨hr, ⟨b⟩⟩ := h'
  have he := terminal_unique (y := haltList M.program.bundle (file M.write l))
    (z := haltList M.program.bundle (file M.write l')) a.toEvalsTo b.toEvalsTo rfl rfl
  exact M.unique hl hr (congrArg (fun c : M.program.bundle.Cfg => c.stk Lane.main) he)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
