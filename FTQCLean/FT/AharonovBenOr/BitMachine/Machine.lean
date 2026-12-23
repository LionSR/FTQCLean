/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Loop

/-!
# Closing a block as a Mathlib finite Turing machine

All four stack alphabets are Bool. The scratch stacks must be
empty on return, and a final halt instruction is charged.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane

def store (x h a b : Bits) : Store
  | main => x
  | keep => h
  | tmp => a
  | aux => b

abbrev Block.bundle (A : Block) : FinTM2 where
  K := Lane
  k₀ := main
  k₁ := main
  Γ _ := Bool
  Λ := Option A.Lab
  main := some A.entry
  σ := Bool
  initialState := false
  m
    | some a => A.code some none a
    | none => .halt

def Block.machine (A : Block) : TM2ComputableAux Bool Bool :=
  ⟨A.bundle, Equiv.refl _, Equiv.refl _⟩

theorem closed_stack (x : Bits) :
    (fun i : Lane => if i = main then x else []) = store x [] [] [] := by
  funext i
  cases i <;> rfl

theorem Runs.finish {A : Block} {x y : Bits}
    (h : Runs A (store x [] [] []) (store y [] [] []) n) :
    Nonempty (TM2OutputsInTime A.bundle x (some y) (n + 1)) := by
  let M : Option A.Lab → Statement (Option A.Lab)
    | some a => A.code some none a
    | none => .halt
  have hr := h M some none (fun _ => rfl)
  have hh : Reaches M (atLabel none (store y [] [] [])) ⟨none, false, store y [] [] []⟩ 1 :=
    Reaches.once rfl
  have hi : initList A.bundle x = atLabel (some A.entry) (store x [] [] []) := by
    rw [← closed_stack]
    rfl
  have he : haltList A.bundle y =
      (⟨none, false, store y [] [] []⟩ : State (Option A.Lab)) := by
    rw [← closed_stack]
    rfl
  unfold TM2OutputsInTime
  rw [Option.map_some, hi, he]
  exact hr.then hh

theorem polynomial_machine {a : α → Bits} {b : β → Bits} {f : α → β}
    (A : Block) (p : ℕ[X])
    (h : ∀ x, Runs A (store (a x) [] [] []) (store (b (f x)) [] [] [])
      (p.eval (a x).length)) : Nonempty (TM2ComputableInPolyTime a b f) := by
  refine ⟨⟨A.machine, p + 1, fun x => Classical.choice ?_⟩⟩
  change Nonempty (TM2OutputsInTime A.bundle ((a x).map id) (some ((b (f x)).map id)) _)
  rw [List.map_id, List.map_id, eval_add, eval_one]
  exact (h x).finish

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
