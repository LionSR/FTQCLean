/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Indices
import FTQCLean.FT.AharonovBenOr.BitMachine.Mapping

/-!
# Finite addresses and fixed lookup tables
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def index (n : ℕ) (i : Fin n) : Bits := unary i.val

def array (n : ℕ) (a : α → Bits) (f : Fin n → α) : Bits := lists a (List.ofFn f)

theorem Fast.addr (n : ℕ) : Fast (index n) unary Fin.val :=
  (Fast.identity _).change_output fun _ => rfl

theorem Fast.fixed (f : Fin n → β) (b : β → Bits) : Fast (index n) b f := by
  cases n with
  | zero =>
    refine ⟨⟨0, fun i => i.elim0⟩, Block.nop, _, Bound.const _ 1, ?_⟩
    intro i
    exact i.elim0
  | succ n =>
    classical
    have aux (s : Finset (Fin (n + 1))) : Fast (index (n + 1)) b
        (fun i => if i ∈ s then f i else f 0) := by
      induction s using Finset.induction with
      | empty => simpa using (Fast.const (a := index (n + 1)) (b := b) (f 0))
      | insert i s hi ih =>
        apply ((Fast₂.eq.comp (Fast.addr _) (Fast.const i.val)).cond
          (Fast.const (f i)) ih).of_eq
        intro j
        by_cases h : j = i
        · simp [h]
        · simp [Fin.ext_iff.symm, h]
    simpa using aux Finset.univ

theorem Fast.array {f : α → Fin n → β} (h : ∀ i, Fast a b fun x => f x i) :
    Fast a (BitTime.array n b) f := by
  induction n with
  | zero =>
    apply (Fast.const (a := a) (b := lists b) []).change_output
    intro x
    simp [BitTime.array]
  | succ n ih =>
    have ht := ih (f := fun x i => f x i.succ) (fun i => h i.succ)
    apply (Fast₂.cons.comp (h 0) (Fast.change_output ht
      (g := fun x => List.ofFn (fun i : Fin n => f x i.succ))
      (c := lists b) (fun _ => rfl))).change_output
    intro x
    rw [BitTime.array, List.ofFn_succ]

theorem Fast₂.apply [Inhabited α] (n : ℕ) (a : α → Bits) :
    Fast₂ (array n a) (index n) a (@id (Fin n → α)) := by
  have he : Fast (array n a) (lists a) List.ofFn :=
    (Fast.identity _).change_output fun _ => rfl
  apply Fast₂.mk
  apply (Fast₂.getD.comp ((Fast₂.get _).comp (he.comp Fast.fst)
    ((Fast.addr n).comp Fast.snd)) (Fast.const default)).of_eq
  rintro ⟨f, i⟩
  simp

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
