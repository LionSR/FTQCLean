/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitFunction

/-!
# Branching on a tagged disjoint union
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def union (a : α → Bits) (b : β → Bits) : α ⊕ β → Bits
  | .inl x => true :: a x
  | .inr y => false :: b y

theorem Bound.cases {s : α → ℕ} {t : β → ℕ}
    (hs : Bound (length a) s) (ht : Bound (length b) t) :
    Bound (length (union a b)) (Sum.elim s t) := by
  obtain ⟨p, hp⟩ := hs
  obtain ⟨q, hq⟩ := ht
  refine ⟨p + q, fun i => ?_⟩
  rw [eval_add]
  cases i with
  | inl x => exact ((hp x).trans (monotone_eval p (Nat.le_succ _))).trans (Nat.le_add_right _ _)
  | inr x => exact ((hq x).trans (monotone_eval q (Nat.le_succ _))).trans (Nat.le_add_left _ _)

theorem Fast.sum {f : α → γ} {g : β → γ} (hf : Fast a c f) (hg : Fast b c g) :
    Fast (union a b) c (Sum.elim f g) := by
  obtain ⟨hl, P, s, hs, hp⟩ := hf
  obtain ⟨hm, Q, t, ht, hq⟩ := hg
  refine ⟨(hl.cases hm).mono ?_, branch main top ((pop main).seq P) ((pop main).seq Q),
    _, (Bound.const _ 1).add ((Bound.const _ 1).add (hs.cases ht)), ?_⟩
  · intro i
    cases i <;> exact le_rfl
  intro i h
  cases i with
  | inl x => exact Runs.left rfl ((Runs.drop_main _ _ _ _ true).seq (hp x h))
  | inr x => exact Runs.right rfl ((Runs.drop_main _ _ _ _ false).seq (hq x h))

theorem Fast.ignore_bit (a : α → Bits) (p : α → Bool) :
    Fast (fun x => p x :: a x) a id :=
  ⟨(Bound.same _).mono (fun _ => Nat.le_succ _), pop main, _, Bound.const _ 1,
    fun x _ => Runs.drop_main _ _ _ _ (p x)⟩

theorem Fast.inl {b : β → Bits} (a : α → Bits) :
    Fast a (union a b) Sum.inl :=
  ((Fast.identity a).prefix [true]).change_output fun _ => rfl

theorem Fast.inr {a : α → Bits} (b : β → Bits) :
    Fast b (union a b) Sum.inr :=
  ((Fast.identity b).prefix [false]).change_output fun _ => rfl

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
