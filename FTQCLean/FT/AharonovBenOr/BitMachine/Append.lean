/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.RightFold

/-!
# Concatenation and uniform bounds for computed elements
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

theorem append_size (a : α → Bits) (s t : List α) :
    (lists a (s ++ t)).length ≤ (lists a s).length + (lists a t).length :=
  (Nat.le_succ _).trans_eq (split_size _ _ _)

theorem Fast₂.append : Fast₂ (lists a) (lists a) (lists a) ((· ++ ·) : List α → List α → _) := by
  let f (_ : List α × List α) (p : α × List α) := p.1 :: p.2
  have hf : Fast₂ (both (lists a) (lists a)) (both a (lists a)) (lists a) f := by
    apply Fast₂.mk
    exact Fast₂.cons.comp (Fast.fst.comp Fast.snd) (Fast.snd.comp Fast.snd)
  have hr := (Fast.fst (a := lists a) (b := lists a)).size.add Fast.snd.size
  have hs (x : List α × List α) (t : List α)
      (ht : (lists a t).length ≤ (lists a x.1).length) :
      (lists a (reduce f x x.2 t)).length ≤
        (lists a x.1).length + (lists a x.2).length := by
    simp only [reduce, f, List.foldr_cons_eq_append']
    exact (append_size _ _ _).trans (Nat.add_le_add_right ht _)
  apply Fast₂.mk
  apply (Fast.foldr Fast.fst Fast.snd hf hr hs).of_eq
  intro x
  simp only [reduce, f, List.foldr_cons_eq_append']

theorem Fast₂.uniform {f : α → β → γ} (hf : Fast₂ a b c f)
    {r : α → ℕ} (hr : Bound (length a) r) :
    ∃ u : α → ℕ, Bound (length a) u ∧
      ∀ x y, (b y).length ≤ r x → (c (f x y)).length ≤ u x := by
  obtain ⟨p, hp⟩ := Fast.size hf
  let t (x : α) := 2 * length a x + 1 + r x
  have ht : Bound (length a) t := (Bound.affine _ _ _).add hr
  refine ⟨fun x => p.eval (t x), ht.trans ⟨p, fun _ => le_rfl⟩, fun x y hy => ?_⟩
  apply (hp (x, y)).trans
  apply monotone_eval
  simp only [length, both, pair_length, t]
  exact Nat.add_le_add_left hy _

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
