/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Fold

/-!
# Reverse traversal and structural recursion on the right
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

@[simp] theorem reverse_size (a : α → Bits) (l : List α) :
    (lists a l.reverse).length = (lists a l).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have he := split_size a l.reverse [x]
    rw [List.reverse_cons, lists_cons]
    rw [ih, lists_cons, lists_nil] at he
    omega

theorem Fast.reverse (a : α → Bits) : Fast (lists a) (lists a) List.reverse := by
  let f (_ : List α) (p : List α × α) := p.2 :: p.1
  have hf : Fast₂ (lists a) (both (lists a) a) (lists a) f := by
    apply Fast₂.mk
    exact Fast₂.cons.comp (Fast.snd.comp Fast.snd) (Fast.fst.comp Fast.snd)
  have hs (l : List α) (i : ℕ) (_ : i ≤ l.length) :
      (lists a (accumulate f l [] (l.take i))).length ≤ length (lists a) l := by
    simp only [accumulate, f, List.foldl_flip_cons_eq_append', List.append_nil, reverse_size]
    exact take_size _ _ _
  apply (Fast.foldl (Fast.identity _) (Fast.const []) hf (Bound.same _) hs).of_eq
  intro l
  simp only [id, accumulate, f, List.foldl_flip_cons_eq_append', List.append_nil]

def reduce (f : α → β × γ → γ) (x : α) (z : γ) (l : List β) :=
  l.foldr (fun y s => f x (y, s)) z

theorem Fast.foldr {l : α → List β} {z : α → γ} {f : α → β × γ → γ} {r : α → ℕ}
    (hl : Fast a (lists b) l) (hz : Fast a c z) (hf : Fast₂ a (both b c) c f)
    (hr : Bound (length a) r)
    (hs : ∀ x t, (lists b t).length ≤ (lists b (l x)).length →
      (c (reduce f x (z x) t)).length ≤ r x) :
    Fast a c fun x => reduce f x (z x) (l x) := by
  let g (x : α) (p : γ × β) := f x (p.2, p.1)
  have hg : Fast₂ a (both c b) c g := by
    apply Fast₂.mk
    exact hf.comp Fast.fst ((Fast.snd.comp Fast.snd).pair (Fast.fst.comp Fast.snd))
  have he (x : α) (t : List β) : accumulate g x (z x) t = reduce f x (z x) t.reverse := by
    rw [accumulate, reduce, List.foldr_reverse]
  have ht (x : α) (i : ℕ) (_ : i ≤ (l x).reverse.length) :
      (c (accumulate g x (z x) ((l x).reverse.take i))).length ≤ r x := by
    rw [he]
    apply hs
    rw [reverse_size]
    exact (take_size b (l x).reverse i).trans_eq (reverse_size _ _)
  apply (Fast.foldl ((Fast.reverse _).comp hl) hz hg hr ht).of_eq
  intro x
  rw [he, List.reverse_reverse]

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
