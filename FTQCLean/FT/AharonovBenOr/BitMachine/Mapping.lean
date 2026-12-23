/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Append

/-!
# Computing lists of outputs with a shared input
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

theorem flat_size (c : γ → Bits) (f : β → List γ) (t : List β)
    (h : ∀ y ∈ t, (lists c (f y)).length ≤ n) :
    (lists c (t.flatMap f)).length ≤ t.length * n + 1 := by
  induction t with
  | nil => simp
  | cons y t ih =>
    rw [List.flatMap_cons, List.length_cons, Nat.succ_mul]
    refine (append_size _ _ _).trans ?_
    have hh := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hy := h y List.mem_cons_self
    omega

theorem Fast.flatMap {l : α → List β} {f : α → β → List γ}
    (hl : Fast a (lists b) l) (hf : Fast₂ a b (lists c) f) :
    Fast a (lists c) fun x => (l x).flatMap (f x) := by
  obtain ⟨r, hr, ht⟩ := hf.uniform hl.size
  let g (x : α) (p : β × List γ) := f x p.1 ++ p.2
  have hg : Fast₂ a (both b (lists c)) (lists c) g := by
    apply Fast₂.mk
    exact Fast₂.append.comp (hf.comp Fast.fst (Fast.fst.comp Fast.snd))
      (Fast.snd.comp Fast.snd)
  have he (x : α) (t : List β) : reduce g x [] t = t.flatMap (f x) := by
    induction t <;> simp_all only [reduce, g, List.foldr_nil, List.flatMap_nil,
      List.foldr_cons, List.flatMap_cons]
  have hs (x : α) (t : List β) (hh : (lists b t).length ≤ (lists b (l x)).length) :
      (lists c (reduce g x [] t)).length ≤ (lists b (l x)).length * r x + 1 := by
    rw [he]
    apply (flat_size c (f x) t (n := r x) ?_).trans
    · exact Nat.succ_le_succ (Nat.mul_le_mul_right _ ((count_le b t).trans hh))
    exact fun y hy => ht x y ((size_of_mem b hy).trans hh)
  apply (Fast.foldr hl (Fast.const []) hg (hl.size.mul hr).succ hs).of_eq
  exact fun x => he x _

theorem Fast.map {l : α → List β} {f : α → β → γ}
    (hl : Fast a (lists b) l) (hf : Fast₂ a b c f) :
    Fast a (lists c) fun x => (l x).map (f x) := by
  have hs : Fast₂ a b (lists c) (fun x y => [f x y]) := by
    apply Fast₂.mk
    exact Fast₂.cons.comp hf (Fast.const [])
  apply (hl.flatMap hs).of_eq
  intro x
  induction l x <;> simp_all only [List.flatMap_nil, List.map_nil, List.flatMap_cons,
    List.map_cons, List.singleton_append]

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
