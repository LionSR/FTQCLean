/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Ordered
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Substitution

/-!
# Elementary list operations on the four Boolean stacks
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {a : E → Bits} {b : F → Bits}

theorem single_fast {f : E → F} (hf : Fast a b f) :
    Fast a (lists b) fun x => [f x] :=
  Fast₂.cons.comp hf (Fast.const [])

theorem empty_fast (a : E → Bits) : Fast (lists a) flag List.isEmpty := by
  apply (Fast.isZero.comp (Fast.list_length a)).of_eq
  intro l
  cases l <;> rfl

theorem concat_size (a : E → Bits) (l : List E) (n : ℕ) :
    (lists a (List.replicate n l).flatten).length ≤ n * (lists a l).length + 1 := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact le_rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.succ_mul]
    refine (append_size _ _ _).trans ?_
    omega

theorem concat_fast (a : E → Bits) (l : List E) :
    Fast unary (lists a) fun n => (List.replicate n l).flatten := by
  have h := Fast.identity unary
  have ht := (h.unary_bound.mul (Bound.const _ (lists a l).length)).succ
  have hf : Fast (lists a) (lists a) (fun k => l ++ k) :=
    Fast₂.append.comp (Fast.const l) (Fast.identity _)
  refine Fast.iterate (s := fun _ i => (List.replicate i l).flatten)
    h (Fast.const []) hf ?_ ht ?_
  · intro _ i _
    rw [List.replicate_succ, List.flatten_cons]
  exact fun _ i hi => (concat_size _ _ i).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ hi))

theorem fixed_copies (a : E → Bits) (x : E) :
    Fast unary (lists a) (fun n => List.replicate n x) := by
  apply (concat_fast a [x]).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]
    rfl

theorem repeat_fast (a : E → Bits) (l : List (Token E)) :
    Fast unary (file a) fun n => repeatFile n l :=
  Fast₂.append.comp (concat_fast _ l) ((fixed_copies _ adjacent).comp Fast.pred)

theorem serial_fast (a : E → Bits) :
    Fast₂ (file a) (file a) (file a) (fun x y => x ++ y ++ [serial]) :=
  Fast₂.append.comp (Fast₂.append.comp Fast.fst Fast.snd) (Fast.const _)

theorem normalize_fast (a : E → Bits) : Fast (file a) (file a) normalize := by
  have h : Fast routeCode flag (fun r => decide (r.1 = 1)) :=
    Fast₂.eq.comp Fast.fst (Fast.const 1)
  have hp : Fast routeCode (file a) (fun r => [adjacent, permute r.2.1 r.2.2]) :=
    Fast₂.cons.comp (Fast.const _)
      (single_fast ((Fast.inr routeCode).comp ((Fast.const 2).pair Fast.snd)))
  have hq : Fast routeCode (file a) (fun r => [.inr r]) := single_fast (Fast.inr routeCode)
  have ht : Fast (tokenCode a) (file a) normalizeToken := by
    apply ((single_fast (Fast.inl a)).sum (h.cond hp hq)).of_eq
    rintro (g | ⟨i, p, q⟩)
    · rfl
    simp [normalizeToken]
  exact (Fast.identity (file a)).flatMap (ht.comp Fast.snd)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
