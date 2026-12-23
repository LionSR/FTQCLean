/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.List

/-!
# One step of a left fold, retaining the unread input
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

theorem lists_pos (a : α → Bits) (l : List α) : 0 < (lists a l).length := by
  cases l <;> simp only [lists_nil, lists_cons] <;> omega

theorem drop_size (a : α → Bits) (l : List α) (i : ℕ) :
    (lists a (l.drop i)).length ≤ (lists a l).length := by
  have h := split_size a (l.take i) (l.drop i)
  rw [List.take_append_drop] at h
  have := lists_pos a (l.take i)
  omega

theorem take_size (a : α → Bits) (l : List α) (i : ℕ) :
    (lists a (l.take i)).length ≤ (lists a l).length := by
  have h := split_size a (l.take i) (l.drop i)
  rw [List.take_append_drop] at h
  have := lists_pos a (l.drop i)
  omega

def foldStep (f : α → γ × β → γ) (x : α) : List β × γ → List β × γ
  | ([], z) => ([], z)
  | (y :: t, z) => (t, f x (z, y))

theorem Fast₂.fold_step {f : α → γ × β → γ} (hf : Fast₂ a (both c b) c f) :
    Fast₂ a (both (lists b) c) (both (lists b) c) (foldStep f) := by
  have hs : Fast₂ (both b (lists b)) (both a c) (both (lists b) c)
      (fun p q => (p.2, f q.1 (q.2, p.1))) := by
    apply Fast₂.mk
    exact (Fast.snd.comp Fast.fst).pair (hf.comp (Fast.fst.comp Fast.snd)
      ((Fast.snd.comp Fast.snd).pair (Fast.fst.comp Fast.fst)))
  have hz : Fast₂ empty (both a c) (both (lists b) c) (fun _ q => ([], q.2)) :=
    (Fast.const []).pair (Fast.snd.comp Fast.snd)
  apply Fast₂.mk
  apply ((hs.cases hz).comp ((Fast.unpack b).comp (Fast.fst.comp Fast.snd))
    (Fast.fst.pair (Fast.snd.comp Fast.snd))).of_eq
  rintro ⟨x, l, z⟩
  cases l <;> rfl

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
