/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitEvaluate

/-!
# Testing every candidate and selecting a passing word
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

theorem pick_fast {l : α → Table (Fin m)} {f : α → Word (Fin m) → Bool}
    (hl : Fast a (table m) l) (hf : Fast₂ a (word m) flag f) :
    Fast a (word m) fun x => pick (f x) (l x) := by
  let step (x : α) (p : Word (Fin m) × Word (Fin m)) := if f x p.1 then p.1 else p.2
  have hh : Fast₂ a (both (word m) (word m)) (word m) step := by
    apply Fast₂.mk
    exact (hf.comp Fast.fst (Fast.fst.comp Fast.snd)).cond
      (Fast.fst.comp Fast.snd) (Fast.snd.comp Fast.snd)
  have he (x : α) (t : Table (Fin m)) : reduce step x [] t = pick (f x) t := by
    induction t with
    | nil => rfl
    | cons w t ih =>
      change (if f x w then w else reduce step x [] t) = _
      rw [ih, pick]
  have hs (x : α) (t : Table (Fin m)) (ht : (table m t).length ≤ (table m (l x)).length) :
      (word m (reduce step x [] t)).length ≤ (table m (l x)).length := by
    rw [he]
    rcases pick_mem (f x) t with h | h
    · exact (size_of_mem (word m) h).trans ht
    rw [h]
    exact lists_pos _ _
  exact (hl.foldr (Fast.const []) hh hl.size hs).of_eq fun x => he x _

theorem select_fast {x : α → Input (Fin m) d} (hx : Access a x)
    (b : ℕ) {k : α → ℕ} {Y : α → Grid d} {l : α → Table (Fin m)}
    (hk : Fast a unary k) (hY : Fast a (grid d) Y) (hl : Fast a (table m) l) :
    Fast a (word m) fun t => select (x t) b (k t) (Y t) (l t) := by
  unfold select
  refine pick_fast hl ?_
  apply Fast₂.mk
  exact (grid_close 7).comp
    (evaluate_fast (hx.pull Fast.fst) b (hk.comp Fast.fst) Fast.snd) (hY.comp Fast.fst)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
