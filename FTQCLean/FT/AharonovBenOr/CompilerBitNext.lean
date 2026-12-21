/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitWords
import FTQCLean.FT.AharonovBenOr.CompilerBitSelect

/-!
# Computing the next stored table by integer tests
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

open Fast (fst snd)

variable {x : α → Input (Fin m) d} (q : Data (Fin m) d)

theorem retain_fast (hx : Access a x) {n : α → ℕ} {l : α → Table (Fin m)}
    (hn : Fast a unary n) (hl : Fast a (table m) l) :
    Fast a (table m) fun t => q.retain (x t) (n t) (l t) := by
  unfold Data.retain
  have hk := Fast₂.add.comp hn (Fast.const (2 * q.b))
  refine Fast.map (Fast.const (b := lists (grid d)) q.keys) ?_
  apply Fast₂.mk
  exact select_fast (hx.pull fst) q.b (hk.comp fst)
    (grid_add.comp snd ((grid_diag d).comp (Fast.power.comp (hk.comp fst)))) (hl.comp fst)

theorem next_fast (hx : Access a x) {n : α → ℕ} {s : α → List (Table (Fin m))}
    (hn : Fast a unary n) (hs : Fast a (history m) s) :
    Fast a (table m) fun t => q.next (x t) (n t) (s t) := by
  apply ((Fast₂.lt.comp hn (Fast.const (12 * q.b))).cond (Fast.const q.base)
    (retain_fast q hx hn ((trials_fast q).comp hn hs))).of_eq
  intro t
  simp [Data.next]

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
