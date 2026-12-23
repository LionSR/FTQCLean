/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitStorage
import FTQCLean.FT.AharonovBenOr.CompilerBitNext

/-!
# Polynomial-time proof for every stage of the synthesis program
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

open Fast (fst snd)

variable {x : α → Input (Fin m) d} {y : α → ℕ → Grid d}
    {k : α → ℕ} {q : Data (Fin m) d}

theorem tables_fast (hb : 1 ≤ q.b) (hx : Access a x) (hk : Fast a unary k) :
    Fast a (history m) fun t => q.tables (x t) (k t) := by
  let f (t : α) (p : ℕ × List (Table (Fin m))) :=
    p.2 ++ [q.next (x t) p.1 p.2]
  have hf : Fast₂ a (both unary (history m)) (history m) f := by
    apply Fast₂.mk
    exact Fast₂.append.comp (snd.comp snd) (Fast₂.cons.comp
      (next_fast q (hx.pull fst) (fst.comp snd) (snd.comp snd)) (Fast.const []))
  exact Fast.recurse (s := fun t i => q.tables (x t) i) hk (Fast.const []) hf
    (fun _ _ _ => rfl) (hk.unary_bound.history q) (fun _ _ hi => history_size hb _ hi)

theorem table_fast (hb : 1 ≤ q.b) (hx : Access a x) (hk : Fast a unary k) :
    Fast a (table m) fun t => q.table (x t) (k t) :=
  next_fast q hx hk (tables_fast hb hx hk)

theorem advance_fast (hb : 1 ≤ q.b) (hx : Access a x) (hy : Fast₂ a unary (grid d) y)
    {w : α → Word (Fin m)} (hk : Fast a unary k) (hw : Fast a (word m) w) :
    Fast a (word m) fun t => q.advance (x t) (y t) (k t) (w t) := by
  have hn := Fast₂.add.comp hk (Fast.const q.b)
  unfold Data.advance
  refine select_fast hx q.b hn (hy.comp (Fast.identity _) hn)
    ((table_fast hb hx hk).map ?_)
  exact Fast₂.append.comp snd (hw.comp fst)

theorem compile_fast (hb : 1 ≤ q.b) (hx : Access a x)
    (hy : Fast₂ a unary (grid d) y) (hk : Fast a unary k) :
    Fast a (word m) fun t => q.compile (x t) (y t) (k t) := by
  let f (t : α) (p : ℕ × Word (Fin m)) :=
    q.advance (x t) (y t) (p.1 + 1) p.2
  have hf : Fast₂ a (both unary (word m)) (word m) f := by
    apply Fast₂.mk
    apply advance_fast hb (hx.pull fst) _ (Fast.succ.comp (fst.comp snd)) (snd.comp snd)
    exact hy.comp (fst.comp fst) snd
  have hz := advance_fast hb hx hy (Fast.const 0) (Fast.const [])
  exact Fast.recurse (s := fun t i => q.compile (x t) (y t) i) hk hz hf
    (fun _ _ _ => rfl) (hk.unary_bound.output q) (fun _ _ hi => output_size hb _ _ hi)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
