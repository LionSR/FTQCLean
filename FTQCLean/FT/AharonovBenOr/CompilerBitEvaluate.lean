/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitProduct

/-!
# Accessing finite descriptions and evaluating one trial
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

def Access (a : α → Bits) (x : α → Input (Fin m) d) :=
  Fast₂ a unary (array m (grid d)) x

theorem Access.pull {x : α → Input (Fin m) d} (hx : Access a x)
    {f : β → α} (hf : Fast b a f) : Access b fun v => x (f v) :=
  Fast₂.comp hx (hf.comp Fast.fst) Fast.snd

theorem Access.query {x : α → Input (Fin m) d} (hx : Access a x)
    {n : α → ℕ} (hn : Fast a unary n) : Fast₂ a (index m) (grid d) fun t i => x t (n t) i :=
  (Fast₂.apply m _).comp ((Fast₂.comp hx (Fast.identity a) hn).comp Fast.fst) Fast.snd

theorem evaluate_fast {x : α → Input (Fin m) d} (hx : Access a x)
    (b : ℕ) {k : α → ℕ} {w : α → Word (Fin m)}
    (hk : Fast a unary k) (hw : Fast a (word m) w) :
    Fast a (grid d) fun t => evaluate (x t) b (k t) (w t) := by
  have hl := (Fast.list_length _).comp hw
  have hs : Fast a unary fun t => bits b (k t) (w t).length :=
    Fast₂.add.comp (Fast₂.add.comp hk (Fast.const b)) hl
  exact grid_cut hk (Fast₂.mul.comp hs hl) (Fast.product (hx.query hs) hw)

theorem gate_access : Access (tape m d) (@Tape.x d m) := by
  have hg : Fast (tape m d) (gates m d) (fun p => p.2.1) := Fast.fst.comp Fast.snd
  exact Fast₂.getD.comp ((Fast₂.get _).comp (hg.comp Fast.fst) Fast.snd) (Fast.const 0)

theorem target_access : Fast₂ (tape m d) unary (grid d) (@Tape.y d m) := by
  have hg : Fast (tape m d) (targets d) (fun p => p.2.2) := Fast.snd.comp Fast.snd
  exact Fast₂.getD.comp ((Fast₂.get _).comp (hg.comp Fast.fst) Fast.snd) (Fast.const 0)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
