/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitProjections

/-!
# Two-input routines and operations on encoded arguments
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {x y z h u v : Bits}

def Fast₂ (a : α → Bits) (b : β → Bits) (c : γ → Bits) (f : α → β → γ) :=
  Fast (both a b) c fun p => f p.1 p.2

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

theorem Fast₂.mk {f : α → β → γ} (h : Fast (both a b) c fun p => f p.1 p.2) :
    Fast₂ a b c f := h

theorem Fast₂.comp {f : β → γ → δ} {g : α → β} {h : α → γ} (hf : Fast₂ b c d f)
    (hg : Fast a b g) (hh : Fast a c h) :
    Fast a d fun x => f (g x) (h x) :=
  Fast.comp hf (hg.pair hh)

theorem Fast₂.swap {f : α → β → γ} (h : Fast₂ a b c f) :
    Fast₂ b a c fun y x => f x y :=
  h.comp Fast.snd Fast.fst

theorem Fast₂.of_eq {f g : α → β → γ} (h : Fast₂ a b c f)
    (he : ∀ x y, f x y = g x y) : Fast₂ a b c g :=
  Fast.of_eq h (fun p => he p.1 p.2)

theorem Fast.prefix {f : α → β} (h : Fast a b f) (l : Bits) :
    Fast a (fun x => l ++ b x) f := by
  obtain ⟨hl, P, t, ht, hh⟩ := h
  refine ⟨?_, P.seq (Block.write l), _, ht.add (Bound.const _ (l.length + 1)),
    fun x h => (hh x h).seq (Runs.prepend _ _ _ _ _)⟩
  simp only [List.length_append]
  exact (Bound.const _ l.length).add hl

theorem Fast.change_output {f : α → β} {g : α → γ} (h : Fast a b f)
    (he : ∀ x, b (f x) = c (g x)) : Fast a c g := by
  obtain ⟨hl, P, t, ht, hh⟩ := h
  exact ⟨hl.mono (fun i => (congrArg List.length (he i)).symm.le), P, t, ht,
    fun x y => by rw [← he]; exact hh x y⟩

theorem Fast.change_input {f : α → β} (h : Fast a b f) {g : γ → α}
    (he : ∀ x, c x = a (g x)) : Fast c b fun x => f (g x) := by
  obtain ⟨hl, P, t, ht, hh⟩ := h
  have hu : length c = fun x => length a (g x) := by ext; simp [length, he]
  refine ⟨by rw [hu]; exact hl.pull g, P, fun x => t (g x), by rw [hu]; exact ht.pull g, ?_⟩
  intro x y
  rw [he]
  exact hh _ _

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
