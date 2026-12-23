/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Bound

/-!
# Polynomial-time maps on bit-string descriptions

Programs leave an arbitrary caller stack intact. This permits
composition, saving arguments and a single copy of a loop body.
The two extra stacks always return to the empty state.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

def length (a : α → Bits) : α → ℕ := fun x => (a x).length

def Fast (a : α → Bits) (b : β → Bits) (f : α → β) : Prop :=
  Bound (length a) (fun x => (b (f x)).length) ∧
    ∃ (P : Block) (t : α → ℕ), Bound (length a) t ∧
      ∀ x h, Runs P (store (a x) h [] []) (store (b (f x)) h [] []) (t x)

namespace Fast

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {f : α → β} {g : β → γ}

theorem machine (h : Fast a b f) : Nonempty (TM2ComputableInPolyTime a b f) := by
  obtain ⟨_, P, t, ⟨p, hp⟩, he⟩ := h
  exact polynomial_machine P p (fun x => (he x []).mono (hp x))

theorem size (h : Fast a b f) : Bound (length a) (fun x => (b (f x)).length) :=
  h.1

theorem of_eq {g : α → β} (h : Fast a b f) (he : ∀ x, f x = g x) :
    Fast a b g :=
  funext he ▸ h

theorem comp (hg : Fast b c g) (hf : Fast a b f) : Fast a c fun x => g (f x) := by
  obtain ⟨hl, A, s, hs, ha⟩ := hf
  obtain ⟨hm, B, t, ht, hb⟩ := hg
  exact ⟨hl.trans (hm.pull f), A.seq B, _, hs.add (hl.trans (ht.pull f)),
    fun x y => (ha x y).seq (hb (f x) y)⟩

end Fast

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
