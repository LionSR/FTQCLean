/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Freedom
import FTQCLean.FT.AharonovBenOr.Network.Basis.Sparse

/-!
# The terminal voter after dimension conversion

The guard is inserted in every existing transition. This preserves
the boundary between the computation and its readout, for both an
empty tail and a nonempty decoding circuit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

variable (a : Adapter Q T)

namespace Terminal

def guard (v : Terminal G J B) : Terminal (G.guard a) J B where
  body := v.body.map (Net.guard a)
  marks := v.marks

theorem guard_finish (v : Terminal G J B) (w : Net G J A B) :
    (v.finish w).guard a = (v.guard a).finish (w.guard a) := by
  rcases v with ⟨_ | _, _⟩ <;> rfl

def guard_event [DecidableEq O] {u : Net G J A B} {h : J → Bool}
    {f : Wire B Q → O} (hf : Stable (u.path h) f ∨ ∀ j, h j = false)
    (v : Terminal G J B) (z : O) :
    Fits a.cut (v.emerge h (selected f z (u.path h)))
      ((v.guard a).emerge h (selected (f ∘ a.output) z ((u.guard a).path h))) := by
  rcases v with ⟨_ | t, _⟩
  · exact a.restrict_event hf z
  exact (a.fit t h).compose (a.restrict_event hf z)

theorem Records.guard [DecidableEq O] {v : Terminal G J B} {u : Net G J A B}
    {h : J → Bool} {f g : Wire B Q → O} (hv : v.Records u h f g) :
    (v.guard a).Records (u.guard a) h (f ∘ a.output) (g ∘ a.output) where
  ready := hv.ready.imp (fun x => a.stable x) id
  report := by
    intro z x hx y hy
    have hp := Adapter.population (guard_event a hv.ready v z) hx
    exact hv.report z _ hp _ (fun i hi => congrArg a.report (hy i hi))

end Terminal

namespace Entrance

variable [Nonempty S] [Nonempty A] {P : Book G S m} {L : Reader G S m}

theorem guard_prefix (r : ℕ) (e : A ↪ J) (u : Net G J A B) (h : sites m r J → Bool) :
    ((compile P L r e u).guard a).path h ≤ serial (((P.compile r u).guard a).path h) ⊤ := by
  induction r generalizing J A B with
  | zero =>
    let b : J → Bool := h
    change (u.guard a).path b ≤ serial ((u.guard a).path b) ⊤
    intro M hm
    have he := serial_mem hm
      (show (1 : Act T A A) ∈ (⊤ : Space T A A) from Submodule.mem_top)
    simpa only [Matrix.mul_one] using he
  | succ r ih =>
    have ht := ih (L.below e) (step P L e u) h
    rw [step, compile_then, Net.guard] at ht
    exact ht.trans ((serial_reassociate (((P.compile r (P.grow u)).guard a).path h)
      (((P.compile r (L.panel e).net).guard a).path h) ⊤).trans
        (serial_mono le_rfl le_top))

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
