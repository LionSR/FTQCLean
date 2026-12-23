/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Basis.Output
import FTQCLean.FT.AharonovBenOr.Network.Read.Joint
import FTQCLean.FT.AharonovBenOr.Network.Induction.CleanCut

/-!
# Location of the external input relative to the reading cut

The entire preparation is a prefix of the grown working circuit.
We only use this fact for testing the output, so an arbitrary
linear action on the input side is allowed here.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
local instance in14Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}


theorem compile_then (P : Book G S m) (r : ℕ) (u : Net G J A B) (v : Net G J B C) :
    P.compile r (u.thenDo v) = (P.compile r u).thenDo (P.compile r v) := by
  induction r generalizing J A B C with
  | zero => rfl
  | succ r ih => exact ih (P.grow u) (P.grow v)

theorem compile_prefixed [Nonempty S] [Nonempty A] (P : Book G S m) (L : Reader G S m)
    (r : ℕ) (e : A ↪ J) (u : Net G J A B) (h : sites m r J → Bool) :
    (compile P L r e u).path h ≤ serial ((P.compile r u).path h) ⊤ := by
  induction r generalizing J A B with
  | zero =>
    let b : J → Bool := h
    change u.path b ≤ serial (u.path b) ⊤
    intro M hm
    have he := serial_mem hm
      (show (1 : Act Q A A) ∈ (⊤ : Space Q A A) from Submodule.mem_top)
    simpa only [Matrix.mul_one] using he
  | succ r ih =>
    have ht := ih (L.below e) (step P L e u) h
    rw [step, compile_then] at ht
    exact ht.trans ((serial_reassociate ((P.compile r (P.grow u)).path h)
      ((P.compile r (L.panel e).net).path h) ⊤).trans (serial_mono le_rfl le_top))

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
