/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Complete
import FTQCLean.FT.AharonovBenOr.Network.Response.Adversary

/-!
# One joint noise draw per actual time step

The cut before the first decoder separates two consecutive sets
of time steps. Each step still admits one arbitrary joint channel
on every struck output in the step. There is no product assumption
on the selected locations or on the choice of the channels.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

namespace Rows

def append : {A B : Ports} → Rows G J A B → Rows G J B C → Rows G J A C
  | _, _, .last s ht, v => .cons s ht v
  | _, _, .cons s ht t, v => .cons s ht (append t v)

theorem append_spec (t : Rows G J A B) (v : Rows G J B C) :
    Reorders (t.net.thenDo v.net) (t.append v).net := by
  induction t with
  | last => exact .refl _
  | cons s _ t ih => exact (Reorders.assoc s t.net v.net).trans ((Reorders.refl s).seq (ih v))

theorem append_cut (t : Rows G J A B) (v : Rows G J B C)
    (h : J → Bool) (d : (t.append v).Noise h) :
    ∃ (a : t.Noise h) (b : v.Noise h), ∀ M,
      ((t.append v).operate h d).map M =
        (v.operate h b).map ((t.operate h a).map M) := by
  induction t with
  | last s ht =>
    exact ⟨d.1, d.2, KrausFamily.map_comp _ _⟩
  | cons s ht t ih =>
    obtain ⟨a, b, he⟩ := ih v d.2
    refine ⟨(d.1, a), b, ?_⟩
    intro M
    simp only [append, operate, KrausFamily.map_comp, he]

end Rows

namespace Terminal

def timeline (u : Net G J A B) : (v : Terminal G J B) → (v.finish u).Timed → Rows G J A B
  | ⟨none, _⟩, ht => u.timeline ht
  | ⟨some t, _⟩, ht => (u.timeline ht.1).append (t.timeline ht.2)

theorem timeline_spec (v : Terminal G J B) (u : Net G J A B) (ht : (v.finish u).Timed) :
    Reorders (v.finish u) (v.timeline u ht).net := by
  rcases v with ⟨_ | t, e⟩
  · exact u.timeline_spec ht
  exact ((u.timeline_spec ht.1).seq (t.timeline_spec ht.2)).trans (Rows.append_spec _ _)

end Terminal

end

end FTQCLean.AharonovBenOr.LevelReduction
