/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Terminal
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Lift

/-!
# Sparse paths with coherent leakage

The same marked sites control the protected voter, the mixed pure
completion and the input stage. No independence of leakage events is
used. Faulty gates are arbitrary local CPTP replacements.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

open SupportedChannel

namespace Entrance

variable (a : Adapter Q T) [Nonempty S] [Nonempty A] [Nonempty B]

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {D : Companion G}

theorem sparse_guard [Finite O] [DecidableEq O] (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k)
    (hp : P.Aligned D) {u : Net G J A B} (hu : Completed D u)
    (e : A ↪ J) (o : B ↪ J) (x : Wire A Q) (f : Wire B Q → O)
    {p : J → Labels m r} (ha : ∀ j, Labels.Sparse k (p j))
    (d : Hardware (G.guard a) (sites m r J)) :
    let v := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    born (f ∘ R.ballot r B ∘ a.output) ((((v.finish b).guard a).run (flatten m r p) d).map
      (density (a.input (repetition S r x)))) = expected u x f := by
  intro v b
  obtain ⟨_, _, _, hw, hs⟩ := hu
  have hv := Terminal.sparse l hc hr u o f ha
  have hb := guard_prefix (P := P) (L := L) a r e u (flatten m r p)
  rw [Terminal.guard_finish]
  refine (Terminal.replaced_before (hv.guard a) hb d _).trans ?_
  have he := (lifted_guard (L := L) (e := e) (p := p) a hs hp d).output
    l hl hw ha (a.compress_tp ((b.guard a).run_tp _ d)) hs x f
  rw [a.compress_born] at he
  exact he

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
