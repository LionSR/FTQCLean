/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Digits
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Deployment

/-!
# The cost of two fixed changes of local dimension

An input symbol takes one source register. A protected physical site
takes one hardware register. The hardware schedule pays separately
for its work, duration and auxiliary capacity.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

namespace Entrance

variable {U : Alphabet X} {V : Alphabet T} {I : Type} [DecidableEq I]
    {p : ℕ} {a : Adapter X (words E Q)} {g : Adapter Q (words F T)}

variable {u : Net U J A B} {z : Net G I C D}

theorem digit_bill (Y : Backend (g.gates G) V q)
    (hn : z.events.Nodup) (ht : z.Timed)
    (h : Resources (a.expand u) z w d s m t p ε) :
    (Y.execute (g.expand z)).Numbered ∧ (Y.execute (g.expand z)).Timed ∧
      Estimate u (Y.execute (g.expand z)) w d s m t p
        (Fintype.card E * Fintype.card F) Y.slots Y.ticks
        (Fintype.card E * (Fintype.card F * Y.width)) ε := by
  obtain ⟨hn', ht', he, hs, hv⟩ := Y.costs (g.expand z) (by rw [g.events]; exact hn)
    ((g.timed z).mpr ht)
  refine ⟨hn', ht', change_bill h (grid_card _ _) (grid_card _ _)
    (congrArg List.length (a.events u)) (a.ticks u) (a.space u)
    (grid_card _ _).le (grid_card _ _).le ?_ ?_ ?_⟩
  · rw [g.events] at hv
    exact hv
  · rw [g.ticks] at he
    exact he.le
  rw [g.space, Nat.mul_assoc] at hs
  exact hs

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
