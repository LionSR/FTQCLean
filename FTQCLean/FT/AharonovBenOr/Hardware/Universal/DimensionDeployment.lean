/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.DimensionBill
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Threshold

/-!
# End-to-end deployment across three local dimensions

The hardware compiler is fixed independently of the source circuit.
The proof starts with basis data on the actual physical ports and
ends with a deterministic function of their basis measurement.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

namespace Entrance

variable {U : Alphabet X} {V : Alphabet T} {I : Type} [Fintype I] [DecidableEq I]
    {p : ℕ} {a : Adapter X (words E Q)} {g : Adapter Q (words F T)}

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {Z : Companion G}
    [Nonempty S] [Nonempty E] [Nonempty A] [Nonempty B]

theorem Simulation.deploy_digits {u : Net U J A B} {v : Net G I (grid A E) (grid B E)}
    (h : Simulation P L R (a.expand u) v w d t p r q η ε)
    (l : P.LocalRule c.cut 1) (hc : c.Margin) (hl : L.Writes c 1) (hr : R.Correct c 1)
    (ha : P.Aligned Z) (hv : Completed Z (front v)) (he : 0 < ε)
    (Y : Backend (g.gates G) V (SignedClock.limit m)) :
    Compiled u (Y.execute (g.expand (physical P L R r v)))
      (g.load ∘ repetition S r ∘ a.load)
      (a.read ∘ R.ballot r (grid B E) ∘ g.read)
      w d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      (Fintype.card E * Fintype.card F) Y.slots Y.ticks
      (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨hn, ht, hs⟩ := digit_bill Y h.packed.once h.clock h.cost
  refine ⟨hn, ht, hs, ?_⟩
  intro x O _ _ f
  have hx := h.guarded g l hc hl hr ha hv (a.load x) (f ∘ a.read) he
  rw [a.expected] at hx
  exact Y.transfer (SignedClock.limit_pos _)
    (Net.LocalOutput.unroll (L := G.guard g) hx)

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
