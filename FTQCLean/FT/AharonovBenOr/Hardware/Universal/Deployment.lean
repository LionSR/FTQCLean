/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Resources

/-!
# The physical net and its total variation guarantee

The interfaces are explicit arguments. The field implementation uses
exactly repetition at input and the installed vote at output.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Entrance

variable {I : Type} {p : ℕ}

structure Compiled {T : Ports} {V : Alphabet T} [Fintype I]
    (u : Net K J A B) (z : Net V I C D)
    (load : Wire A Q → Wire C T) (read : Wire D T → Wire B Q)
    (w d s m t p a k r b : ℕ) (q ε : ℝ) : Prop where
  numbered : z.Numbered
  timed : z.Timed
  cost : Estimate u z w d s m t p a k r b (min ε 1)
  robust : ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    z.LocalOutput (load x) (f ∘ read) (expected u x f) q ε

variable {P : Book G S m} {L R : Reader G S m} [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype I] [DecidableEq I]

theorem Simulation.deploy {u : Net K J A B} {v : Net G I A B}
    (h : Simulation P L R u v w d t p r q η ε) (Y : Backend G H η) (hp : 0 < η) :
    Compiled u (Y.execute (physical P L R r v))
      (repetition S r) (R.ballot r B)
      w d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      1 Y.slots Y.ticks Y.width Y.threshold ε := by
  obtain ⟨hn, ht, he, hs, hv⟩ := Y.costs _ h.packed.once h.clock
  have hc := h.cost
  exact ⟨hn, ht,
    ⟨by simpa only [Nat.cast_one, mul_one] using hc.input,
      by simpa only [Nat.cast_one, mul_one] using hc.output,
      scale_one hc.size hv, scale_one hc.time he.le, scale_one hc.space hs⟩,
    fun x O _ _ f => Y.transfer hp (h.coherent x O f)⟩

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
