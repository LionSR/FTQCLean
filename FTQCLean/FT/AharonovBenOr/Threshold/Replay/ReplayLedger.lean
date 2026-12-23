/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayAverage
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.OwnerLaw

/-!
# One ledger for actual slots and virtual replacements

Only live slots occur in the physical draw. The virtual marks appear
solely in the comparison law. Their union with the parents of the
faulty slots suffices for the same two-stage sparse theorem.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open SupportedChannel PhysicalClock

namespace Rows

variable [DecidableEq J] (r : Rows G J A B)

def ledger : r.net.Live ↪ J := ⟨Subtype.val, Subtype.val_injective⟩

def flags (F : Finset r.net.Live) (j : J) := decide (j ∈ F.map r.ledger)

abbrev Fault (F : Finset r.net.Live) := r.Noise (r.flags F)

def law {Ω : Type} [Fintype Ω] [DecidableEq O] (x : Wire A Q) (f : Wire B Q → O)
    (p : FaultRecordLaw r.net.Live Ω) (d : ∀ F, Ω → r.Fault F) : O → ℝ :=
  mix p fun y => born f ((r.operate (r.flags y.1) (d y.1 y.2)).map (Entrance.density x))

def Accurate [Fintype O] [DecidableEq O] (x : Wire A Q) (f : Wire B Q → O)
    (ideal : O → ℝ) (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw r.net.Live Ω), (∀ i, p.rates i ≤ q) →
    ∀ d, IsProbDist (r.law x f p d) ∧ statDist (r.law x f p d) ideal ≤ ε

end Rows

namespace Implementation

variable [DecidableEq J] {L : Implementation G H s} {u : Net G J A B}

theorem Calibration.charged (c : L.Calibration δ) (p : L.Schedule u true)
    (F : Finset (p.rows.net.Live ⊕ J)) (d : p.rows.Fault F.toLeft) :
    u.Accounts (G.intact J) (fun j => decide (j ∈ F.image (Draw.parent p.rows.ledger)))
      ((p.replay (p.rows.flags F.toLeft) d).run (c.virtual F.toRight)) := by
  refine ((p.replay _ d).accounts _).widen ?_ ?_
  · intro j hj
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨i, hi⟩ := of_decide_eq_true he
    obtain ⟨x, hx, eq⟩ := mem_map.mp (of_decide_eq_true hi)
    apply (of_decide_eq_false hj)
    exact mem_image.mpr ⟨Sum.inl x, mem_toLeft.mp hx, congrArg Prod.fst eq⟩
  intro j hj g
  have hh : j ∉ F.toRight :=
    fun h => of_decide_eq_false hj (mem_image.mpr ⟨Sum.inr j, mem_toRight.mp h, rfl⟩)
  simp only [virtual, Hardware.choose, ite_eq_right hh]

end Implementation

end

end FTQCLean.AharonovBenOr.LevelReduction
