/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Sparse
import FTQCLean.FT.AharonovBenOr.Computation.Run.RowBound
import FTQCLean.FT.AharonovBenOr.Network.Basis.Cost

/-!
# Local stochastic noise on the actual addressed rows
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {L R : Reader G S m}
    {D : Companion G} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype J] [DecidableEq O] [Fintype O]
    [DecidableEq (sites m r ((J ⊕ A) ⊕ B))]

theorem Corrects.input_law
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    (hk : 0 < k) (u : Net G J A B)
    (hu : Completed D (front u)) (hn : u.Numbered)
    (ht : (executed P L R r u).Timed)
    (x : Wire A Q) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε)
    (he : r = depth k (volume u) ε) :
    (fullTimeline P L R r u ht).Accurate (repetition S r x)
      (f ∘ R.ballot r B) (expected u x f) (cap m k) ε := by
  classical
  refine row_bound _ _ _ (expected_dist u x f) hε hk (by rwa [← volume_eq u hn]) ?_
  intro a ha' d
  rw [← expected_front u]
  exact hc.loaded_joint hr hb hp hl hv ha hu (initial J A B) (final J A B) x f ha' ht d

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
