/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.RowBound

/-!
# The stochastic threshold directly on the rows including preparation and voting
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

theorem empty_density (x : Wire (region S r start) Q) :
    Entrance.density x = 1 := by
  have he := region_empty S start r ⟨fun i => Empty.elim i⟩
  let _ : Unique (Wire (region S r start) Q) :=
    ⟨⟨x⟩, fun _ => funext fun i => (he.false i).elim⟩
  have ht := Entrance.density_trace x
  rw [Matrix.trace, Fintype.sum_unique] at ht
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default, Matrix.one_apply_eq]
  exact ht

open PhysicalClock Release

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m} {D : Companion G}
variable [Nonempty S] [Nonempty Q] [Nonempty B]
    [Fintype J] [DecidableEq O] [Fintype O]
    [DecidableEq (sites m r (J ⊕ B))]

theorem Corrects.timed_law (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : ρ + 1 ≤ q) (hp : P.LocalRule (cut c ρ) k) (hv : Consistent R c k ρ)
    (ha : P.Aligned D) (hk : 0 < k) (u : Net G J start B)
    (hu : Completed D (front u)) (hn : u.Numbered)
    (ht : (executed P R r u).Timed)
    (x : Wire (region S r start) Q) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε)
    (he : r = depth k (volume u) ε) :
    (fullTimeline P R r u ht).Accurate x (f ∘ R.ballot r B) (u.expected f) (cap m k) ε := by
  classical
  refine row_bound _ _ _ (u.expected_dist f) hε hk (by rwa [← volume_eq u hn]) ?_
  intro a ha' d
  rw [empty_density, ← Release.expected u]
  exact hc.sparse_joint hr hb hp hv ha hu (leaf J B) f ha' ht d

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
