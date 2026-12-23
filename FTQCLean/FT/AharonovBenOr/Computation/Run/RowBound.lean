/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.RowLedger

/-!
# Stochastic mixture bound for the timed ledger
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock SupportedChannel

variable [DecidableEq (sites m r J)] [Fintype J] [Fintype O] [DecidableEq O]

theorem row_bound (z : Rows G (sites m r J) A B)
    (x : Wire A Q) (f : Wire B Q → O) {ideal : O → ℝ}
    (hi : IsProbDist ideal) {ε : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (he : r = depth k (Fintype.card J) ε)
    (hs : ∀ a : J → Labels m r, (∀ j, Labels.Sparse k (a j)) →
      ∀ d : z.Noise (flatten m r a),
      born f ((z.operate (flatten m r a) d).map (Entrance.density x)) = ideal) :
    z.Accurate x f ideal (cap m k) ε := by
  classical
  intro Ω _ law hq d
  let out := fun y : Finset z.net.Live × Ω =>
    born f ((z.operate (z.flags y.1) (d y.1 y.2)).map (Entrance.density x))
  have hd (y) : IsProbDist (out y) := by
    let M := z.operate (z.flags y.1) (d y.1 y.2)
    refine born_dist _ (M.map_posSemidef (Entrance.density_psd x)) ?_
    rw [KrausFamily.trace_map (z.operate_tp _ _), Entrance.density_trace, Complex.one_re]
  have hu (y : Finset z.net.Live × Ω) (hy : coarse (rowLocation z) k y.1 = ∅) :
      out y = ideal := by
    suffices ∀ T : z.Noise (z.flags y.1),
        born f ((z.operate (z.flags y.1) T).map (Entrance.density x)) = ideal from
      this (d y.1 y.2)
    rw [row_marked z y.1]
    exact hs _ ((classified _).mp hy)
  have hh : ∀ i, law.rates i ≤ cap m k ^ 1 := by simpa only [pow_one] using hq
  refine ⟨mix_isProbDist law out hd, ?_⟩
  refine (mix_le law _ k (rowLocation_once z) (cap_pos _ _).le (cap_le_one _ _)
    hh out hd hi hu).trans ?_
  rw [he]
  exact bound_at_depth _ _ hk hε

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
