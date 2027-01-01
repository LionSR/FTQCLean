/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Force
import FTQCLean.FT.Surface.Trellis.Preparation.Chain
import FTQCLean.FT.Surface.Trellis.RowContrast.Avoid
import FTQCLean.FT.Surface.Window.Preparation.Patch
import FTQCLean.FT.Surface.Initialization.Square

/-!
# What fails in the old fixed-lookahead preparation argument

Under independent physical X marks on first ports, for any fixed
b, the probability of the old non-overflow certificate tends to
zero. We only force effective readout flips. A triggered certificate
is not a logical error. The preparation proof for the new decoder
does not use this event or pay for it.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Initialization

open FrameDem Window
open SignedNoise (ind)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

open Column (noise addresses full)

noncomputable def sparseMass (b : ℕ) (p : ℝ) :=
  ∑ S : Finset B.Location,
    faultWeight (fun _ => p) S * SignedNoise.ind (¬B.overflow plus b (noise B S))

variable {p : ℝ} {b : ℕ}

theorem sparse_bound (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (hw : b + 1 ≤ Fintype.card P + 1) :
    B.sparseMass plus b p ≤ (1 - p ^ (b + 1)) ^ Fintype.card Z := by
  have h := ToggleLaw.avoid (addresses B hw) (full B hw) hp hu (Column.forced B hw)
    (fun i j ne S R => Column.apart B hw i S R j ne) univ
  rw [card_univ] at h
  refine le_trans (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
    (faultWeight_nonneg (fun _ => hp) (fun _ => by linarith) S)) h
  by_cases good : ¬B.overflow plus b (noise B S)
  · have q : ToggleLaw.clear (full B hw) univ S := by
      intro c _ hit
      exact good (.inl ((Detector.dense B.x.H (!plus) c hw (B.R.xHistory (noise B S)) hit).weaken
        (Nat.le_succ b)))
    rw [SignedNoise.ind_true good, SignedNoise.ind_true q]
  rw [SignedNoise.ind_false good]
  exact (ToggleLaw.unit _).1

open Filter SurfaceGrowth
open scoped Topology

theorem sparse_limit (hp : 0 < p) (hu : p ≤ 1 / 2) (b : ℕ) (plus : Bool) :
    Tendsto (fun m => (square m).sparseMass plus b p) atTop (𝓝 0) := by
  have u : p ≤ 1 := by linarith
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (pow_le_one₀ hp.le u (n := b + 1))) (sub_lt_self 1 (pow_pos hp _))
  have t : Tendsto (fun m => Fintype.card (RZ m m)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun m => m) ?_ tendsto_id
    intro m
    simp only [RZ, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (z.comp t) ?_ ?_
  · exact Eventually.of_forall fun _ => sum_nonneg fun S _ => mul_nonneg
      (faultWeight_nonneg (fun _ => hp.le) (fun _ => u) S) (ToggleLaw.unit _).1
  filter_upwards [eventually_ge_atTop b] with m hm
  refine sparse_bound (square m) plus hp.le hu ?_
  simp only [Qubit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
