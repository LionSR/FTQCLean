/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Sample
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Backend

/-!
# Calibrate the physical gate implementation below the projected strength
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Selector SignedClock RecordChronology

theorem small_limit {δ : ℝ} (h : 0 < δ) : ∃ n, limit n ≤ δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h (show (1 / 4 : ℝ) < 1 by norm_num)
  rw [div_pow, one_pow] at hn
  refine ⟨n, le_trans ?_ hn.le⟩
  exact one_div_le_one_div_of_le (by positivity) (by linarith [show 0 < (4 : ℝ) ^ n by positivity])

theorem below_limit (Y : JointBackend G H n) :
    Y.slots * Y.threshold + jointLimit n / 4 ≤ limit n := by
  have he : Y.threshold * (Y.slots + 1) = jointLimit n - 2 * (jointLimit n / 4) :=
    div_mul_cancel₀ _ (by positivity)
  have hc : jointLimit n ≤ limit n := min_le_right _ _
  linarith [Y.positive, jointLimit_pos n]

variable [DecidableEq J] [DecidableEq O] {a : Net G J B B} {D : Device Q B F}
    {y : Wire C Q} {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}
    {first last : Finset J → Prop}
    [Fintype O] [Fintype J] {u : Net G J C B}
    [Fintype I] [DecidableEq I] [DecidableEq L] [Fintype L]
    {φ : Finset J → Finset I} {U V : Finset L} {δ μ : ℝ}

theorem Trial.deploy (t : Chain m w r U) (s : Chain m w r V)
    (wire : L × Address m r → Option I) (hw : ReuseLE wire 1)
    (h : Trial u a D y f g ideal (fun E => t.coarse wire (φ E) = ∅)
      (fun E => s.coarse wire (φ E) = ∅))
    (hc : Converts φ δ (strength m w)) (hu : (u.thenDo a).Numbered)
    (hd : D.IsTP) (hi : IsProbDist ideal) (hn : limit n ≤ δ)
    (Y : JointBackend G H n) (p : Y.compiler.Schedule (u.thenDo a) true) :
    p.rows.Accurate y g ideal Y.threshold (2 * amount m w r (Fintype.card L)) ∧
    p.rows.net.LocalOutput y g ideal Y.threshold (2 * amount m w r (Fintype.card L)) := by
  have hp := jointLimit_pos n
  exact ⟨h.replay t s wire hw hc Y.calibration p hu hi (by positivity)
      (by linarith [jointLimit_le n]) Y.positive.le ((below_limit Y).trans hn),
    Y.coherent p (h.distance t s wire hw hc ((limit_pos n).le.trans hn) hu.once hd hi hn)⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
