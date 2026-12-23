/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Local
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Rate

/-!
# Transport both noise estimates across the second physical compilation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {W Z : Alphabet T} {μ ε η δ : ℝ}
variable [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I] {Ω : Type} [Fintype Ω]
    {U : Finset I} {b : Net W J C F} {u : Net G L A B} {wire : I × Address m r → Option J}
    {t : Chain m w r U} {P : Implementation W Z s}

theorem contraction_budget (Y : JointBackend W Z (accuracyIndex m w)) :
    Y.slots * Y.threshold + 2 * (jointLimit (accuracyIndex m w) / 4) ≤ strength m w := by
  let a := accuracyIndex m w
  have h : Y.threshold * (Y.slots + 1) = jointLimit a - 2 * (jointLimit a / 4) :=
    div_mul_cancel₀ _ (by positivity)
  have hc : jointLimit a ≤ strength m w := (min_le_right _ _).trans (limit_strength _ _)
  change _ + 2 * (jointLimit a / 4) ≤ _
  linarith [Y.positive]

theorem Respects.transfer (h : Respects E D u b t wire) (hw : ReuseLE wire 1)
    (he : E.IsTP) (hd : D.IsTP) (hn : b.Numbered) (ht : b.Timed)
    (Y : JointBackend W Z (accuracyIndex m w)) (p : Y.compiler.Schedule b true) :
    Implemented E D p.rows u Y.threshold (2 * amount m w r (Fintype.card I)) := by
  have hp := jointLimit_pos (accuracyIndex m w)
  have h₁ := jointLimit_le (accuracyIndex m w)
  have hs := Y.costs p hn.once ht
  refine ⟨he, hd, hs.2.1, hs.1, fun _ _ => h.joint_bound hw he hd hn Y.calibration p
    (by positivity) (by linarith) Y.positive.le (calibrated Y), ?_⟩
  intro d hq
  rw [p.orders.run d, Y.compiler.run_expand]
  exact h.local_bound hw he hd hn.once ((Y.schedule.contract_close
    (Y.calibration.close (by positivity)) Y.positive.le hq).mono (contraction_budget Y))

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
