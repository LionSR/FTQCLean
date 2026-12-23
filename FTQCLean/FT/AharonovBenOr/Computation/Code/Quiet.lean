/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.PostLedger
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.BlockResponse
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerUniform

/-!
# Fault-free operation on a scheduled procedure

An arbitrary trace-preserving channel on an empty struck set cannot
change the channel. The one-dimensional response space fixes it up to
a scalar and trace preservation fixes the scalar.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C D E F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem quiet_map [Nonempty Q] [DecidableEq J] (z : Rows G J A B) (d : z.Fault ∅) :
    (z.operate (z.flags ∅) d).map = z.net.ideal.map := by
  let K := z.operate (z.flags ∅) d
  have hk : K.IsTP := z.operate_tp _ _
  have hf : z.flags ∅ = fun _ => false := by
    funext j
    simp [Rows.flags]
  have hr : K.adjoint.map ∈ z.net.response (fun _ => false) :=
    hf ▸ (show K.adjoint.map ∈ z.net.response (z.flags ∅) from z.operate_mem _ _)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (z.net.response_clean hr)
  have he := LinearMap.congr_fun ha 1
  rw [LinearMap.smul_apply, pull_one _ z.net.ideal_tp, pull_one _ hk] at he
  let x : Wire A Q := fun _ => Classical.arbitrary Q
  have hv := congrFun (congrFun he x) x
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at hv
  rw [hv, one_smul] at ha
  exact map_of_pull ha.symm

theorem schedule_ideal {u : Script G A B} (ht : u.Timed) :
    (schedule u ht).net.ideal.map = u.ideal.map := by
  have he := map_of_pull (Net.timeline_spec (Script.place u le_rfl)
    ((Script.place_timed u le_rfl).mpr ht)).ideal
  rw [Script.place_ideal] at he
  exact he.symm

theorem unmarked [Nonempty Q] {u : Script G A B} (ht : u.Timed)
    (d : (schedule u ht).Fault ∅) :
    ((schedule u ht).operate ((schedule u ht).flags ∅) d).map = u.ideal.map :=
  (quiet_map _ d).trans (schedule_ideal ht)

theorem noise_exists (z : Rows G J A B) (f : J → Bool) : Nonempty (z.Noise f) := by
  induction z with
  | last => exact ⟨⟨KrausFamily.single 1, Coding.identity_tp _ _⟩⟩
  | cons _ _ _ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨⟨⟨KrausFamily.single 1, Coding.identity_tp _ _⟩, d⟩⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
