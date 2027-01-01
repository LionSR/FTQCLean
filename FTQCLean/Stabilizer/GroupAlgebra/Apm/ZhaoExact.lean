/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Erasure
import FTQCLean.Stabilizer.GroupAlgebra.Apm.ZhaoCert
import FTQCLean.Stabilizer.GroupAlgebra.Apm.ZhaoRank
import FTQCLean.Stabilizer.GroupAlgebra.Apm.ZhaoSearchSound
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle
import FTQCLean.Stabilizer.Hilbert.Detection

/-!
# A verified [[1152, 580, 12]] quantum LDPC code

New exact result for the `P = 96` code of Zhao et al.,
arXiv:2604.16209, Table A1. Both classical kernels have minimum
distance twelve. In each, a word of weight twelve acts nontrivially
on the encoded qubits. This proves equality for both logical
distances, for the stabilizer distance and for the distance defined
by arbitrary complex operators.
-/

open Matrix AllApm

namespace ApmZhaoTableA1

open Scan

theorem twelve_le_minDist_dual_C_X :
    (12 : ℕ∞) ≤ ClassicalCode.minDist (css.C_X.dual : Set (Site → F2)) := by
  rw [css, CSSCode.kasaiApm, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator]
  apply (LinearCode.natCast_le_minDist_iff _ (d := 12)).2
  intro v hv h0
  exact weight_ge_of_checked checked (LinearCode.mem_ofCheck.mp hv) h0

theorem twelve_le_minDist_dual_C_Z :
    (12 : ℕ∞) ≤ ClassicalCode.minDist (css.C_Z.dual : Set (Site → F2)) := by
  rw [css, CSSCode.kasaiApm, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator]
  apply (LinearCode.natCast_le_minDist_iff _ (d := 12)).2
  intro v hv h0
  rw [LinearCode.mem_ofCheck] at hv
  rw [← hammingNorm_comp_equiv swapSites v]
  apply weight_ge_of_checked checked
  · rw [swap_syndrome, hv]
    rfl
  · intro he
    exact h0 (funext fun i => by simpa using congrFun he (swapSites i))

theorem zDistance_eq : css.zDistance = 12 := by
  refine le_antisymm ?_ (twelve_le_minDist_dual_C_X.trans css.minDist_dual_le_zDistance)
  have h := CSSCode.zDistance_le_of_anticomm hx_mul_hz_transpose kasaiApmHZ_mulVec_logicalX
    kasaiApmHX_mulVec_logicalZ logicalX_dotProduct_logicalZ
  rw [hammingNorm_listInd (by decide)] at h
  rw [css, CSSCode.kasaiApm]
  exact h

theorem xDistance_eq : css.xDistance = 12 := by
  refine le_antisymm ?_ (twelve_le_minDist_dual_C_Z.trans css.minDist_dual_le_xDistance)
  have h := CSSCode.xDistance_le_of_anticomm hx_mul_hz_transpose kasaiApmHZ_mulVec_logicalX
    kasaiApmHX_mulVec_logicalZ logicalX_dotProduct_logicalZ
  rw [hammingNorm_listInd (by decide)] at h
  rw [css, CSSCode.kasaiApm]
  exact h

theorem minDist_dual_C_X_eq : ClassicalCode.minDist (css.C_X.dual : Set (Site → F2)) = 12 :=
  le_antisymm (css.minDist_dual_le_zDistance.trans_eq zDistance_eq) twelve_le_minDist_dual_C_X

theorem minDist_dual_C_Z_eq : ClassicalCode.minDist (css.C_Z.dual : Set (Site → F2)) = 12 :=
  le_antisymm (css.minDist_dual_le_xDistance.trans_eq xDistance_eq) twelve_le_minDist_dual_C_Z

/-- Exact distance for the `P = 96` code of arXiv:2604.16209, Table A1. -/
theorem distance_eq_twelve : css.toStabCode.distance = 12 := by
  rw [CSSCode.distance_toStabCode, xDistance_eq, zDistance_eq, min_self]

theorem distGE : css.toStabCode.DistGE 12 :=
  StabCode.le_distance_iff.mp distance_eq_twelve.ge

theorem codeSpace_distance :
    QCode.distance (X := fun _ : Site => F2) css.toStabCode.codeSpace = 12 :=
  css.toStabCode.distance_codeSpace.trans distance_eq_twelve

/-- The complex code space has dimension `2 ^ 580` and distance at least twelve. -/
theorem parameters :
    QCode.HasParams (X := fun _ : Site => F2) css.toStabCode.codeSpace (2 ^ 580) 12 := by
  have h := StabCode.hasParams_codeSpace distGE
  rw [numLogical_eq] at h
  exact h

private theorem distGE_iff (d : ℕ) :
    QCode.DistGE (X := fun _ : Site => F2) css.toStabCode.codeSpace d ↔ d ≤ 12 := by
  rw [← QCode.le_distance_iff, codeSpace_distance]
  exact_mod_cast Iff.rfl

/-- Exact correctable radius for arbitrary errors at unknown locations. -/
theorem corrects_iff (t : ℕ) :
    QCode.Corrects css.toStabCode.codeSpace
      (siteErrors (fun _ : Site => F2) t : Set (Matrix (Site → F2) (Site → F2) ℂ)) ↔ t ≤ 5 := by
  rw [← QCode.distGE_iff_corrects_siteErrors, distGE_iff]
  omega

/-- Exact correctable radius for flagged erasures, with one recovery for all sets. -/
theorem erasures_iff (t : ℕ) :
    QCode.Corrects css.toStabCode.codeSpace (erasureErrors (fun _ : Site => F2) t) ↔ t ≤ 11 := by
  rw [← QCode.distGE_succ_iff_corrects_erasureErrors, distGE_iff]
  omega

end ApmZhaoTableA1
