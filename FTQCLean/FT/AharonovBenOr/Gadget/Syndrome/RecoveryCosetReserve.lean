/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PrivateReports

/-!
# True error radii and compiled reserve selection

The compiled decision compares the minimum weight in the reported
coset with the radius. The weight of the historical error is a
separate hypothesis. The distinction applies even with perfect
syndrome targets and a clean compiled tail.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.RecoveryCosetReserve

open FeedbackGate

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p

omit [DecidableEq I] in
/-- The selected error word depends on the coset, not its representative. -/
theorem leader_eq_of_sub_mem (C : LinearCode (ZMod p) I) {v w : W} (h : v - w ∈ C) :
    correctionLeader C v = correctionLeader C w := by
  have hc : correctionCheck C *ᵥ v = correctionCheck C *ᵥ w := by
    rwa [← correctionCheck_code C, LinearCode.sub_mem_ofCheck_iff] at h
  simp only [correctionLeader, hc]

omit [DecidableEq I] in
theorem leader_weight_le (C : LinearCode (ZMod p) I) {r e : W} (h : r - e ∈ C) :
    hammingNorm (correctionLeader C r) ≤ hammingNorm e := by
  rw [leader_eq_of_sub_mem C h]
  exact LinearCode.hammingNorm_minWeightDecoder_le (H := correctionCheck C) rfl

omit [DecidableEq I] in
/-- Acceptance is exactly the existence of a nearby codeword. -/
theorem leader_within_iff (C : LinearCode (ZMod p) I) (q : ℕ) (r : W) :
    hammingNorm (correctionLeader C r) ≤ q ↔
      ∃ v ∈ C, hammingNorm (r - v) ≤ q := by
  constructor
  · intro h
    exact ⟨r - correctionLeader C r, correctionLeader_same_coset C r, by
      rwa [show r - (r - correctionLeader C r) = correctionLeader C r by abel]⟩
  · rintro ⟨v, hv, hdist⟩
    exact (leader_weight_le C (r := r) (e := r - v)
      ((show r - (r - v) = v by abel).symm ▸ hv)).trans hdist

omit [DecidableEq I] in
/-- A nonzero residual belongs to the code, even when it acts as a
nontrivial logical translation on the data. -/
theorem residual_mem (C : LinearCode (ZMod p) I) {r e : W} (h : r - e ∈ C) :
    e - correctionLeader C r ∈ C := by
  rw [show e - correctionLeader C r = (r - correctionLeader C r) - (r - e) by abel]
  exact C.sub_mem (correctionLeader_same_coset C r) h

omit [DecidableEq I] in
theorem accepted_nonzero_residual_bound (C : LinearCode (ZMod p) I) {D q : ℕ}
    (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) {r e : W}
    (h : r - e ∈ C) (ha : hammingNorm (correctionLeader C r) ≤ q)
    (hne : e ≠ correctionLeader C r) :
    D ≤ hammingNorm e + q := by
  have hv : e - correctionLeader C r ∈ C.toAddSubgroup := residual_mem C h
  have hmin := (ClassicalCode.natCast_le_minDist_addSubgroup_iff C.toAddSubgroup).mp hD
    (e - correctionLeader C r) hv (sub_ne_zero.mpr hne)
  exact hmin.trans ((hammingNorm_sub_le e (correctionLeader C r)).trans (Nat.add_le_add_left ha _))

omit [DecidableEq I] in
/-- Within the strict separation bound, any accepted shift really
equals the reconstructed leader. No inference is made outside it. -/
theorem accepted_eq_error (C : LinearCode (ZMod p) I) {D q : ℕ}
    (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) {r e : W}
    (h : r - e ∈ C) (ha : hammingNorm (correctionLeader C r) ≤ q)
    (hb : hammingNorm e + q < D) : correctionLeader C r = e := by
  by_contra hn
  exact (Nat.not_lt_of_ge (accepted_nonzero_residual_bound C hD h ha (fun h => hn h.symm))) hb

omit [DecidableEq I] in
/-- A thin shell beyond q is guaranteed to flag only when it is
strictly separated from every other codeword's accepting ball. -/
theorem reject_of_separated (C : LinearCode (ZMod p) I) {D q : ℕ}
    (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) {r e : W}
    (h : r - e ∈ C) (he : q < hammingNorm e) (hb : hammingNorm e + q < D) :
    q < hammingNorm (correctionLeader C r) := by
  by_contra! hle
  exact (Nat.not_lt_of_ge (accepted_eq_error C hD h hle hb ▸ hle)) he

omit [DecidableEq I] in
/-- Minimum-distance boundary collision. A short error and a
different physical error with the same coset give the same reports. -/
theorem accepted_collision (C : LinearCode (ZMod p) I) {q : ℕ} {v e ℓ : W}
    (hv : v ∈ C) (hv0 : v ≠ 0) (h : e = v + ℓ)
    (hℓ : hammingNorm ℓ ≤ q)
    (hq : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) :
    correctionLeader C e = ℓ ∧ e - correctionLeader C e = v ∧ q < hammingNorm e := by
  have hcos : e - ℓ = v := by rw [h, add_sub_cancel_right]
  have hdist : ((2 * hammingNorm ℓ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) :=
    (show ((2 * hammingNorm ℓ + 1 : ℕ) : ℕ∞) ≤ ((2 * q + 1 : ℕ) : ℕ∞) by
      exact_mod_cast (show 2 * hammingNorm ℓ + 1 ≤ 2 * q + 1 by omega)).trans hq
  have hleader := correctionLeader_eq_error C e ℓ (hcos.symm ▸ hv) hdist
  exact ⟨hleader, by rw [hleader, hcos], by
    by_contra! hle
    have hr := accepted_eq_error C hq (r := e) (e := e) (by simp)
      (hleader.symm ▸ hℓ) (by omega)
    exact hv0 (by rw [← hcos, ← hleader, hr, sub_self])⟩

/-- Clean raw copies can report different codewords, but a common
physical shift gives all lanes the same coset leader. The result
states the actual compiled output, including the reserve exchange. -/
theorem compiled_common_coset (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order) (x e b : W)
    (raw : I → W) (hraw : ∀ j, raw j - e ∈ C) :
    let y := schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x + e, b), raw))
    let l := correctionLeader C e
    ∀ j, y (PrivateReports.recoverySites (j, .data)) =
      if q < hammingNorm l then b j else x j + (e j - l j) := by
  intro y l j
  let input := RepeatedExtraction.wordBasis.symm (x + e, raw)
  let coord := RepeatedExtraction.coordinateInputs C q input b
  have ht := congrFun (PrivateReports.reportAndUse_terminal C q order hn hall input b)
    (j, CoordinateRecovery.Port.data)
  change y (PrivateReports.recoverySites (j, .data)) =
    schedulePerm (CoordinateRecovery.recoverySchedule order) coord (j, .data) at ht
  rw [ht, CoordinateRecovery.recoverySchedule_apply order hn j (hall j)]
  have heq : correctionLeader C (fun i => input (some j, i)) = l :=
    leader_eq_of_sub_mem C (hraw j)
  have hw : coord (j, .work) = 0 := rfl
  by_cases h : q < hammingNorm l
  · have hr : coord (j, .reject) = 1 := by
      change (if q < hammingNorm (correctionLeader C (fun i => input (some j, i))) 
        then 1 else 0) = 1
      rw [heq, ite_eq_left h]
    rw [CoordinateRecovery.laneSchedule_reject j coord hr hw, Function.update_of_ne (by simp :
      (j, CoordinateRecovery.Port.data) ≠ (j, CoordinateRecovery.Port.replacement)),
      Function.update_self, ite_eq_left h]
    rfl
  · have hr : coord (j, .reject) = 0 := by
      change (if q < hammingNorm (correctionLeader C (fun i => input (some j, i))) 
        then 1 else 0) = 0
      rw [heq, ite_eq_right h]
    rw [CoordinateRecovery.laneSchedule_accept j coord hr hw, Function.update_self, ite_eq_right h]
    change (x j + e j) + -correctionLeader C (fun i => input (some j, i)) j = _
    rw [heq]
    abel

/-- In the separated shell the clean physical bank really swaps in
the reserve. This never infers rejection from large true weight alone. -/
theorem compiled_reserve_of_separated (C : LinearCode (ZMod p) I) {D q : ℕ}
    (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order) (x e b : W)
    (raw : I → W) (hraw : ∀ j, raw j - e ∈ C)
    (he : q < hammingNorm e) (hsep : hammingNorm e + q < D) (j : I) :
    schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x + e, b), raw))
      (PrivateReports.recoverySites (j, .data)) = b j := by
  have hr := reject_of_separated C hD (r := e) (e := e) (by simp) he hsep
  exact (compiled_common_coset C q order hn hall x e b raw hraw j).trans (ite_eq_left hr)

/-- The accepted collision propagates through the implemented tail.
It gives an accepted code translation, not a reserve or a certified
identity on the encoded information. -/
theorem compiled_accepted_collision (C : LinearCode (ZMod p) I) {q : ℕ}
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order) (x e b : W)
    (raw : I → W) (hraw : ∀ j, raw j - e ∈ C) {v ℓ : W}
    (hv : v ∈ C) (hv0 : v ≠ 0) (h : e = v + ℓ)
    (hℓ : hammingNorm ℓ ≤ q)
    (hq : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W)) (j : I) :
    schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x + e, b), raw)) (PrivateReports.recoverySites (j, .data)) =
      x j + v j := by
  obtain ⟨hl, hv', _⟩ := accepted_collision C hv hv0 h hℓ hq
  refine (compiled_common_coset C q order hn hall x e b raw hraw j).trans ?_
  rw [ite_eq_right (not_lt.mpr (hl.symm ▸ hℓ))]
  exact congrArg (fun w : W => x j + w j) hv'

end FTQCLean.AharonovBenOr.RecoveryCosetReserve
