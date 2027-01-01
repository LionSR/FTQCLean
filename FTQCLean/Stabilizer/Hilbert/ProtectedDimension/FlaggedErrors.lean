/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.SilentPairs.LogicalFlags
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.ErrorProfile

/-!
# Exact invariance of coherent error spaces under flagged checks

Once the error radius reaches the number of slots, every flag
syndrome is reachable above every original error. The periods are
the inverse image of the original periods. Erasing the flagged
checks then leaves the error space itself unchanged, including all
relative phases between sectors.
-/

open Symp Symp.Repetition

namespace StabCode

variable {ι μ κ : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    [Fintype κ] [DecidableEq κ] {S : StabCode ι} {L : μ × κ → Symp ι F2}
    {T : StabCode (Site ι (Index μ κ))} {e q K : ℕ}

/-- All the new syndrome coordinates are periods. The other periods
are exactly those already present in the input. -/
theorem mem_errorPeriods_flagged (ht : T.hat = S.flaggedHat L) (he : Fintype.card μ ≤ e)
    {v : Symp (Site ι (Index μ κ)) F2} :
    v ∈ T.errorPeriods {P | P.weight ≤ e} ↔
      parity v ∈ S.errorPeriods {P | P.weight ≤ e} := by
  rw [mem_errorPeriods_weight_iff, mem_errorPeriods_weight_iff, ht]
  constructor
  · intro h p hp
    obtain ⟨u, hu, hh⟩ := h (first (Index μ κ) p) ((weight_first _).trans_le hp)
    refine ⟨parity u, (weight_parity_le _).trans hu, ?_⟩
    have hn := (mem_dual_flaggedHat.1 hh).1
    rwa [map_sub, map_add, parity_first] at hn
  · intro h p hp
    obtain ⟨u, hu, hh⟩ := h (parity p) ((weight_parity_le _).trans hp)
    obtain ⟨w, hw, hw', hf⟩ := exists_of_parity_form L he hu (fun j => form (p + v) (flag L j))
    refine ⟨w, hw, mem_dual_flaggedHat.2 ⟨?_, fun j => ?_⟩⟩
    · rwa [map_sub, map_add, hw']
    · rw [map_sub, LinearMap.sub_apply, hf, sub_self]

/-- The maximal input space after adding the flags has precisely
the repeated checks of the original maximal input space. -/
theorem hat_errorSeed_flagged (ht : T.hat = S.flaggedHat L) (he : Fintype.card μ ≤ e) :
    (T.errorSeed {P | P.weight ≤ e}).hat =
      (S.errorSeed {P | P.weight ≤ e}).hat.map (lift (Index μ κ)) := by
  rw [hat_errorSeed, hat_errorSeed]
  conv_rhs => rw [← dual_dual ((dual _).map _)]
  congr 1
  ext v
  rw [mem_dual_map, dual_dual, mem_errorPeriods_flagged ht he]

-- Equality on the full register tests equality of functions on the bit strings.
set_option synthInstance.maxSize 512

variable [DecidableEq ι]

/-- **Exact deletion of all flagged checks.** The equality holds
on the same register, with the inherited signs of the other checks. -/
theorem errorSpace_flagged (ht : T.hat = S.flaggedHat L) (he : Fintype.card μ ≤ e) :
    T.errorSpace e = (T.restrictHat (S.hat.map (lift (Index μ κ)))).errorSpace e := by
  let R := T.restrictHat (S.hat.map (lift (Index μ κ)))
  have hr : R ≤ T := T.restrictHat_le _
  have hl : T.errorSeed {P | P.weight ≤ e} ≤ R := by
    intro P hp
    refine ⟨T.errorSeed_le _ hp, ?_⟩
    have h := toSymp_mem_hat hp
    rw [hat_errorSeed_flagged ht he] at h
    exact Submodule.map_mono (hat_mono (S.errorSeed_le _)) h
  refine le_antisymm ?_ ?_
  · rw [errorSpace_eq_noiseBall, errorSpace_eq_noiseBall]
    exact (QCode.noiseBall_gc e).monotone_l (codeSpace_anti hr)
  · rw [errorSpace_eq_errorSpan, errorSpace_eq_errorSpan, errorSpan_le_iff_le_errorSeed]
    exact codeSpace_anti hl

/-- **Exact transfer at every local weight.** The additional checks
do not change the protected profile of any of these coherent balls. -/
theorem protects_errorSpace_flagged_iff (ht : T.hat = S.flaggedHat L)
    (he : Fintype.card μ ≤ e) (hm : 2 ≤ 2 * e + q) (hq : 0 < q) :
    (T.errorSpace e).Protects q K ↔ (S.errorSpace e).Protects q K := by
  rw [protects_errorSpace_iff_seed hq, protects_errorSpace_iff_seed hq,
    distanceQubits_of_repeat (hat_errorSeed_flagged ht he) hm]

/-- **Different protected profiles, identical coherent error spaces.**
Adding one independent check per bit per slot can remove every protected
pair, even when every ball from the indicated radius on stays unchanged. -/
theorem exists_equal_errorSpaces (S : StabCode ι)
    (hc : S.numLogical ≤ Fintype.card μ * Fintype.card κ) :
    ∃ T R : StabCode (Site ι (Index μ κ)), R ≤ T ∧
      T.rank = R.rank + Fintype.card μ * Fintype.card κ ∧
      (∀ m, 2 ≤ m → R.distanceQubits m = S.distanceQubits m) ∧
      (∀ m, 3 ≤ m → Fintype.card μ + 2 ≤ m → T.distanceQubits m = 0) ∧
      (∀ e, Fintype.card μ ≤ e → T.errorSpace e = R.errorSpace e) ∧
      (∀ e q K, Fintype.card μ ≤ e → 2 ≤ 2 * e + q → 0 < q →
        ((T.errorSpace e).Protects q K ↔ (S.errorSpace e).Protects q K)) := by
  obtain ⟨L, T, ht, hzero⟩ := S.exists_flagged_zero hc
  let R := T.restrictHat (S.hat.map (lift (Index μ κ)))
  have hr : R.hat = S.hat.map (lift (Index μ κ)) :=
    hat_restrictHat (by rw [ht]; exact le_sup_left)
  refine ⟨T, R, T.restrictHat_le _, ?_, fun _ hm => distanceQubits_of_repeat hr hm,
    hzero, fun _ he => errorSpace_flagged ht he,
    fun _ _ _ he hm hq => protects_errorSpace_flagged_iff ht he hm hq⟩
  rw [rank, ht, finrank_flaggedHat, rank, rank, hr,
    ← (Submodule.equivMapOfInjective _ lift_injective _).finrank_eq]

end StabCode
