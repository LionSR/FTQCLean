/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Syndrome

/-!
# Translation periods of a Pauli error set modulo the normalizer

Let `D` be any set of Pauli errors. Its represented syndromes can
have nonzero periods, i.e. translations preserving that set. They form
a binary subspace after pulling back along the syndrome map. Keeping
only the stabilizers commuting with all such periods gives the largest
seed code with the same span of errors, as proved in the Hilbert bridge.
-/

open Symp Pauli

namespace StabCode

variable {ι κ : Type*} [Fintype ι] {G : κ → Pauli ι} {S : StabCode ι}
    {D : Set (Pauli ι)}

/-- All translations preserving the errors modulo normalizer elements.
This definition requires no choice of generators. -/
def errorPeriods (S : StabCode ι) (D : Set (Pauli ι)) : Submodule F2 (Symp ι F2) where
  carrier := {v | ∀ E ∈ D, ∃ F ∈ D, E.toSymp + v - F.toSymp ∈ dual S.hat}
  zero_mem' := fun E he => ⟨E, he, by simp⟩
  add_mem' := by
    intro v w hv hw E he
    obtain ⟨P, hp, hP⟩ := hv E he
    obtain ⟨F, hf, hF⟩ := hw P hp
    refine ⟨F, hf, ?_⟩
    rw [show E.toSymp + (v + w) - F.toSymp =
      (E.toSymp + v - P.toSymp) + (P.toSymp + w - F.toSymp) by abel]
    exact (dual S.hat).add_mem hP hF
  smul_mem' := by
    intro a v hv
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · rw [zero_smul]
      exact fun E he => ⟨E, he, by simp⟩
    · rwa [one_smul]

theorem dual_hat_le_errorPeriods (S : StabCode ι) (D : Set (Pauli ι)) :
    dual S.hat ≤ S.errorPeriods D :=
  fun _ hv E he => ⟨E, he, by rwa [add_sub_cancel_left]⟩

/-- On a generating family these are precisely the Pauli classes
whose syndromes are periods of the represented list. -/
theorem IsGeneratedBy.mem_errorPeriods_iff (hG : S.IsGeneratedBy G) (P : Pauli ι) :
    P.toSymp ∈ S.errorPeriods D ↔
      ∀ E ∈ D, ∃ F ∈ D, syndrome G F = syndrome G (E * P) := by
  simp only [hG.syndrome_eq_iff, mem_normalizer_iff_toSymp, GenPauli.toSymp_mul,
    GenPauli.toSymp_inv, neg_add_eq_sub]
  rfl

/-- The same membership criterion on binary classes for an error ball. -/
theorem mem_errorPeriods_weight_iff {e : ℕ} {v : Symp ι F2} :
    v ∈ S.errorPeriods {P : Pauli ι | P.weight ≤ e} ↔
      ∀ p, weight p ≤ e → ∃ q, weight q ≤ e ∧ p + v - q ∈ dual S.hat := by
  constructor
  · intro h p hp
    obtain ⟨P, rfl⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) p
    obtain ⟨Q, hq, hh⟩ := h P hp
    exact ⟨Q.toSymp, hq, hh⟩
  · intro h P hp
    obtain ⟨q, hq, hh⟩ := h P.toSymp hp
    obtain ⟨Q, rfl⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) q
    exact ⟨Q, hq, hh⟩

/-- Keep exactly the checks in a specified subspace, with their signs. -/
def restrictHat (S : StabCode ι) (U : Submodule F2 (Symp ι F2)) : StabCode ι where
  toSubgroup :=
    { carrier := {P | P ∈ S ∧ P.toSymp ∈ U}
      one_mem' := ⟨one_mem _, by simp⟩
      mul_mem' := fun hp hq =>
        ⟨mul_mem hp.1 hq.1, by rw [GenPauli.toSymp_mul]; exact Submodule.add_mem _ hp.2 hq.2⟩
      inv_mem' := fun hp =>
        ⟨inv_mem hp.1, by rw [GenPauli.toSymp_inv]; exact Submodule.neg_mem _ hp.2⟩ }
  neg_one_notMem' := fun h => S.neg_one_notMem h.1

theorem restrictHat_le (S : StabCode ι) (U : Submodule F2 (Symp ι F2)) :
    S.restrictHat U ≤ S := fun _ hp => hp.1

theorem hat_restrictHat {U : Submodule F2 (Symp ι F2)} (h : U ≤ S.hat) :
    (S.restrictHat U).hat = U := by
  apply le_antisymm
  · rintro _ ⟨_, hp, rfl⟩
    exact hp.2
  · intro v hv
    obtain ⟨P, hp, rfl⟩ := mem_hat.1 (h hv)
    exact toSymp_mem_hat (P := P) ⟨hp, hv⟩

/-- Delete every stabilizer which can distinguish a period from zero. -/
def errorSeed (S : StabCode ι) (D : Set (Pauli ι)) : StabCode ι :=
  S.restrictHat (dual (S.errorPeriods D))

theorem errorSeed_le (S : StabCode ι) (D : Set (Pauli ι)) : S.errorSeed D ≤ S :=
  S.restrictHat_le _

theorem hat_errorSeed (S : StabCode ι) (D : Set (Pauli ι)) :
    (S.errorSeed D).hat = dual (S.errorPeriods D) := by
  apply hat_restrictHat
  simpa only [dual_dual] using dual_le_dual (S.dual_hat_le_errorPeriods D)

theorem mem_normalizer_errorSeed {P : Pauli ι} :
    P ∈ (S.errorSeed D).normalizer ↔ P.toSymp ∈ S.errorPeriods D := by
  rw [mem_normalizer_iff_toSymp, hat_errorSeed, dual_dual]

theorem errorSeed_eq_self_iff :
    S.errorSeed D = S ↔ S.errorPeriods D = dual S.hat := by
  constructor
  · intro h
    conv_lhs => rw [← dual_dual (S.errorPeriods D), ← hat_errorSeed, h]
  · intro h
    apply eq_of_le_of_hat_le (S.errorSeed_le D)
    rw [hat_errorSeed, h, dual_dual]

end StabCode
