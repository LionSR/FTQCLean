/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.AdaptiveRestart
import FTQCLean.FT.Noise.Models.LocalStochastic

/-!
# Restarting a verified resource factory

For each reached attempt, a conditional fault-path law and the two
disjoint record events (rejection and undetected bad acceptance) determine
the restart rates. Record probabilities can be fractional even when
the set of faulty locations is fixed. Witnesses here are sets of
physical locations, not the weight of the final error frame.

This is the classical probability interface. It does not derive the
conditional laws from a Hamiltonian noise model or assert that accepting
a coherently faulty output is a classical event independently of the
instrument and its certificate.
-/

open Finset

namespace FTQCLean

variable {Loc : Type} [Fintype Loc] [DecidableEq Loc]

/-- The probability data for one reached factory attempt. A disjoint mass
for good acceptance is implicit. `weight` includes the mixture over the
previous rejection records conditioned on reaching this attempt. -/
structure VerifiedAttempt (Loc : Type) [Fintype Loc] [DecidableEq Loc] where
  weight : Finset Loc → ℝ
  rates : Loc → ℝ
  stochastic : IsLocalStochastic weight rates
  rejectGivenFaults : Finset Loc → ℝ
  badGivenFaults : Finset Loc → ℝ
  reject_nonneg : ∀ F, 0 ≤ rejectGivenFaults F
  bad_nonneg : ∀ F, 0 ≤ badGivenFaults F
  disjoint_mass : ∀ F, rejectGivenFaults F + badGivenFaults F ≤ 1

namespace VerifiedAttempt

variable (a : VerifiedAttempt Loc)

def rejectionMass : ℝ := ∑ F, a.weight F * a.rejectGivenFaults F

def badMass : ℝ := ∑ F, a.weight F * a.badGivenFaults F

theorem rejectionMass_nonneg : 0 ≤ a.rejectionMass :=
  sum_nonneg fun F _ => mul_nonneg (a.stochastic.nonneg F) (a.reject_nonneg F)

theorem badMass_nonneg : 0 ≤ a.badMass :=
  sum_nonneg fun F _ => mul_nonneg (a.stochastic.nonneg F) (a.bad_nonneg F)

theorem rejection_add_bad_le_one : a.rejectionMass + a.badMass ≤ 1 := by
  rw [rejectionMass, badMass, ← sum_add_distrib, ← a.stochastic.sum_eq_one]
  refine sum_le_sum fun F _ => ?_
  rw [← mul_add]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (a.disjoint_mass F) (a.stochastic.nonneg F)

/-- The probability of a fractional event is at most the mass of any set
containing its positive support. -/
theorem mass_le_support {event : Finset Loc → ℝ} (hunit : ∀ F, event F ≤ 1)
    (E : Finset Loc → Prop) [DecidablePred E] (hs : ∀ F, 0 < event F → E F) :
    ∑ F, a.weight F * event F ≤ ∑ F with E F, a.weight F := by
  rw [sum_filter]
  apply sum_le_sum
  intro F _
  by_cases h : E F
  · rw [ite_eq_left h]
    exact mul_le_of_le_one_right (a.stochastic.nonneg F) (hunit F)
  · rw [ite_eq_right h]
    exact mul_nonpos_of_nonneg_of_nonpos (a.stochastic.nonneg F)
      (le_of_not_gt fun hpos => h (hs F hpos))

/-- A weighted event can be bounded through a fault-set witness of its
support. Its conditional probability need not be an indicator. -/
theorem mass_le_witnessBudget {event : Finset Loc → ℝ}
    (hunit : ∀ F, event F ≤ 1) (witnesses : Finset (Finset Loc))
    (hw : ∀ F, 0 < event F → ∃ S ∈ witnesses, S ⊆ F) :
    ∑ F, a.weight F * event F ≤ ∑ S ∈ witnesses, ∏ l ∈ S, a.rates l := by
  classical
  exact (a.mass_le_support hunit (fun F => 0 < event F) (fun _ h => h)).trans
    (a.stochastic.sum_le_sum_of_exists_subset _ witnesses hw)

theorem rejectionMass_le_witnessBudget (witnesses : Finset (Finset Loc))
    (hw : ∀ F, 0 < a.rejectGivenFaults F → ∃ S ∈ witnesses, S ⊆ F) :
    a.rejectionMass ≤ ∑ S ∈ witnesses, ∏ l ∈ S, a.rates l :=
  a.mass_le_witnessBudget (fun F => by linarith [a.bad_nonneg F, a.disjoint_mass F])
    witnesses hw

theorem badMass_le_witnessBudget (witnesses : Finset (Finset Loc))
    (hw : ∀ F, 0 < a.badGivenFaults F → ∃ S ∈ witnesses, S ⊆ F) :
    a.badMass ≤ ∑ S ∈ witnesses, ∏ l ∈ S, a.rates l :=
  a.mass_le_witnessBudget (fun F => by linarith [a.reject_nonneg F, a.disjoint_mass F])
    witnesses hw

/-- The physical attempt need not have the same gates or fault paths after
each rejection. The present uniform location type can represent unused
locations with zero fault rate. -/
def restart (attempt : ℕ → VerifiedAttempt Loc) : RestartRates where
  reject i := (attempt i).rejectionMass
  acceptBad i := (attempt i).badMass
  reject_nonneg i := (attempt i).rejectionMass_nonneg
  acceptBad_nonneg i := (attempt i).badMass_nonneg
  reject_add_acceptBad_le_one i := (attempt i).rejection_add_bad_le_one

/-- Cap-adjusted failure based on two potentially different location-witness
families. The rejection witness may require only one fault even when every
bad acceptance requires at least two faults. Uniform bounds on the two
families are enough; their identities can change with the attempt index. -/
theorem restart_capped_failure (attempt : ℕ → VerifiedAttempt Loc)
    (rej bad : ℕ → Finset (Finset Loc)) {q b : ℝ}
    (hq0 : 0 ≤ q) (hq : q < 1) (hb : 0 ≤ b)
    (hRej : ∀ i F, 0 < (attempt i).rejectGivenFaults F → ∃ S ∈ rej i, S ⊆ F)
    (hBad : ∀ i F, 0 < (attempt i).badGivenFaults F → ∃ S ∈ bad i, S ⊆ F)
    (hRejBudget : ∀ i, ∑ S ∈ rej i, ∏ l ∈ S, (attempt i).rates l ≤ q)
    (hBadBudget : ∀ i, ∑ S ∈ bad i, ∏ l ∈ S, (attempt i).rates l ≤ b)
    (n : ℕ) :
    (restart attempt).bad n + (restart attempt).reach n ≤ b / (1 - q) + q ^ n := by
  exact (restart attempt).capped_failure_le hq0 hq hb
    (fun i => ((attempt i).rejectionMass_le_witnessBudget _ (hRej i)).trans (hRejBudget i))
    (fun i => ((attempt i).badMass_le_witnessBudget _ (hBad i)).trans (hBadBudget i))
    n

/-- Counting physical faults yields a useful factory bound when no-fault
attempts cannot reject and up to `t` faults cannot produce a bad acceptance.
The two premises are separate so a verification gadget may legitimately
reject on a single fault. This does not require independence of attempts. -/
theorem restart_capped_failure_of_fault_count
    (attempt : ℕ → VerifiedAttempt Loc) (R : Finset Loc) (t : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hq : (R.card : ℝ) * p < 1)
    (hr : ∀ i l, l ∈ R → (attempt i).rates l ≤ p)
    (hRej : ∀ i F, 0 < (attempt i).rejectGivenFaults F → 0 < (F ∩ R).card)
    (hBad : ∀ i F, 0 < (attempt i).badGivenFaults F → t < (F ∩ R).card)
    (n : ℕ) :
    (restart attempt).bad n + (restart attempt).reach n ≤
      ((R.card.choose (t + 1) : ℝ) * p ^ (t + 1)) / (1 - (R.card : ℝ) * p) +
        ((R.card : ℝ) * p) ^ n := by
  apply (restart attempt).capped_failure_le (by positivity) hq (by positivity) ?_ ?_ n
  · intro i
    have hunit : ∀ F, (attempt i).rejectGivenFaults F ≤ 1 :=
      fun F => by linarith [(attempt i).bad_nonneg F, (attempt i).disjoint_mass F]
    exact ((attempt i).mass_le_support hunit _ (hRej i)).trans
      (by simpa using (attempt i).stochastic.sum_card_inter_le R 0 (hr i))
  · intro i
    have hunit : ∀ F, (attempt i).badGivenFaults F ≤ 1 :=
      fun F => by linarith [(attempt i).reject_nonneg F, (attempt i).disjoint_mass F]
    exact ((attempt i).mass_le_support hunit _ (hBad i)).trans
      ((attempt i).stochastic.sum_card_inter_le R t (hr i))

end VerifiedAttempt
end FTQCLean
