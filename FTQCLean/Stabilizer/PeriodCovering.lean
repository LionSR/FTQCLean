/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorPeriods
import FTQCLean.Symplectic.LowWeight

/-!
# Complementary covering forced by an error period

Let an error period cost at least `r > 0` errors to reproduce on the
checks supported inside a region. Then *every* syndrome of the checks
supported on its complement is realizable with at most `e - r` errors.
Apply the period twice, erasing the region after each application.
This reduces the weight budget for every radius-`e` error on the
complement. Successive reductions reach arbitrary syndromes.
-/

open Finset

namespace Symp

variable {ι K : Type*} [Fintype ι]

theorem weight_restrict_add_compl [Semiring K] [DecidableEq K] (A : Set ι)
    [DecidablePred (· ∈ A)] (p : Symp ι K) :
    weight (restrict A p) + weight (restrict Aᶜ p) = weight p := by
  rw [weight_eq_sum, weight_eq_sum, weight_eq_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ A <;> simp [h]

/-- If the syndrome ball has stopped growing, it covers all syndromes. -/
theorem cover_of_no_growth {U : Submodule F2 (Symp ι F2)} {A : Set ι} {r e : ℕ}
    (hr : 0 < r)
    (h : ∀ p, weight p ≤ e → ∃ q ∈ supported A, weight q + r ≤ e ∧ p - q ∈ dual U)
    (p : Symp ι F2) : ∃ q ∈ supported A, weight q + r ≤ e ∧ p - q ∈ dual U := by
  suffices hh : ∀ n, ∀ u : Symp ι F2, weight u ≤ n →
      ∃ q ∈ supported A, weight q + r ≤ e ∧ u - q ∈ dual U from hh _ p le_rfl
  intro n
  induction n with
  | zero => exact fun _ hu => h _ (hu.trans (Nat.zero_le _))
  | succ n ih =>
    intro u hu
    rw [add_comm] at hu
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_add_of_weight_le_add hu
    obtain ⟨c, _, hc, hc'⟩ := ih _ hb
    obtain ⟨q, hq, hw, hq'⟩ := h (a + c) ((weight_add_le _ _).trans (by omega))
    refine ⟨q, hq, hw, ?_⟩
    rw [show a + b - q = (a + c - q) + (b - c) by abel]
    exact (dual U).add_mem hq' hc'

end Symp

open Symp

namespace StabCode

variable {ι : Type*} [Fintype ι] {S : StabCode ι} {v x : Symp ι F2}
    {A : Set ι} {e r : ℕ}

/-- Stabilizer checks supported within a region. -/
def checksWithin (S : StabCode ι) (A : Set ι) : Submodule F2 (Symp ι F2) :=
  S.hat ⊓ supported A

private theorem shift_off
    (hv : v ∈ S.errorPeriods {P | P.weight ≤ e})
    (hc : ∀ w, w - v ∈ dual (S.checksWithin A) → r ≤ weight w)
    {p : Symp ι F2} (hp : weight p ≤ e) :
    ∃ q ∈ supported Aᶜ, weight q + r ≤ e ∧ p + v - q ∈ dual (S.checksWithin Aᶜ) := by
  classical
  have h₁ := weight_restrict_add_compl A p
  obtain ⟨q, hq, hh⟩ := mem_errorPeriods_weight_iff.1 hv (restrict Aᶜ p) (by omega)
  have hr : r ≤ weight (restrict A q) := by
    apply hc
    intro u hu
    have hz := hh u hu.1
    rw [map_sub, map_add, form_eq_zero_of_disjoint disjoint_compl_right hu.2
      (restrict_mem_supported _ _), zero_add, sub_eq_zero] at hz
    rw [map_sub, ← form_restrict_left, restrict_eq_self_iff.2 hu.2, ← hz, sub_self]
  refine ⟨restrict Aᶜ q, restrict_mem_supported _ _, ?_, ?_⟩
  · have h₂ := weight_restrict_add_compl A q
    omega
  · intro u hu
    have hz := hh u hu.1
    rw [map_sub, map_add, ← form_restrict_left, restrict_eq_self_iff.2 hu.2] at hz
    rwa [map_sub, map_add, ← form_restrict_left, restrict_eq_self_iff.2 hu.2]

/-- **Complementary covering.** No assumption on the choice of
generators, on their weight, or on commuting logical errors. -/
theorem cover_compl_of_period (hv : v ∈ S.errorPeriods {P | P.weight ≤ e}) (hr : 0 < r)
    (hc : ∀ w, w - v ∈ dual (S.checksWithin A) → r ≤ weight w) (p : Symp ι F2) :
    ∃ q ∈ supported Aᶜ, weight q + r ≤ e ∧ p - q ∈ dual (S.checksWithin Aᶜ) := by
  refine cover_of_no_growth hr (fun u hu => ?_) p
  obtain ⟨a, _, ha, ha'⟩ := shift_off hv hc hu
  obtain ⟨b, hb, hw, hb'⟩ := shift_off hv hc (p := a) (by omega)
  refine ⟨b, hb, hw, ?_⟩
  have h := (dual (S.checksWithin Aᶜ)).add_mem ha' hb'
  rwa [show u + v - a + (a + v - b) = u + (v + v) - b by abel,
    F2.vec_add_self, add_zero] at h

/-- In particular, deleting a check in passing to the largest seed
requires a strict covering bound outside its support. -/
theorem cover_compl_of_lost_check (hx : x ∈ S.checksWithin A)
    (hn : x ∉ (S.errorSeed {P | P.weight ≤ e}).hat) (p : Symp ι F2) :
    ∃ q ∈ supported Aᶜ, weight q < e ∧ p - q ∈ dual (S.checksWithin Aᶜ) := by
  rw [hat_errorSeed, mem_dual'] at hn
  push Not at hn
  obtain ⟨v, hv, hn⟩ := hn
  apply cover_compl_of_period hv Nat.one_pos _ p
  intro w hw
  by_contra! h
  have he := hw x hx
  rw [weight_eq_zero.1 (by omega : weight w = 0), map_sub, map_zero, sub_eq_zero] at he
  exact hn he.symm

end StabCode
