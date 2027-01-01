/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic
import Mathlib.Tactic.Linarith

/-!
# Unbounded postselection has no threshold under correlated local stochastic noise

A postselected circuit accepts or rejects each run; the adversary of the local stochastic noise
model chooses which faults occur, with correlations, subject only to
`Prob(every location of S is faulty) ≤ ε ^ #S` (`IsLocalStochastic`). Suppose the circuit has

* a set `D` of locations at each of which a single fault is certainly rejected (for instance flips
  of verification outcomes whose ideal values are deterministic), with `1 ≤ ε #D`, and
* a set `F` of locations, disjoint from `D`, at which faults give an accepted run that fails (for
  instance a logical operator applied to the output after the last check).

Then the noise that faults exactly `F` with probability `ε ^ #F`, and otherwise exactly one
location of `D` chosen uniformly, is local stochastic with rate `ε`, and every accepted run fails:
`Prob(fail | accept) = 1` (`CorrelatedPostselection.exists_fail_given_accept`). Accepted runs
occur, with probability `ε ^ #F > 0`.

So a postselected simulation whose rejecting part grows without bound (concatenated or extreme
postselection: the level-`k` preparations of Aliferis, Gottesman and Preskill, quant-ph/0703264,
or Knill's `C4/C6` scheme) has no accuracy threshold for local stochastic noise, however small
`ε`: once `#D ≥ 1 / ε` the conditional failure probability is `1`. This is why Aliferis, Gottesman
and Preskill prove their postselected threshold only for independent noise with a restriction on
the communication between good gates (quant-ph/0703264, Section 4.2); they say so informally in
Sections 2 and 3 ("conspiring adversaries could boost substantially the probability (conditioned
on global acceptance) of a particular fault path"). We did not find the construction written
elsewhere; it is elementary.

For bounded postselection the situation is different: with `#D < 1 / ε` the construction is not
available, and if the ideal circuit is accepted, local stochastic noise gives
`Prob(accept) ≥ Prob(no fault) ≥ 1 - ε L` on `L` locations (not restated here; it is
`IsLocalStochastic.sum_nonempty_le`). For coherent noise see
`FTQCLean.FT.Postselection.CoherentAcceptance`.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, quant-ph/0703264, Sections 2-4; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (2026 draft), Section 14.1 (local stochastic noise).
-/

open Finset

namespace CorrelatedPostselection

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

/-- The adversarial law: the fault path `F` with probability `ε ^ #F`, and each singleton `{l}`,
`l ∈ D`, with probability `(1 - ε ^ #F) / #D`. -/
noncomputable def advLaw (D F : Finset Loc) (ε : ℝ) (Φ : Finset Loc) : ℝ :=
  (if Φ = F then ε ^ #F else 0) + ∑ l ∈ D, if Φ = {l} then (1 - ε ^ #F) / #D else 0

theorem sum_superset_advLaw (D F S : Finset Loc) (ε : ℝ) :
    ∑ Φ with S ⊆ Φ, advLaw D F ε Φ =
      (if S ⊆ F then ε ^ #F else 0) + ∑ l ∈ D, if S ⊆ {l} then (1 - ε ^ #F) / #D else 0 := by
  simp only [advLaw, sum_add_distrib]
  rw [sum_comm]
  congr 1
  · rw [sum_ite_eq']
    simp
  · refine sum_congr rfl fun l _ => ?_
    rw [sum_ite_eq']
    simp

theorem sum_advLaw {D F : Finset Loc} (hD : D.Nonempty) (ε : ℝ) :
    ∑ Φ, advLaw D F ε Φ = 1 := by
  have h := sum_superset_advLaw D F ∅ ε
  simp only [empty_subset, filter_true, ite_true, sum_const, nsmul_eq_mul] at h
  rw [h, mul_div_cancel₀ _ (by exact_mod_cast hD.card_pos.ne')]
  ring

/-- The adversarial law is local stochastic with rate `ε`. -/
theorem isLocalStochastic_advLaw {D F : Finset Loc} (hDF : Disjoint D F) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hD : 1 ≤ ε * #D) : IsLocalStochastic (advLaw D F ε) fun _ => ε := by
  have hDpos : 0 < (#D : ℝ) := by
    by_contra h
    have h0 : (#D : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hD
    linarith
  have hD' : D.Nonempty := card_pos.1 (by exact_mod_cast hDpos)
  have hpow1 : ε ^ #F ≤ 1 := pow_le_one₀ hε0 hε1
  have hc0 : 0 ≤ (1 - ε ^ #F) / #D := div_nonneg (by linarith) hDpos.le
  have hcε : (1 - ε ^ #F) / #D ≤ ε := by
    rw [div_le_iff₀ hDpos]
    nlinarith [pow_nonneg hε0 #F]
  refine ⟨fun Φ => ?_, sum_advLaw hD' ε, fun S => ?_⟩
  · unfold advLaw
    refine add_nonneg ?_ (sum_nonneg fun l _ => ?_) <;> split_ifs <;>
      first | exact le_rfl | exact pow_nonneg hε0 _ | exact hc0
  · rw [sum_superset_advLaw, prod_const]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [empty_subset, ite_true, sum_const, nsmul_eq_mul, card_empty, pow_zero]
      rw [mul_div_cancel₀ _ hDpos.ne']
      linarith
    · by_cases hSF : S ⊆ F
      · -- `S ⊆ F` is disjoint from `D`, so no singleton of `D` contains `S`
        have h2 : ∑ l ∈ D, (if S ⊆ {l} then (1 - ε ^ #F) / #D else 0) = 0 := by
          refine sum_eq_zero fun l hl => ?_
          rw [ite_eq_right]
          intro hSl
          obtain ⟨a, ha⟩ := hS
          have hal : a = l := mem_singleton.1 (hSl ha)
          exact disjoint_left.1 hDF hl (hal ▸ hSF ha)
        rw [ite_eq_left hSF, h2, add_zero]
        exact pow_le_pow_of_le_one hε0 hε1 (card_le_card hSF)
      · rw [ite_eq_right hSF, zero_add]
        rcases Nat.lt_or_ge 1 #S with h2 | h1
        · rw [sum_eq_zero fun l _ => ite_eq_right fun hSl => by
            have := card_le_card hSl
            rw [card_singleton] at this
            omega]
          exact pow_nonneg hε0 _
        · have hS1 : #S = 1 := le_antisymm h1 (card_pos.2 hS)
          obtain ⟨a, rfl⟩ := card_eq_one.1 hS1
          rw [card_singleton, pow_one]
          calc ∑ l ∈ D, (if {a} ⊆ ({l} : Finset Loc) then (1 - ε ^ #F) / #D else 0)
              ≤ ∑ l ∈ D, (if l = a then (1 - ε ^ #F) / #D else 0) := by
                refine sum_le_sum fun l _ => ?_
                simp only [singleton_subset_iff, mem_singleton]
                split_ifs <;> first | exact le_rfl | omega | (subst_vars; simp_all)
            _ ≤ (1 - ε ^ #F) / #D := by
                rw [sum_ite_eq']
                split_ifs
                · exact le_rfl
                · exact hc0
            _ ≤ ε := hcε

/-- **Unbounded postselection has no threshold under correlated local stochastic noise**
(the informal remark of Aliferis, Gottesman and Preskill, quant-ph/0703264, Sections 2-3, made
precise). Let `Acc` and `Fail` be the accepted and the failing fault paths of a postselected
circuit. If a single fault at any location of `D` is rejected, `1 ≤ ε #D`, and the fault path `F`,
disjoint from `D`, is accepted and fails, then for `0 < ε ≤ 1` there is local stochastic noise of
rate `ε` under which runs are accepted with positive probability and every accepted run fails:
`Prob(accept ∧ fail) = Prob(accept) > 0`. -/
theorem exists_fail_given_accept (Acc Fail : Finset Loc → Prop) [DecidablePred Acc]
    [DecidablePred Fail] {D F : Finset Loc} (hrej : ∀ l ∈ D, ¬ Acc {l}) (hF : Acc F)
    (hFail : Fail F) (hDF : Disjoint D F) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hD : 1 ≤ ε * #D) :
    ∃ w : Finset Loc → ℝ, IsLocalStochastic w (fun _ => ε) ∧
      0 < ∑ Φ with Acc Φ, w Φ ∧ ∑ Φ with Acc Φ ∧ Fail Φ, w Φ = ∑ Φ with Acc Φ, w Φ := by
  refine ⟨advLaw D F ε, isLocalStochastic_advLaw hDF hε0.le hε1 hD, ?_⟩
  -- on accepted fault paths the law is concentrated on `F`
  have hacc : ∀ Φ, Acc Φ → advLaw D F ε Φ = if Φ = F then ε ^ #F else 0 := by
    intro Φ hΦ
    unfold advLaw
    rw [sum_eq_zero fun l hl => ite_eq_right fun h => hrej l hl (by rw [← h]; exact hΦ), add_zero]
  have hsum : ∀ P : Finset Loc → Prop, [DecidablePred P] → (∀ Φ, P Φ → Acc Φ) → P F →
      ∑ Φ with P Φ, advLaw D F ε Φ = ε ^ #F := by
    intro P _ hPA hPF
    rw [sum_congr rfl fun Φ hΦ => hacc Φ (hPA Φ (mem_filter.1 hΦ).2), sum_ite_eq']
    simp [hPF]
  rw [hsum (fun Φ => Acc Φ ∧ Fail Φ) (fun Φ h => h.1) ⟨hF, hFail⟩, hsum Acc (fun _ h => h) hF]
  exact ⟨pow_pos hε0 _, rfl⟩

end CorrelatedPostselection
