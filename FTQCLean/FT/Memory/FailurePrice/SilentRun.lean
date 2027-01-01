/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.FailurePrice.Flagged
import FTQCLean.FT.Noise.Risk.MinimalRisk

/-!
# Exact silent-error criterion over a complete memory schedule

A joint classical decoder sees all syndrome increments and
may flag the entire run. It must accept and correctly recover
whenever every stage has at most `t` faults. Performance is the
unconditional probability of accepting with a wrong final
logical Pauli on any block. Neither successive errors on a block
nor different blocks are assumed independent.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count

namespace StabCode.Memory

/-- A predicate on the observed data. False means the run is flagged. -/
abbrev AcceptRule (κ J : Type*) := (J → κ → F2) → Prop

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε δ : ℝ}
  {block : J → B} {Q : Recovery ι κ J B} {A : AcceptRule κ J} {t : ℕ}

/-- Joint guarantee on the product of the mandatory balls. -/
def Admits (S : StabCode ι) (M : κ → Pauli ι) (block : J → B) (t : ℕ)
    (Q : Recovery ι κ J B) (A : AcceptRule κ J) : Prop :=
  ∀ e, (∀ j, Symp.weight (e j) ≤ t) →
    A (fun j => sympSyndrome M (e j)) ∧ ¬Fails S M block Q e

/-- Some labeling of the available sites leads to silent failure. -/
def CanSlip (S : StabCode ι) (M : κ → Pauli ι) (block : J → B)
    (Q : Recovery ι κ J B) (A : AcceptRule κ J) (U : Finset (J × ι)) : Prop :=
  ∃ e, (∀ j, Symp.support (e j) ⊆ Fintype.preimage (Prod.mk j) U) ∧
    A (fun j => sympSyndrome M (e j)) ∧ Fails S M block Q e

/-- Silent-failure target for the whole schedule. A flagged run
counts separately. No postselection normalization is implicit. -/
def Protected (S : StabCode ι) (M : κ → Pauli ι) (block : J → B) (t : ℕ)
    (p ε : ℝ) : Prop :=
  ∃ Q A, Admits S M block t Q A ∧ EventBudget (CanSlip S M block Q A) p ε

private def oneStage (j : J) (v : Symp ι F2) (i : J) := if i = j then v else 0

omit [Fintype ι] [DecidableEq ι] in
private theorem stage_sum (block : J → B) (j : J) (v : Symp ι F2) :
    ∑ i with block i = block j, oneStage j v i = v := by simp [oneStage, sum_ite_eq']

omit [DecidableEq ι] [Fintype J] in
private theorem stage_small (j : J) {v : Symp ι F2} (hv : Symp.weight v ≤ t) :
    ∀ i, Symp.weight (oneStage j v i) ≤ t := by
  intro i
  by_cases hi : i = j <;> simp [oneStage, hi, hv]

omit [DecidableEq ι] in
private theorem Admits.forced_error (h : Admits S M block t Q A) (hm : S.IsGeneratedBy M)
    (j : J) {a b : Symp ι F2} (hb : Symp.weight b ≤ t) (hc : S.Confused a b) :
    A (fun i => sympSyndrome M (oneStage j a i)) ∧ Fails S M block Q (oneStage j a) := by
  obtain ⟨ha, hf⟩ := h _ (stage_small j hb)
  have he : (fun i => sympSyndrome M (oneStage j a i)) =
      (fun i => sympSyndrome M (oneStage j b i)) := by
    funext i
    by_cases hi : i = j
    · simpa [oneStage, hi] using (hm.sympSyndrome_eq_iff _ _).mpr hc.1
    simp [oneStage, hi]
  refine ⟨he.symm ▸ ha, block j, ?_⟩
  rw [stage_sum, he]
  intro hh
  apply hf
  refine ⟨block j, ?_⟩
  rw [stage_sum]
  exact fun h' => hc.2 (by simpa only [sub_sub_sub_cancel_right] using S.hat.sub_mem hh h')

omit [DecidableEq ι] [DecidableEq J] in
theorem Admits.distance [Nonempty J] (h : Admits S M block t Q A) (hm : S.IsGeneratedBy M) :
    S.DistGE (2 * t + 1) := by
  classical
  rw [two_mul, ← no_forced_iff]
  rintro U hu ⟨a, b, ha, hb, hc⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  exact (h _ (stage_small j ((card_le_card ha).trans hu : Symp.weight a ≤ t))).2
    (h.forced_error hm j hb hc).2

theorem Admits.forced (h : Admits S M block t Q A) (hm : S.IsGeneratedBy M) (j : J)
    (U : Finset ι) (hu : Forced S t U) : CanSlip S M block Q A (U.image (Prod.mk j)) := by
  obtain ⟨a, b, ha, hb, hc⟩ := hu
  refine ⟨oneStage j a, ?_, h.forced_error hm j hb hc⟩
  intro i
  by_cases hi : i = j
  · subst i
    simpa [oneStage, Fintype.preimage] using ha
  simp [oneStage, hi]

/-- Repeating the optimal single-stage detector suffices. -/
theorem protected_repeat (hm : S.IsGeneratedBy M) (hd : S.DistGE (2 * t + 1))
    (h : EventBudget (Forced S t) p δ) (block : J → B) :
    Protected S M block t p (Fintype.card J * δ) := by
  obtain ⟨q, ha, hs⟩ := optimal_detector hm hd
  let c : StageDecoder ι κ := fun s => (q s).getD 0
  let A : AcceptRule κ J := fun σ => ∀ j, q (σ j) ≠ none
  refine ⟨repeatDecoder block c, A, ?_, EventBudget.of_rows (fun _ => Forced S t) (fun _ => h) ?_⟩
  · intro e he
    constructor
    · intro j
      obtain ⟨_, hc, _⟩ := ha _ (he j)
      simp [hc]
    rintro ⟨b, hb⟩
    apply hb
    unfold repeatDecoder
    rw [← sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨d, hd', hh⟩ := ha _ (he j)
    simpa [c, hd'] using hh
  rintro U ⟨e, he, hA, b, hb⟩
  by_contra! hn
  apply hb
  unfold repeatDecoder
  rw [← sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_contra hh
  apply hn j
  apply (hs _).mp
  refine ⟨e j, he j, _, ?_, hh⟩
  have ht := hA j
  unfold c
  cases hq : q (sympSyndrome M (e j)) with
  | none => exact (ht hq).elim
  | some d => rfl

/-- Exact direct-sum law with arbitrary joint acceptance and
recovery rules, for a nonempty schedule and a target below one. -/
theorem protected_iff [Nonempty J] (hm : S.IsGeneratedBy M) (he : ε < 1) :
    Protected S M block t p ε ↔
      S.DistGE (2 * t + 1) ∧ EventBudget (Forced S t) p (ε / Fintype.card J) := by
  constructor
  · rintro ⟨Q, A, ha, hh⟩
    obtain ⟨_, ht⟩ := EventBudget.exists_row hh he (fun _ => Forced S t) (ha.forced hm)
    exact ⟨ha.distance hm, ht⟩
  rintro ⟨hd, hh⟩
  simpa only [mul_div_cancel₀ _ (by positivity : (Fintype.card J : ℝ) ≠ 0)] using
    protected_repeat hm hd hh block

/-- Exact low-rate formula. The cost is the sum of `p^|U|`
over the minimal supports that can mimic a mandatory correction. -/
theorem protected_iff_cost [Nonempty J] (hm : S.IsGeneratedBy M) (hp : 0 ≤ p)
    (he : ε < 1) (hn : ((Fintype.card ι - 1 : ℕ) : ℝ) * p ≤ 1) :
    Protected S M block t p ε ↔
      S.DistGE (2 * t + 1) ∧ Fintype.card J * cost (seeds (Forced S t)) p ≤ ε := by
  have hj : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  have hh : ε / Fintype.card J < 1 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  rw [protected_iff hm he, eventBudget_iff_small hp hh hn,
    le_div_iff₀ (by positivity), mul_comm (cost _ _)]

end StabCode.Memory
