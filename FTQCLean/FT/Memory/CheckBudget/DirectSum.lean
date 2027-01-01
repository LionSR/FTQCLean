/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.DisjointRisk
import FTQCLean.FT.Memory.CheckBudget.PauliLayer

/-!
# Exact reduction of the memory minimax problem to a single stage

For `m > 0` disjoint block-rounds of the perfect-syndrome memory and
`ε < 1`, reliability at whole-run risk `ε` is equivalent to the
existence of a single-syndrome decoder with worst-case risk at most
`ε/m`. It suffices to apply that same decoder at each stage and add
the corrections on each block. The converse allows an arbitrary
decoder of the joint history, with success tested only at the end.
The result concerns uniform guarantees over local-stochastic laws,
not performance at a particular distribution.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε δ : ℝ} {block : J → B}

/-- A decoder for one syndrome increment. -/
abbrev StageDecoder (ι κ : Type*) := (κ → F2) → Symp ι F2

/-- Some labeling of a subset of the marked sites defeats the
single-stage decoder. -/
def BadSupport (S : StabCode ι) (M : κ → Pauli ι) (q : StageDecoder ι κ) (U : Finset ι) : Prop :=
  ∃ v : Symp ι F2, v.support ⊆ U ∧ v - q (sympSyndrome M v) ∉ S.hat

/-- A risk guarantee at a single stage, uniform over laws and labels. -/
def SingleStage (S : StabCode ι) (M : κ → Pauli ι) (p δ : ℝ) : Prop :=
  ∃ q, EventBudget (BadSupport S M q) p δ

/-- Restrict a joint recovery to one active stage, extracting
the correction on its assigned block. -/
def restrictDecoder (M : κ → Pauli ι) (block : J → B) (Q : Recovery ι κ J B)
    (j : J) : StageDecoder ι κ :=
  fun s => Q (fun i => if i = j then s else sympSyndrome M 0) (block j)

/-- Reuse one decoder across all stages. -/
def repeatDecoder (block : J → B) (q : StageDecoder ι κ) : Recovery ι κ J B :=
  fun σ b => ∑ j with block j = b, q (σ j)

private theorem restrict_bad (S : StabCode ι) (M : κ → Pauli ι)
    (block : J → B) (Q : Recovery ι κ J B) (j : J) (U : Finset ι)
    (hu : BadSupport S M (restrictDecoder M block Q j) U) :
    CanFail S M block Q (U.image (Prod.mk j)) := by
  obtain ⟨v, hv, hb⟩ := hu
  let e (i : J) := if i = j then v else 0
  refine ⟨e, ?_, block j, ?_⟩
  · intro i
    by_cases hi : i = j
    · subst i
      simpa [e, Fintype.preimage] using hv
    simp [e, hi]
  have hs : (fun i => sympSyndrome M (e i)) =
      (fun i => if i = j then sympSyndrome M v else sympSyndrome M 0) := by
    funext i
    unfold e
    split <;> rfl
  rw [hs, show (∑ i with block i = block j, e i) = v by simp [e, sum_ite_eq']]
  exact hb

theorem repeat_budget {q : StageDecoder ι κ} (hq : EventBudget (BadSupport S M q) p δ)
    (block : J → B) :
    EventBudget (CanFail S M block (repeatDecoder block q)) p (Fintype.card J * δ) := by
  refine EventBudget.of_rows (fun _ => BadSupport S M q) (fun _ => hq) ?_
  rintro U ⟨e, he, b, hb⟩
  by_contra! h
  apply hb
  unfold repeatDecoder
  rw [← sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  exact by_contra fun hj => h j ⟨e j, he j, hj⟩

/-- A joint decoder with an arbitrary final recovery has at least
one single-stage restriction that beats or equals the average risk. -/
theorem Reliable.singleStage [Nonempty J] (hr : Reliable S M block p ε) (he : ε < 1) :
    SingleStage S M p (ε / Fintype.card J) := by
  obtain ⟨Q, hQ⟩ := reliable_iff_canFail.mp hr
  obtain ⟨j, hj⟩ := EventBudget.exists_row (P := CanFail S M block Q) hQ he
    (fun j => BadSupport S M (restrictDecoder M block Q j)) (restrict_bad S M block Q)
  exact ⟨_, hj⟩

theorem SingleStage.repeat (h : SingleStage S M p δ) (block : J → B) :
    Reliable S M block p (Fintype.card J * δ) := by
  obtain ⟨q, hq⟩ := h
  exact reliable_iff_canFail.mpr ⟨_, repeat_budget hq block⟩

/-- **Exact minimax direct sum.** For any nonempty schedule,
a separate decoder, reused at each stage, is as good as the
best possible joint decoder under this risk criterion. -/
theorem reliable_iff_singleStage [Nonempty J] (he : ε < 1) :
    Reliable S M block p ε ↔ SingleStage S M p (ε / Fintype.card J) := by
  refine ⟨fun h => h.singleStage he, fun h => ?_⟩
  simpa only [mul_div_cancel₀ _ (by positivity : (Fintype.card J : ℝ) ≠ 0)] using h.repeat block

/-- Rescheduling, regrouping and the choice of block names cannot
affect feasibility at fixed stage count. -/
theorem reliable_iff_reschedule [Nonempty J] {J' B' : Type*} [Fintype J'] [DecidableEq J']
    [Nonempty J'] [DecidableEq B'] (he : ε < 1) (block' : J' → B')
    (hj : Fintype.card J = Fintype.card J') :
    Reliable S M block p ε ↔ Reliable S M block' p ε := by
  rw [reliable_iff_singleStage he, reliable_iff_singleStage he, hj]

/-- A single-stage guarantee below `p^t` forces exact correction
of every error of weight at most `t` by that very decoder. -/
theorem correct_small {q : StageDecoder ι κ} (h : EventBudget (BadSupport S M q) p δ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) {t : ℕ} (ht : δ < p ^ t)
    {v : Symp ι F2} (hw : v.weight ≤ t) : v - q (sympSyndrome M v) ∈ S.hat := by
  by_contra hn
  have hu := h.point (ht.trans_le (pow_le_one₀ hp hp')) hp hp'
    (show BadSupport S M q v.support from ⟨v, Subset.rfl, hn⟩)
  exact ht.not_ge ((pow_le_pow_of_le_one hp hp' hw).trans hu)

theorem SingleStage.distance (hr : SingleStage S M p δ)
    (hM : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1) {t : ℕ} (ht : δ < p ^ t) :
    S.DistGE (2 * t + 1) := by
  obtain ⟨q, hq⟩ := hr
  apply distGE_iff_symp.mpr
  intro v hv hw
  obtain ⟨a, b, ha, hb, he⟩ := Symp.exists_neg_add_eq_of_weight_le (Nat.le_of_lt_succ hw)
  rw [add_comm, ← sub_eq_add_neg] at he
  have heq := (hM.sympSyndrome_eq_iff b a).mpr (by rw [he]; exact hv)
  have hh := S.hat.sub_mem (correct_small hq hp hp' ht hb) (correct_small hq hp hp' ht ha)
  rwa [heq, sub_sub_sub_cancel_right, he] at hh

/-- **Improved distance test.** The full single-pattern probability
is available. This removes the factor two and the half-risk
restriction in `Reliable.distance`. -/
theorem Reliable.distance_sharp [Nonempty J] (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1)
    {t : ℕ} (ht : ε < Fintype.card J * p ^ t) : S.DistGE (2 * t + 1) := by
  apply (hr.singleStage he).distance hM hp hp'
  rw [div_lt_iff₀ (by positivity), mul_comm]
  exact ht

/-- **Exact single-stage formulation** of reliability in an interval
where every error of weight at most `t` must be corrected, and
the entire next tail already fits the risk budget. -/
theorem reliable_iff_distance [Nonempty J] (hM : S.IsGeneratedBy M)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1) {t : ℕ} (ht : t < Fintype.card ι)
    (hl : ε < Fintype.card J * p ^ t)
    (hu : Fintype.card J * sharp (Fintype.card ι) (t + 1) p ≤ ε) :
    Reliable S M block p ε ↔ S.DistGE (2 * t + 1) := by
  refine ⟨fun h => h.distance_sharp hM hp hp' he hl, fun hd => ?_⟩
  have hd' : S.DistGE (2 * (t + 1) - 1) := by rwa [show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
  obtain ⟨q, hq⟩ := reliable_of_distance hM block hp hp' ht hd'
  exact ⟨q, fun w hw E hE => (hq w hw E hE).trans hu⟩

end StabCode.Memory
