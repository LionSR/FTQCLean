/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MemorySilentRun

/-!
# Quantitative prices of flags and silent errors

At small rates the coefficient of `p²` in the optimal silent
failure risk is exactly the number of vulnerable pairs per stage.
The remainder is bounded by a third factorial moment. We also
bound the probability of a flag or wrong output, without dropping
the rejected runs or imposing any independence assumptions.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count

namespace IsLocalStochastic

variable {X : Type*} [Fintype X] [DecidableEq X] {t : ℕ}

omit [Fintype X] [DecidableEq X] in
/-- Cost of any constant-size witness family. -/
theorem cost_layer {H : Finset (Finset X)} (hh : ∀ U ∈ H, #U = t) (p : ℝ) :
    cost H p = #H * p ^ t := by
  unfold cost
  rw [sum_congr rfl (fun U h => congrArg (fun a : ℕ => p ^ a) (hh U h)),
    sum_const, nsmul_eq_mul]

omit [DecidableEq X] in
theorem cost_full_layer (X : Type*) [Fintype X] (t : ℕ) (p : ℝ) :
    cost ((univ : Finset X).powersetCard t) p = (Fintype.card X).choose t * p ^ t := by
  rw [cost_layer (t := t) (fun U h => (mem_powersetCard.mp h).2), card_powersetCard, card_univ]

theorem EventBudget.layer (t : ℕ) (p : ℝ) :
    EventBudget (fun U : Finset X => t ≤ #U) p ((Fintype.card X).choose t * p ^ t) := by
  apply of_cover (H := (univ : Finset X).powersetCard t) _ (cost_full_layer X t p).le
  intro U hu
  obtain ⟨V, hv, he⟩ := exists_subset_card_eq hu
  exact ⟨V, mem_powersetCard.mpr ⟨subset_univ _, he⟩, hv⟩

end IsLocalStochastic

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε δ : ℝ}
  {block : J → B} {Q : Recovery ι κ J B} {A : AcceptRule κ J} {t : ℕ}

/-- A fault support on which some labeling causes a rejection. -/
def CanFlag (M : κ → Pauli ι) (A : AcceptRule κ J) (U : Finset (J × ι)) : Prop :=
  ∃ e : J → Symp ι F2, (∀ j, Symp.support (e j) ⊆ slice (Prod.mk j) U) ∧
    ¬A (fun j => sympSyndrome M (e j))

/-- Any decoder obeying the mandatory correction promise controls
the combined probability of a flag or a silent failure. -/
theorem Admits.total (h : Admits S M block t Q A) (p : ℝ) :
    EventBudget (fun U => CanFlag M A U ∨ CanSlip S M block Q A U) p
      (Fintype.card J * ((Fintype.card ι).choose (t + 1) * p ^ (t + 1))) := by
  refine EventBudget.of_rows (fun _ U => t + 1 ≤ #U) (fun _ => EventBudget.layer _ _) ?_
  intro U hu
  by_contra! hn
  have hh (e : J → Symp ι F2) (he : ∀ j, (e j).support ⊆ slice (Prod.mk j) U) :
      ∀ j, (e j).weight ≤ t := fun j => (card_le_card (he j)).trans (Nat.le_of_lt_succ (hn j))
  rcases hu with ⟨e, he, hf⟩ | ⟨e, he, _, hf⟩
  · exact hf (h _ (hh _ he)).1
  exact (h _ (hh _ he)).2 hf

/-- A support of size two is minimal exactly when a double on
this pair is forced past every valid detector. -/
theorem silent_subset_seeds (hd : S.DistGE 3) : S.silentPairs ⊆ seeds (Forced S 1) := by
  intro U hu
  have hc := silentPairs_card U hu
  refine mem_seeds.mpr ⟨(forced_pair_iff hd hc).mpr hu, ?_⟩
  intro V hs hf
  have := card_lt_card hs
  have := hf.size hd
  omega

/-- Enough to pay for forced pairs and an unrestricted third layer. -/
theorem forced_upper (hd : S.DistGE 3) (p : ℝ) :
    EventBudget (Forced S 1) p
      (#S.silentPairs * p ^ 2 + (Fintype.card ι).choose 3 * p ^ 3) := by
  let T := (univ : Finset ι).powersetCard 3
  have hD : Disjoint S.silentPairs T := by
    apply disjoint_left.mpr
    intro U hu ht
    have := silentPairs_card U hu
    have := (mem_powersetCard.mp ht).2
    omega
  apply EventBudget.of_cover (H := S.silentPairs ∪ T)
  · intro U hu
    by_cases hh : 3 ≤ #U
    · obtain ⟨V, hv, he⟩ := exists_subset_card_eq hh
      exact ⟨V, mem_union.mpr (.inr (mem_powersetCard.mpr ⟨subset_univ _, he⟩)), hv⟩
    have hw := hu.size hd
    exact ⟨U, mem_union.mpr (.inl ((forced_pair_iff hd (by omega)).mp hu)), Subset.rfl⟩
  rw [show cost (S.silentPairs ∪ T) p = cost S.silentPairs p + cost T p from sum_union hD,
    cost_layer silentPairs_card, show cost T p = _ from cost_full_layer ι 3 p]

theorem protected_of_pairs (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (h : Fintype.card J * (#S.silentPairs * p ^ 2 + (Fintype.card ι).choose 3 * p ^ 3) ≤ ε) :
    Protected S M block 1 p ε := by
  obtain ⟨Q, A, ha, he⟩ := protected_repeat hm (t := 1) hd (forced_upper hd p) block
  exact ⟨Q, A, ha, fun w hw => (he w hw).trans h⟩

/-- Converse allowing arbitrary joint processing and accounting
for logical cancellation between different rounds on a block. -/
theorem Protected.pairs [Nonempty J] (h : Protected S M block 1 p ε)
    (hm : S.IsGeneratedBy M) (hp : 0 ≤ p) (he : ε < 1)
    (hn : ((Fintype.card ι - 1 : ℕ) : ℝ) * p ≤ 1) :
    S.DistGE 3 ∧ Fintype.card J * (#S.silentPairs * p ^ 2) ≤ ε := by
  obtain ⟨hd, hh⟩ := (protected_iff_cost hm hp he hn).mp h
  refine ⟨hd, le_trans ?_ hh⟩
  rw [← cost_layer silentPairs_card]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (silent_subset_seeds hd)
    (fun _ _ _ => by positivity)) (Nat.cast_nonneg _)

end StabCode.Memory
