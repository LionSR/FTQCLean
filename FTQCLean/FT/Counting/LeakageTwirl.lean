/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageIdle
import FTQCLean.FT.Counting.LeakagePersistent
import FTQCLean.FT.Noise.IndependentGroups

/-!
# Independent leakage with independent final Pauli labels

Use the last `m` rounds, including the last round itself as permitted by
`footprint`. Each data wire leaking in this window gets its own uniform
Pauli at the last idle. A mechanism need not damage every slot that it
could affect. No earlier locations are corrupted and the ancilla leaks
do nothing. This is one fixed ensemble in the Pauli-mixture model.

The mechanism law is the literal independent law at leakage rate `p`
and ordinary rate zero. Even given the entire set of mechanisms, the
best possible decoder has failure probability equal to the mean logical
erasure risk at rate `1 - (1 - p)^m`. The proof uses the fact that the
data-wire groups of trials are disjoint.
-/

open Finset IsLocalStochastic

namespace Toric.Extraction.Leakage.Idle

variable {L T m : ℕ} (hm : m ≤ T)

private def trial (e : Edge L) (j : Fin m) : Mech L T :=
  .inr (.inr e, ⟨T - m + j.val, by omega⟩)

private theorem trial_inj (e : Edge L) : Function.Injective (trial hm e) := by
  intro a b h
  have ht := congrArg Prod.snd (Sum.inr.inj h)
  exact Fin.ext (Nat.add_left_cancel (Fin.mk.inj ht))

/-- All trials in the last `m` rounds that can leak a given data wire. -/
def group (e : Edge L) : Finset (Mech L T) := univ.image (trial hm e)

private theorem disjoint_group :
    Pairwise fun i j : Edge L => Disjoint (group hm i) (group hm j) := by
  intro i j hij
  apply disjoint_left.mpr
  intro a hi hj
  obtain ⟨u, _, rfl⟩ := mem_image.mp hi
  obtain ⟨v, _, he⟩ := mem_image.mp hj
  exact hij (Sum.inr.inj (congrArg Prod.fst (Sum.inr.inj he))).symm

/-- Leaked data wires available at the last idle. -/
def region (M : Finset (Mech L T)) := hitBlocks (group hm) M

/-- An exact product law, including the unused ancillas and trials in
earlier rounds. No independence assumption on the decoder is needed. -/
theorem region_law (p : ℝ) :
    mapLaw (faultWeight (rate 0 p)) (region (L := L) hm) =
      faultWeight (fun _ => 1 - (1 - p) ^ m) := by
  rw [show region (L := L) hm = hitBlocks (group hm) from rfl,
    hitBlocks_law _ _ (disjoint_group hm)]
  congr 1
  funext e
  rw [group, prod_image (trial_inj hm e).injOn]
  change 1 - ∏ _j : Fin m, (1 - p) = _
  rw [prod_const, card_univ, Fintype.card_fin]

/-- Independent choices of mechanisms and a uniform Pauli word. -/
abbrev Sample (L T : ℕ) := Finset (Mech L T) × Symp (Edge L) F2

noncomputable def weight (p : ℝ) (ω : Sample L T) : ℝ :=
  (1 / (Fintype.card (Symp (Edge L) F2) : ℝ)) * faultWeight (rate 0 p) ω.1

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ω : Sample L T) :
    0 ≤ weight p ω :=
  mul_nonneg (by positivity) (faultWeight_nonneg (fun i => by cases i <;> simp [rate, hp])
    (fun i => by cases i <;> simp [rate, hp']) _)

private theorem sum_uniform :
    ∑ _u : Symp (Edge L) F2, 1 / (Fintype.card (Symp (Edge L) F2) : ℝ) = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self (by positivity)]

theorem weight_sum (p : ℝ) : ∑ ω : Sample L T, weight p ω = 1 := by
  simp only [weight, Fintype.sum_prod_type, ← sum_mul, sum_uniform, one_mul, sum_faultWeight]

theorem mechanism_law (p : ℝ) :
    Mechanism.mechanismLaw (Prod.fst : Sample L T → Finset (Mech L T)) (weight p) =
      faultWeight (rate 0 p) := by
  funext M
  rw [Mechanism.mechanismLaw, sum_filter, Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [weight, sum_ite_eq', mem_univ, ite_true, ← sum_mul, sum_uniform, one_mul]

variable (hT : 1 ≤ T)

/-- The circuit history for an independent leakage sample. -/
noncomputable def assignment (ω : Sample L T) : FaultAssignment L T :=
  history hT (region hm ω.1) ω.2

/-- Every occupied location lies in the bounded leakage footprint, for
any lifetime at least as long as the selected window. -/
theorem explains {ℓ : ℕ} (hℓ : m ≤ ℓ) (ω : Sample L T) :
    Mechanism.Explains (footprint ℓ) (assignment hm hT ω) ω.1 := by
  rw [Mechanism.Explains, assignment, occupied_history]
  intro x hx
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  obtain ⟨a, ha, hM⟩ := not_disjoint_iff.mp (mem_hitBlocks.mp he)
  obtain ⟨j, _, rfl⟩ := mem_image.mp ha
  apply mem_biUnion.mpr
  refine ⟨_, hM, ?_⟩
  rw [trial, footprint, Finset.mem_filter]
  exact ⟨mem_univ _, by simp only [loc]; omega, by simp only [loc]; omega, by simp [loc, touched]⟩

/-- The same histories are also allowed with unbounded persistence. -/
theorem explains_persistent (ω : Sample L T) :
    Mechanism.Explains footprintPersistent (assignment hm hT ω) ω.1 := by
  refine (explains hm hT (le_refl m) ω).trans ?_
  apply biUnion_mono
  rintro (x | ⟨w, t⟩) _
  · exact Subset.rfl
  · intro i hi
    obtain ⟨hu, hl, _, ht⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hu, hl, ht⟩

/-- Logical error with full knowledge of the mechanisms in addition
to the circuit record. Ignoring the first argument models record-only
decoding. -/
noncomputable def informedFailure (hL : 2 ≤ L) (p : ℝ)
    (D : Finset (Mech L T) → Decoder L) : ℝ := by
  classical
  exact ∑ ω : Sample L T with RecordFailure hL (assignment hm hT ω) (D ω.1), weight p ω

theorem informedFailure_eq (hL : 2 ≤ L) (p : ℝ) (D : Finset (Mech L T) → Decoder L) :
    informedFailure hm hT hL p D =
      ∑ M, conditionalFailure hT (region hm M) hL (D M) * faultWeight (rate 0 p) M := by
  classical
  rw [informedFailure, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun M _ => ?_
  rw [conditionalFailure, sum_filter, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  simp only [assignment, weight, ite_mul, zero_mul]
  congr 1

/-- **Exact optimum with leakage flags.** Even revealing every leakage
time and wire leaves precisely the mean logical erasure risk. -/
theorem least_informedFailure (hL : 2 ≤ L) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsLeast (Set.range (informedFailure hm hT hL p))
      ((toricCode L hL).toStabCode.meanErasureRisk (fun _ => 1 - (1 - p) ^ m)) := by
  classical
  rw [StabCode.meanErasureRisk, ← region_law hm p, sum_mul_mapLaw]
  constructor
  · choose D hd using fun M : Finset (Mech L T) =>
      (least_conditionalFailure hT (region hm M) hL).1
    refine ⟨D, ?_⟩
    rw [informedFailure_eq]
    simp_rw [hd]
  · rintro _ ⟨D, rfl⟩
    rw [informedFailure_eq]
    refine sum_le_sum fun M _ => mul_le_mul_of_nonneg_right
      ((least_conditionalFailure hT (region hm M) hL).2 (Set.mem_range_self (D M))) ?_
    exact faultWeight_nonneg (fun i => by cases i <;> simp [rate, hp])
      (fun i => by cases i <;> simp [rate, hp']) _

end Toric.Extraction.Leakage.Idle
