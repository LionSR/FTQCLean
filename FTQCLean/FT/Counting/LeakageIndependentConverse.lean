/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageSuperposition
import FTQCLean.FT.Counting.LeakageIndependent

/-!
# Sharp distance exponents for independent leak starts

The leak indicators for every wire and round have their exact product
law. The labels on covered sites remain arbitrary, as in the upper
bound. A record-only decoder faces independent complementary strings.
A decoder given all leak starts still cannot distinguish a full logical
loop from no fault on the same set of mechanisms. Both bounds multiply
the number of disjoint opportunities in space and time before saturation.
These are new converses for the finite model of `LeakageThresholdDefs`.
-/

open Finset IndependentAmbiguity

namespace Toric.Extraction.Leakage

variable {B : Type} [Fintype B] [DecidableEq B] {N L T ℓ m : ℕ} {hL : 2 ≤ L}
  {f : Bool} {p ε : ℝ}

private theorem prob_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (S : Finset (Mech L T)) :
    0 ≤ faultWeight (rate 0 p) S :=
  faultWeight_nonneg (fun x => by cases x <;> simp [rate, hp])
    (fun x => by cases x <;> simp [rate, hp']) S

open Classical in
/-- A decoder satisfying the universal guarantee must work for
deterministic labellings of the independent starts. -/
theorem Guarantees.deterministic {D : Finset (Mech L T) → Idle.Decoder L}
    (h : Guarantees hL ℓ p ε D) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A : Finset (Mech L T) → FaultAssignment L T)
    (he : ∀ S, Mechanism.Explains (footprint ℓ) (A S) S) :
    ∑ S with RecordFailure hL (A S) (D S), faultWeight (rate 0 p) S ≤ ε := by
  apply h _ A id _ (prob_nonneg hp hp') he
  funext S
  simp [Mechanism.mechanismLaw, sum_filter]

namespace Windows

variable (W : Windows B N L T ℓ m)

omit [DecidableEq B] in
include W in
/-- A single deterministic labelling, independent of the decoder,
realizes the complementary-pair obstruction in every window. -/
theorem blind (h : IndependentAt hL T ℓ false p ε) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (1 - (1 - repetition N (1 - (1 - p) ^ m)) ^ Fintype.card B) / 2 ≤ ε := by
  classical
  obtain ⟨D, hd⟩ := h
  have hq : 0 ≤ 1 - (1 - p) ^ m :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp') (by linarith))
  have hq' : 1 - (1 - p) ^ m ≤ 1 :=
    sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp') _)
  have hc := opposed_sample (rate 0 p) W.starts W.disjoint _ (W.prob p) hq hq'
    (fun x => RecordFailure hL (W.allRows x) (D ∅)) (W.opposed hL (D ∅))
  rw [Fintype.card_fin] at hc
  exact hc.trans (hd.deterministic hp hp' _ W.explains)

private noncomputable def full (S : Finset (Mech L T)) : FaultAssignment L T :=
  if h : ∃ b, sample W.starts S b = univ then
    (W.pattern h.choose).history univ
  else emptyAssignment L T

private theorem empty (S : Finset (Mech L T)) :
    Mechanism.Explains (footprint ℓ) (emptyAssignment L T) S := by
  simp [Mechanism.Explains, occupiedSites, emptyAssignment]

private theorem explains_full (S : Finset (Mech L T)) :
    Mechanism.Explains (footprint ℓ) (W.full S) S := by
  unfold full
  split
  · next h =>
    have hc : W.columns univ = univ := by ext; simp [columns]
    simpa only [h.choose_spec, hc] using W.explains_row S h.choose
  · exact empty _

private theorem full_fails (S : Finset (Mech L T)) (D : Idle.Decoder L)
    (h : ∃ b, sample W.starts S b = univ) :
    RecordFailure hL (W.full S) D ∨ RecordFailure hL (emptyAssignment L T) D := by
  have he : (W.pattern h.choose).history ∅ = emptyAssignment L T := by
    funext i
    simp [Pattern.history, emptyAssignment]
  simpa only [full, dite_eq_left h, compl_univ, he] using
    (W.pattern h.choose).recordFailure_or_compl hL univ D

omit [DecidableEq B] in
include W in
/-- Even with the complete list of starts there are two legal
labellings for each full window with opposite logical answers. -/
theorem informed (h : IndependentAt hL T ℓ f p ε) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (1 - (1 - (1 - (1 - p) ^ m) ^ N) ^ Fintype.card B) / 2 ≤ ε := by
  classical
  obtain ⟨D, hd⟩ := h.informed
  have h₁ := hd.deterministic hp hp' W.full W.explains_full
  have h₂ := hd.deterministic hp hp' (fun _ => emptyAssignment L T) empty
  have he := full_sample (rate 0 p) W.starts W.disjoint _ (W.prob p)
  rw [Fintype.card_fin] at he
  rw [← he, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro S _
  have hw := prob_nonneg hp hp' S
  by_cases hh : ∃ b, sample W.starts S b = univ
  · rcases W.full_fails (hL := hL) S (D S) hh with hf | hf <;>
      simp only [hh, ite_true, hf] <;> split <;> linarith
  · rw [ite_eq_right hh]
    split_ifs <;> linarith

end Windows

/-- **Independent record-only converse.** This retains the full
binomial overlap, including ties, in each disjoint window. -/
theorem IndependentAt.overlap_le (h : IndependentAt hL T ℓ false p ε)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 1 ≤ m) (ht : m + 1 ≤ T) (hl : m + 1 ≤ ℓ) :
    (1 - (1 - repetition ((L + 1) / 2) (1 - (1 - p) ^ m)) ^
      (L * ((T - 1) / m))) / 2 ≤ ε := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    (starWindows hL hm ht hl).blind h hp hp'

/-- **Independent revealed-start converse.** The exponent is the
minimum number of leak starts for a silent logical fault. -/
theorem IndependentAt.full_le (h : IndependentAt hL T ℓ f p ε)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 1 ≤ m) (ht : m + 1 ≤ T) (hl : m + 1 ≤ ℓ) :
    (1 - (1 - (1 - (1 - p) ^ m) ^ ((L + 1) / 2)) ^ (L * ((T - 1) / m))) / 2 ≤ ε := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    (starWindows hL hm ht hl).informed h hp hp'

/-- Number of columns charged per factor of the raw block probability. -/
def stride (f : Bool) : ℕ := if f then 2 else 4

/-- Failure exponent with or without leak flags. -/
def exponent (f : Bool) (L : ℕ) : ℕ := (L + stride f - 1) / stride f

/-- **Matching exponent in both information models.** The upper bounds
in `LeakageFlagSizing` and `LeakageSizing` have these same powers. -/
theorem IndependentAt.power_le (h : IndependentAt hL T ℓ f p ε)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 15 / 32) (hm : 1 ≤ m)
    (ht : m + 1 ≤ T) (hl : m + 1 ≤ ℓ) :
    (1 - (1 - (1 - (1 - p) ^ m) ^ exponent f L) ^ (L * ((T - 1) / m))) / 2 ≤ ε := by
  cases f
  · have hs := (h.survival hp hp' he (by omega)).trans_le
      (pow_le_pow_of_le_one (sub_nonneg.mpr hp') (by linarith) (show m ≤ min ℓ T by omega))
    have hq : 0 ≤ 1 - (1 - p) ^ m :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp') (by linarith))
    have hq' : 1 - (1 - p) ^ m ≤ 1 / 2 := by linarith
    have hw := pow_le_repetition ((L + 1) / 2) hq hq'
    rw [show exponent false L = ((L + 1) / 2 + 1) / 2 by simp [exponent, stride]; omega]
    refine le_trans ?_ (h.overlap_le hp hp' hm ht hl)
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (pow_le_pow_left₀ (sub_nonneg.mpr (repetition_le_one _ _)) (sub_le_sub_left hw _) _) _)
      (by norm_num)
  · rw [show exponent true L = (L + 1) / 2 by simp [exponent, stride]]
    exact h.full_le hp hp' hm ht hl

end Toric.Extraction.Leakage
