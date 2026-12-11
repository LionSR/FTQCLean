/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.KraftConverse
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Shannon's noiseless coding theorem

A source emits symbols `i : ι` with probabilities `p i`; its entropy in base `D` is
`H_D(p) = ∑ -p i log p i / log D` (`NoiselessCoding.entropy`). A code `c : ι → List (Fin D)` has
expected length `∑ p i |c i|`.

**Theorem** (`NoiselessCoding.entropy_le_expected_length`; Shannon 1948, McMillan 1956). Every
uniquely decodable code has expected length at least `H_D(p)`.

**Theorem** (`NoiselessCoding.exists_prefixFree_lt`; Shannon 1948). Some prefix-free code has
expected length less than `H_D(p) + 1`.

**Proofs.** The lower bound combines the Kraft–McMillan inequality `∑ D^(-|c i|) ≤ 1` (Mathlib)
with Gibbs' inequality: `-p log p - p |c| log D = p log (D^(-|c|) / p) ≤ D^(-|c|) - p`. For the
upper bound take the Shannon lengths `l i = ⌈-log_D p i⌉`: then `D^(-l i) ≤ p i` satisfies
Kraft's condition, so a prefix-free code with these lengths exists (`KraftConverse`), and
`l i < -log_D p i + 1`.

## References

* C. E. Shannon, *A mathematical theory of communication*, Bell System Tech. J. 27 (1948).
* B. McMillan, *Two inequalities implied by unique decipherability*, IRE Trans. Inform. Theory 2
  (1956).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, §5.3–5.5.
-/

open Finset Real InformationTheory

namespace NoiselessCoding

variable {ι : Type*} [Fintype ι] {D : ℕ}

variable (D) in
/-- The entropy of `p` in base `D`. -/
noncomputable def entropy (p : ι → ℝ) : ℝ := ∑ i, negMulLog (p i) / log D

/-- **Kraft's converse.** Lengths with `∑ D^(-l i) ≤ 1` are the lengths of a prefix-free code. -/
theorem exists_prefixFree (hD : 2 ≤ D) (l : ι → ℕ) (h : ∑ i, (1 / D : ℝ) ^ l i ≤ 1) :
    ∃ c : ι → List (Fin D), Function.Injective c ∧ (∀ i, (c i).length = l i) ∧
      IsPrefixFree (Set.range c) := by
  have : NeZero D := ⟨by omega⟩
  set L := univ.sup l
  have hL : ∀ i, l i ≤ L := fun i => le_sup (mem_univ i)
  have hK : ∑ i, D ^ (L - l i) ≤ D ^ L := by
    have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have : (∑ i, D ^ (L - l i) : ℝ) ≤ (D ^ L : ℝ) := by
      have heq : ∀ i, ((D ^ (L - l i) : ℕ) : ℝ) = (D : ℝ) ^ L * (1 / D) ^ l i := fun i => by
        rw [Nat.cast_pow, one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity),
          ← pow_add, Nat.sub_add_cancel (hL i)]
      push_cast at heq ⊢
      rw [sum_congr rfl fun i _ => heq i, ← mul_sum]
      calc (D : ℝ) ^ L * ∑ i, (1 / (D : ℝ)) ^ l i ≤ (D : ℝ) ^ L * 1 :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = (D : ℝ) ^ L := mul_one _
    exact_mod_cast this
  obtain ⟨hinj, hlen, hpre⟩ := KraftConverse.code_spec (D := D) hL hK
  refine ⟨_, hinj, hlen, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
  rw [hpre i j h]

/-- **Gibbs' inequality, termwise.** -/
theorem negMulLog_sub_le (hD : 2 ≤ D) {x : ℝ} (hx : 0 ≤ x) (l : ℕ) :
    negMulLog x - x * l * log D ≤ (1 / D : ℝ) ^ l - x := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hq : (0 : ℝ) < (1 / D : ℝ) ^ l := by positivity
  rcases hx.lt_or_eq with hx | rfl
  · have hlogq : log ((1 / D : ℝ) ^ l) = -(l * log D) := by
      rw [log_pow, one_div, log_inv]; ring
    have := log_le_sub_one_of_pos (div_pos hq hx)
    rw [log_div hq.ne' hx.ne', hlogq] at this
    have h2 := mul_le_mul_of_nonneg_left this hx.le
    rw [negMulLog]
    have : x * ((1 / D : ℝ) ^ l / x - 1) = (1 / D : ℝ) ^ l - x := by
      field_simp
    nlinarith
  · simp

/-- **Gibbs' inequality form.** Lengths satisfying Kraft's inequality have expected length at
least the entropy. -/
theorem entropy_le_of_kraft (hD : 2 ≤ D) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (l : ι → ℕ) (hK : ∑ i, (1 / D : ℝ) ^ l i ≤ 1) :
    entropy D p ≤ ∑ i, p i * l i := by
  have hlogD : 0 < log D := log_pos (by exact_mod_cast (show 1 < D by omega))
  have hsum : ∑ i, negMulLog (p i) - log D * ∑ i, p i * l i ≤ 0 := by
    have := sum_le_sum fun i (_ : i ∈ univ) => negMulLog_sub_le hD (hp0 i) (l i)
    rw [sum_sub_distrib, sum_sub_distrib, hp1] at this
    rw [mul_sum]
    have h2 : ∑ i, p i * ((l i : ℕ) : ℝ) * log D = ∑ i, log D * (p i * l i) :=
      sum_congr rfl fun i _ => by ring
    linarith
  rw [entropy, ← sum_div, div_le_iff₀ hlogD]
  linarith

/-- **Shannon–McMillan lower bound.** A uniquely decodable code has expected length at least the
entropy. -/
theorem entropy_le_expected_length (hD : 2 ≤ D) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {c : ι → List (Fin D)} (hc : Function.Injective c)
    (hud : IsUniquelyDecodable (Set.range c)) :
    entropy D p ≤ ∑ i, p i * (c i).length := by
  classical
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  refine entropy_le_of_kraft hD hp0 hp1 _ ?_
  have := IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one
    (S := univ.image c) (by rwa [coe_image, coe_univ, Set.image_univ])
  rwa [sum_image fun i _ j _ h => hc h, Fintype.card_fin] at this

/-- The lower bound for prefix-free codes (no assumption that the empty word is absent). -/
theorem entropy_le_expected_length_of_prefixFree (hD : 2 ≤ D) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {c : ι → List (Fin D)}
    (hc : Function.Injective c) (hpf : IsPrefixFree (Set.range c)) :
    entropy D p ≤ ∑ i, p i * (c i).length := by
  classical
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  refine entropy_le_of_kraft hD hp0 hp1 _ ?_
  have := IsPrefixFree.finsetSum_one_div_card_pow_length_le_one
    (S := univ.image c) (by rwa [coe_image, coe_univ, Set.image_univ])
  rwa [sum_image fun i _ j _ h => hc h, Fintype.card_fin] at this

/-- **Shannon's achievability bound.** If all probabilities are positive, some prefix-free code
has expected length less than `H_D(p) + 1`. -/
theorem exists_prefixFree_lt [Nonempty ι] (hD : 2 ≤ D) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) :
    ∃ c : ι → List (Fin D), Function.Injective c ∧ IsPrefixFree (Set.range c) ∧
      ∑ i, p i * (c i).length < entropy D p + 1 := by
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hD0 : (0 : ℝ) < D := by linarith
  have hlogD : 0 < log D := log_pos hD1
  have hp_le : ∀ i, p i ≤ 1 := fun i => by
    rw [← hp1]
    exact single_le_sum (fun j _ => (hp j).le) (mem_univ i)
  set l : ι → ℕ := fun i => ⌈-logb D (p i)⌉₊
  have hnn : ∀ i, 0 ≤ -logb D (p i) := fun i =>
    neg_nonneg.2 (logb_nonpos hD1 (hp i).le (hp_le i))
  -- Shannon lengths satisfy Kraft's condition
  have hq : ∀ i, (1 / D : ℝ) ^ l i ≤ p i := fun i => by
    have hpos : (0 : ℝ) < (1 / D : ℝ) ^ l i := by positivity
    rw [← log_le_log_iff hpos (hp i), log_pow, one_div, log_inv]
    have h1 : -logb D (p i) ≤ l i := Nat.le_ceil _
    rw [logb] at h1
    have h2 : -log (p i) ≤ l i * log D := by
      have := mul_le_mul_of_nonneg_right h1 hlogD.le
      rwa [neg_mul, div_mul_cancel₀ _ hlogD.ne'] at this
    linarith
  obtain ⟨c, hinj, hlen, hpre⟩ := exists_prefixFree hD l
    ((sum_le_sum fun i _ => hq i).trans hp1.le)
  refine ⟨c, hinj, hpre, ?_⟩
  have hlt : ∀ i ∈ univ, p i * (c i).length < p i * (-logb D (p i) + 1) := fun i _ => by
    rw [hlen]
    exact mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (hnn i)) (hp i)
  calc ∑ i, p i * (c i).length < ∑ i, p i * (-logb D (p i) + 1) :=
        sum_lt_sum_of_nonempty univ_nonempty hlt
    _ = entropy D p + 1 := by
        have : ∀ i, p i * (-logb D (p i) + 1) = negMulLog (p i) / log D + p i := fun i => by
          rw [negMulLog, logb]; ring
        rw [sum_congr rfl fun i _ => this i, sum_add_distrib, hp1, entropy]

end NoiselessCoding
