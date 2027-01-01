/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.CoherentGain
import FTQCLean.Quantum.State.PauliPerturbation

/-!
# Exact criterion for strict local optimality at maximal mixing

For every finite correlated erasure channel, the maximally mixed input
is a strict local maximum exactly when every nonempty qubit set is
more likely to survive in full than to be lost in full. A single Pauli
direction detects a violation, including equality, at arbitrarily small
positive amplitudes.
-/

open Finset Pauli Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace PatternLoss

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  {X : Ω → Finset ι} {u : Ω → ℝ} {δ : ℝ}

/-- Exact input gain along any one Pauli direction for all amplitudes
from zero to one. The scalar entropy deficit is positive away from zero. -/
theorem coherentGain_bias (X : Ω → Finset ι) (u : Ω → ℝ) {v : Symp ι F2}
    (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    coherentGain X u (bias v t) =
      ((∑ a with v.support ⊆ X a, u a) - ∑ a with v.support ⊆ (X a)ᶜ, u a) *
        entropyDeficit (bias v t) := by
  simp only [coherentGain, entropyDeficit_reducedOn_bias hv ht ht', mul_sub,
    mul_ite, mul_zero, sum_sub_distrib, ← sum_filter, ← sum_mul, sub_mul]

omit [DecidableEq ι] in
private theorem exists_pauli {T : Finset ι} (hT : T.Nonempty) :
    ∃ v : Symp ι F2, v ≠ 0 ∧ v.support = T := by
  classical
  let v : Symp ι F2 := Sum.elim (fun i => if i ∈ T then 1 else 0) (fun _ => 0)
  have he : v.support = T := by
    ext i
    simp [v]
  exact ⟨v, fun h => hT.ne_empty (by rw [← he, h, Symp.support_zero]), he⟩

/-- Test each nonempty support at a single positive amplitude inside
the band. This also detects equality, for which the direction is flat. -/
theorem StrictLocal.support (h : StrictLocal X u δ) (hu : ∑ t, u t = 1)
    (hδ : 0 < δ) (T : Finset ι) (hT : T.Nonempty) :
    (∑ a with T ⊆ X a, u a) < ∑ a with T ⊆ (X a)ᶜ, u a := by
  obtain ⟨v, hv, rfl⟩ := exists_pauli hT
  let t := min δ 1
  have ht : 0 < t := lt_min hδ zero_lt_one
  have ht' : t ≤ 1 := min_le_right _ _
  have hb := bias_bounds v t ht.le
  have hl : (bias v t).RelativeBounds (1 - δ) (1 + δ) := by
    have hm : t ≤ δ := min_le_left _ _
    exact ⟨le_trans (smul_le_smul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_left hm _) (Nat.cast_nonneg _)) zero_le_one) hb.1,
      le_trans hb.2 (smul_le_smul_of_nonneg_right
        (div_le_div_of_nonneg_right (add_le_add_right hm _) (Nat.cast_nonneg _)) zero_le_one)⟩
  have he := h _ (bias_posSemidef v t ht.le ht') (trace_bias hv t) (bias_ne_uniform hv ht) hl
  rw [← sub_neg, inputInfo_sub_uniform X hu, coherentGain_bias X u hv ht.le ht'] at he
  exact sub_neg.mp (neg_of_mul_neg_left he (entropyDeficit_bias_pos hv ht ht').le)

/-- The strict comparisons on a finite set of supports give a uniform
strict odds bound. The all-surviving branch follows from the full support. -/
theorem strict_odds_of_support (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1)
    (h : ∀ T : Finset ι, T.Nonempty →
      (∑ a with T ⊆ X a, u a) < ∑ a with T ⊆ (X a)ᶜ, u a) :
    (∃ a, 0 < u a ∧ X a = ∅) ∧ ∃ q : ℝ, 1 / 2 < q ∧ q ≤ 1 ∧ SupportOdds X u q := by
  let l (T : Finset ι) := ∑ a with T ⊆ X a, u a
  let s (T : Finset ι) := ∑ a with T ⊆ (X a)ᶜ, u a
  have hl (T) : 0 ≤ l T := sum_nonneg fun a _ => hp a
  have hs (T) (hT : T.Nonempty) : 0 < s T := (hl _).trans_lt (h T hT)
  constructor
  · have h₀ : 0 < s univ := by
      by_cases ht : (univ : Finset ι).Nonempty
      · exact hs _ ht
      rw [not_nonempty_iff_eq_empty] at ht
      simp [s, ht, hu]
    obtain ⟨a, ha, ha'⟩ := (sum_pos_iff_of_nonneg (fun a _ => hp a)).mp h₀
    refine ⟨a, ha', ?_⟩
    have he := (mem_filter.mp ha).2
    exact compl_injective (by rw [compl_empty]; exact Subset.antisymm (subset_univ _) he)
  let f (T : Finset ι) := if T.Nonempty then s T / (l T + s T) else 1
  obtain ⟨T, _, hmin⟩ := exists_min_image univ f univ_nonempty
  refine ⟨f T, ?_, (hmin ∅ (mem_univ _)).trans (by simp [f]), ?_⟩
  · unfold f
    split
    next ht =>
      rw [lt_div_iff₀ (add_pos_of_nonneg_of_pos (hl _) (hs _ ht))]
      have : l T < s T := h T ht
      linarith
    norm_num
  intro A hA
  have he := hmin A (mem_univ _)
  rw [show f A = s A / (l A + s A) by simp [f, hA],
    le_div_iff₀ (add_pos_of_nonneg_of_pos (hl _) (hs _ hA))] at he
  change f T * l A ≤ (1 - f T) * s A
  linarith only [he]

/-- **Strict local criterion for every finite correlated loss law.** -/
theorem strictLocal_iff (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1) :
    (∃ δ : ℝ, 0 < δ ∧ StrictLocal X u δ) ↔
    ∀ T : Finset ι, T.Nonempty →
      (∑ a with T ⊆ X a, u a) < ∑ a with T ⊆ (X a)ᶜ, u a := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact h.support hu hδ
  intro h
  obtain ⟨h₀, q, hq, hq', ho⟩ := strict_odds_of_support hp hu h
  have hδ : 0 < 2 * q - 1 := by linarith
  exact ⟨_, hδ, ho.strictLocal hp hu h₀ hq' hδ.le (by linarith) (by linarith)⟩

end PatternLoss
