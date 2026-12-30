/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Measurement.ParitySplit

/-!
# An adaptive binary decision tree with one additional query

For a list of at most 2^h distinct vectors, h+1 linear queries suffice
to identify the vector. The proof uses a strict square root bound except
for the two sizes handled by the sum of the elements of the list.
The bound counts queries. It does not account for the cost of realizing
each query by local Clifford operations.
-/

namespace Reliability.Parity

noncomputable section

variable {ι : Type} [Fintype ι]

/-- At each step choose a binary linear form depending on the preceding answers.
The two trees below the node identify their lists in the remaining depth. -/
def Separates : ℕ → Finset (ι → F2) → Prop
  | 0, S => S.card ≤ 1
  | k + 1, S => ∃ z, Separates k (left S z) ∧ Separates k (right S z)

/-- A bound on the number of possibilities in each half after a single query. -/
def Halves (m : ℕ) (S : Finset (ι → F2)) : Prop :=
  ∃ z, (left S z).card ≤ m ∧ (right S z).card ≤ m

theorem small {m : ℕ} (S : Finset (ι → F2)) (h : S.card ≤ m) : Halves m S := by
  have := sizes S 0
  exact ⟨0, by omega, by omega⟩

theorem ordinary {m t : ℕ} (S : Finset (ι → F2)) (h : S.card ≤ t)
    (hm : 1 ≤ m) (hsize : t ≤ 2 * m)
    (hgap : t ≤ (2 * (m + 1) - t) ^ 2) : Halves m S := by
  by_cases hs : S.card ≤ m
  · exact small S hs
  obtain ⟨z, hz⟩ := square_split S (hm.trans_lt (lt_of_not_ge hs))
  have he : (t : ℤ) ≤ (2 * ((m : ℤ) + 1) - t) ^ 2 := by
    have h' : (t : ℤ) ≤ (((2 * (m + 1) - t : ℕ) : ℤ)) ^ 2 := by exact_mod_cast hgap
    rw [Nat.cast_sub (by omega)] at h'
    push_cast at h'
    exact h'
  have hd := sq_lt_sq.mp (hz.trans_le ((Int.ofNat_le.mpr h).trans he))
  rw [abs_of_nonneg (show (0 : ℤ) ≤ 2 * ((m : ℤ) + 1) - t by omega),
    abs_lt, bias] at hd
  have := sizes S z
  exact ⟨z, by omega, by omega⟩

theorem eight (S : Finset (ι → F2)) (h : S.card ≤ 8) : Halves 4 S := by
  by_cases ht : S.card ≤ 7
  · exact ordinary S ht (by decide) (by decide) (by decide)
  have he : S.card = 8 := by omega
  obtain ⟨z, hz⟩ := split S (c := 6) (by decide) (by norm_num [he])
  have hs := sizes S z
  rw [bias_eq, he] at hz
  have : (right S z).card = 4 := by
    have hu : (right S z).card ≤ 8 := by omega
    generalize (right S z).card = n at *
    interval_cases n <;> first | decide | exact absurd hz (by decide)
  exact ⟨z, by omega, by omega⟩

theorem twenty_six (S : Finset (ι → F2)) (h : S.card ≤ 26) : Halves 14 S := by
  by_cases ht : S.card ≤ 25
  · exact ordinary S ht (by decide) (by decide) (by decide)
  have he : S.card = 26 := by omega
  obtain ⟨z, hz⟩ := split S (c := 10) (by decide) (by norm_num [he])
  have hs := sizes S z
  rw [bias_eq, he] at hz
  have : 12 ≤ (right S z).card ∧ (right S z).card ≤ 14 := by
    have hu : (right S z).card ≤ 26 := by omega
    generalize (right S z).card = n at *
    interval_cases n <;> first | decide | exact absurd hz (by decide)
  exact ⟨z, by omega, by omega⟩

theorem step {k m : ℕ} {S : Finset (ι → F2)} (h : Halves m S)
    (ih : ∀ T : Finset (ι → F2), T.card ≤ m → Separates k T) : Separates (k + 1) S := by
  obtain ⟨z, hl, hr⟩ := h
  exact ⟨z, ih _ hl, ih _ hr⟩

theorem two (S : Finset (ι → F2)) (h : S.card ≤ 2) : Separates 1 S :=
  step (ordinary (m := 1) S h (by decide) (by decide) (by decide)) fun _ ht ↦ ht

theorem four (S : Finset (ι → F2)) (h : S.card ≤ 4) : Separates 2 S :=
  step (ordinary (m := 2) S h (by decide) (by decide) (by decide)) two

theorem depth_three (S : Finset (ι → F2)) (h : S.card ≤ 8) : Separates 3 S :=
  step (eight S h) four

theorem depth_four (S : Finset (ι → F2)) (h : S.card ≤ 14) : Separates 4 S :=
  step (ordinary (m := 8) S h (by decide) (by decide) (by decide)) depth_three

theorem depth_five (S : Finset (ι → F2)) (h : S.card ≤ 26) : Separates 5 S :=
  step (twenty_six S h) depth_four

theorem depth_six (S : Finset (ι → F2)) (h : S.card ≤ 47) : Separates 6 S :=
  step (ordinary (m := 26) S h (by decide) (by decide) (by decide)) depth_five

private def width (h : ℕ) : ℝ := Real.sqrt (2 ^ h) + 5 / 4

private theorem width_pos (h : ℕ) : 1 ≤ width h := by
  unfold width
  linarith [Real.sqrt_nonneg ((2 : ℝ) ^ h)]

private theorem width_step (h : ℕ) :
    width (h + 1) ^ 2 + width (h + 1) ≤ 2 * width h ^ 2 := by
  unfold width
  rw [pow_succ (2 : ℝ) h, Real.sqrt_mul (by positivity)]
  have he := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have he' : Real.sqrt 2 ≤ 10 / 7 := (Real.sqrt_le_iff).mpr (by norm_num)
  have ha := mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg ((2 : ℝ) ^ h))
  nlinarith only [ha, congrArg (fun x : ℝ ↦ (Real.sqrt (2 ^ h)) ^ 2 * x) he]

private theorem next_size {a b h : ℕ}
    (hsize : ((a : ℝ) + b) ≤ width (h + 1) ^ 2)
    (hd : ((a : ℝ) - b) ^ 2 < (a : ℝ) + b) : (a : ℝ) ≤ width h ^ 2 := by
  have he : (a : ℝ) - b < width (h + 1) := by
    have := sq_lt_sq.mp (hd.trans_le hsize)
    rw [abs_of_nonneg (show 0 ≤ width (h + 1) from le_trans zero_le_one (width_pos _))] at this
    exact (le_abs_self _).trans_lt this
  linarith only [he, hsize, width_step h]

private theorem large (h : ℕ) (hh : 5 ≤ h) :
    ∀ S : Finset (ι → F2), (S.card : ℝ) ≤ width h ^ 2 → Separates (h + 1) S := by
  induction h, hh using Nat.le_induction with
  | base =>
    intro S h
    have h₅ : width 5 ^ 2 < 48 := by
      have ha : Real.sqrt ((2 : ℝ) ^ 5) ≤ 17 / 3 := Real.sqrt_le_iff.mpr (by norm_num)
      unfold width
      have hb := add_le_add_left ha (5 / 4 : ℝ)
      exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hb 2) (by norm_num)
    have hc : S.card < 48 := by exact_mod_cast h.trans_lt h₅
    exact depth_six S (by omega)
  | succ h _ ih =>
    intro S hs
    by_cases h0 : S.card ≤ 1
    · refine step (small S h0) fun T ht ↦ ih T ?_
      have hc : (T.card : ℝ) ≤ 1 := by exact_mod_cast ht
      nlinarith [width_pos h]
    obtain ⟨z, hz⟩ := square_split S (lt_of_not_ge h0)
    rw [bias, ← sizes S z] at hz
    rw [← sizes S z, Nat.cast_add] at hs
    have hd : (((left S z).card : ℝ) - (right S z).card) ^ 2 <
        ((left S z).card : ℝ) + (right S z).card := by exact_mod_cast hz
    refine ⟨z, ih _ (next_size hs hd), ih _ (next_size (b := (left S z).card) ?_ ?_)⟩
    · rwa [add_comm]
    · rwa [sub_sq_comm, add_comm]

/-- Every list of size at most 2^h is resolved by at most h+1
adaptive parity queries, in arbitrary finite binary dimension. -/
theorem one_more {h : ℕ} (S : Finset (ι → F2)) (hS : S.card ≤ 2 ^ h) :
    Separates (h + 1) S := by
  by_cases hh : 5 ≤ h
  · apply large h hh
    have ha : (S.card : ℝ) ≤ 2 ^ h := by exact_mod_cast hS
    unfold width
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 ^ h by positivity),
      Real.sqrt_nonneg ((2 : ℝ) ^ h)]
  interval_cases h
  · exact two S (by norm_num at hS; omega)
  · exact four S (by norm_num at hS; omega)
  · exact depth_three S (by norm_num at hS; omega)
  · exact depth_four S (by norm_num at hS; omega)
  · exact depth_five S (by norm_num at hS; omega)


end

end Reliability.Parity
