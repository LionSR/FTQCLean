/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.FiniteRisk

/-!
# Feasible probabilities for two neighboring mask sizes

Give each distinct mask of size `t` or `t-1` mass `p^t`. It suffices
that the masks through any one site involve at most `1/p` sites,
and that the expected number of faults `np` is at most `t-1`.
These conditions do not involve the total number of masks.
-/

open Finset

namespace BadFamily

variable {ι : Type} [DecidableEq ι] {F : BadFamily ι} {t : ℕ} {p : ℝ}
  {N : ι → Finset ι} {A : Finset ι}

private theorem card_near (ht : ∀ X ∈ F, t - 1 ≤ X.card ∧ X.card ≤ t)
    (hn : ∀ X ∈ F, ∀ a ∈ X, X ⊆ N a) {a : ι} (ha : a ∈ A) :
    #{X ∈ F | A ⊆ X} ≤ (N a).card.choose (t - A.card) := by
  let B (X : Finset ι) := if X.card = t then X \ A else insert a (X \ A)
  have he (X) (hx : X ∈ F.filter (A ⊆ ·)) : A ∪ B X = X := by
    have h := (mem_filter.mp hx).2
    unfold B
    split
    · exact union_sdiff_of_subset h
    · rw [union_insert, union_sdiff_of_subset h, insert_eq_of_mem (h ha)]
  rw [← card_powersetCard]
  refine card_le_card_of_injOn B ?_ fun X hx Y hy e =>
    (he X hx).symm.trans ((congrArg (A ∪ ·) e).trans (he Y hy))
  intro X hx
  obtain ⟨h, he'⟩ := mem_filter.mp hx
  have hi := hn X h a (he' ha)
  have hw := ht X h
  have ha' := card_le_card he'
  apply mem_powersetCard.mpr
  unfold B
  split
  · exact ⟨sdiff_subset.trans hi, by rw [card_sdiff_of_subset he']; omega⟩
  · refine ⟨insert_subset (hi (he' ha)) (sdiff_subset.trans hi), ?_⟩
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 ha), card_sdiff_of_subset he']
    omega

theorem local_load_nonempty (ht : ∀ X ∈ F, t - 1 ≤ X.card ∧ X.card ≤ t)
    (hn : ∀ X ∈ F, ∀ a ∈ X, X ⊆ N a) (hp : 0 ≤ p) (hN : ∀ a, (N a).card * p ≤ 1)
    (ha : A.Nonempty) :
    p ^ t * #{X ∈ F | A ⊆ X} ≤ p ^ A.card := by
  obtain ⟨a, ha⟩ := ha
  by_cases he : (F.filter (A ⊆ ·)).Nonempty
  · obtain ⟨X, hx⟩ := he
    obtain ⟨hx, hA⟩ := mem_filter.mp hx
    have hle := (card_le_card hA).trans (ht X hx).2
    have hc := (card_near ht hn ha).trans (Nat.choose_le_pow ..)
    have hc' : (#{X ∈ F | A ⊆ X} : ℝ) ≤ ((N a).card : ℝ) ^ (t - A.card) := by exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_left hc' (pow_nonneg hp t)).trans ?_
    calc
      _ = p ^ A.card * ((N a).card * p) ^ (t - A.card) := by
        rw [mul_pow, mul_left_comm, ← pow_add, Nat.add_sub_of_le hle, mul_comm]
      _ ≤ p ^ A.card := mul_le_of_le_one_right (pow_nonneg hp _)
        (pow_le_one₀ (mul_nonneg (by positivity) hp) (hN a))
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, mul_zero]
    exact pow_nonneg hp _

theorem local_load [Fintype ι] (ht : ∀ X ∈ F, t - 1 ≤ X.card ∧ X.card ≤ t)
    (hn : ∀ X ∈ F, ∀ a ∈ X, X ⊆ N a) (hp : 0 ≤ p) (hN : ∀ a, (N a).card * p ≤ 1)
    (ht₀ : 2 ≤ t) (hnp : Fintype.card ι * p ≤ ((t - 1 : ℕ) : ℝ)) (A : Finset ι) :
    p ^ t * #{X ∈ F | A ⊆ X} ≤ p ^ A.card := by
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simp only [empty_subset, filter_true, card_empty, pow_zero]
    have he : F.card * (t - 1) ≤ ∑ i, #{X ∈ F | i ∈ X} := by
      have hh : F.card * (t - 1) ≤ ∑ X ∈ F, X.card := by
        simpa using sum_le_sum (s := F) fun X hx => (ht X hx).1
      refine hh.trans (le_of_eq ?_)
      simp only [card_filter]
      rw [sum_comm]
      simp
    have hsum : p ^ t * ∑ i, (#{X ∈ F | i ∈ X} : ℝ) ≤ Fintype.card ι * p := by
      rw [mul_sum]
      simpa using sum_le_sum (s := univ) fun i _ =>
        local_load_nonempty ht hn hp hN (singleton_nonempty i)
    have hf : (F.card : ℝ) * ((t - 1 : ℕ) : ℝ) ≤ ∑ i, (#{X ∈ F | i ∈ X} : ℝ) := by
      exact_mod_cast he
    apply le_of_mul_le_mul_right _ (show 0 < ((t - 1 : ℕ) : ℝ) by
      exact_mod_cast (by omega : 0 < t - 1))
    rw [one_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hf (pow_nonneg hp _)).trans (hsum.trans hnp)
  · exact local_load_nonempty ht hn hp hN ha

open FinitePacking

private theorem sum_price [Fintype ι] (s : Finset (Finset ι)) (z : Finset ι → ℝ) :
    ∑ i ∈ s, price z i = ∑ A, z A * #{i ∈ s | A ⊆ i} := by
  simp only [price]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  simp only [maskCharge, id_eq, mul_ite, mul_one, mul_zero, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_comm]

/-- These masks can be charged simultaneously at rate `p^t`. -/
theorem local_price [Fintype ι] (ht : ∀ X ∈ F, t - 1 ≤ X.card ∧ X.card ≤ t)
    (hn : ∀ X ∈ F, ∀ a ∈ X, X ⊆ N a) (hp : 0 ≤ p) (hN : ∀ a, (N a).card * p ≤ 1)
    (ht₀ : 2 ≤ t) (hnp : Fintype.card ι * p ≤ ((t - 1 : ℕ) : ℝ))
    {z : Finset ι → ℝ} (hz : ∀ A, 0 ≤ z A) :
    p ^ t * ∑ X ∈ F, price z X ≤ ∑ A, z A * p ^ A.card := by
  rw [sum_price, mul_sum]
  refine sum_le_sum fun A _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (local_load ht hn hp hN ht₀ hnp A) (hz A)

end BadFamily
