/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Renewal.Words

/-!
# Extracting a whole cluster from a marked word

A cluster consists of consecutive marks whose successive spacings
are at most w. Suppose that intermediate marks within such a spacing
add nothing to the union of the two endpoints. The union over each
cluster is then determined by its first and last positions. Summing
out the unobserved marks between them gives the renewal coefficients.
-/

open Finset

namespace Renewal

variable {w m n : ℕ} {t : ℝ}

private theorem shift_sum (F : ℕ → ℝ) (d m : ℕ) :
    ∑ i ∈ range m, (if d ≤ i then F i else 0) =
      ∑ j ∈ range (m - d), F (d + j) := by
  have he : (range m).filter (d ≤ ·) = Ico d m := by ext; simp [and_comm]
  rw [← sum_filter, he, sum_Ico_eq_sum_range]

private theorem count_sum (w m : ℕ) (t : ℝ) (F : ℕ → ℝ) :
    ∑ i ∈ range m, count w t i * F i =
      (if 0 < m then F 0 else 0) + t * ∑ d ∈ Ico 1 (w + 1),
        ∑ j ∈ range (m - d), count w t j * F (d + j) := by
  have hi (i) : count w t i * F i = (if i = 0 then F i else 0) +
      t * ∑ d ∈ Ico 1 (w + 1), if d ≤ i then count w t (i - d) * F i else 0 := by
    cases i with
    | zero =>
      have h₀ (d) (hd : d ∈ Ico 1 (w + 1)) : ¬d ≤ 0 := by have := mem_Ico.1 hd; omega
      rw [sum_eq_zero (fun d hd => ite_eq_right (h₀ d hd))]
      simp
    | succ i =>
      rw [count, ite_eq_right (by omega : i + 1 ≠ 0), zero_add, mul_assoc, sum_mul,
        ← sum_filter]
      have he : (Ico 1 (w + 1)).filter (fun d => d ≤ i + 1) =
          Ico 1 (min w (i + 1) + 1) := by
        ext
        simp only [mem_filter, mem_Ico]
        omega
      rw [he, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      congr 1
      refine sum_congr rfl fun d _ => ?_
      rw [show i + 1 - (1 + d) = i - d by omega]
  rw [sum_congr rfl fun i _ => hi i, sum_add_distrib, sum_ite_eq', ← mul_sum, sum_comm]
  simp only [mem_range]
  congr 2
  refine sum_congr rfl fun d _ => ?_
  rw [shift_sum]
  simp only [Nat.add_sub_cancel_left]

/-- Sum over possible cycle lengths r and cluster spans k, with run
length w+k and strictly positive trailing gap. -/
noncomputable def cycles (w : ℕ) (t : ℝ) (n : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ r ∈ range (n + 1), ∑ k ∈ range (r - w), t * count w t k * F r k

theorem cycles_congr {F G : ℕ → ℕ → ℝ}
    (he : ∀ r ≤ n, ∀ k < r - w, F r k = G r k) :
    cycles w t n F = cycles w t n G :=
  sum_congr rfl fun r hr => sum_congr rfl fun k hk => by
    rw [he r (Nat.le_of_lt_succ (mem_range.1 hr)) k (mem_range.1 hk)]

theorem cycles_short (h : n ≤ w) (F : ℕ → ℕ → ℝ) : cycles w t n F = 0 := by
  refine sum_eq_zero fun r hr => ?_
  have := mem_range.1 hr
  simp [show r - w = 0 by omega]

private theorem cycles_step (hn : w < n) (F : ℕ → ℕ → ℝ) :
    cycles w t n F = t * (∑ r ∈ Ico (w + 1) (n + 1), F r 0) +
      t * ∑ d ∈ Ico 1 (w + 1), cycles w t (n - d) (fun r k => F (d + r) (d + k)) := by
  have he : (range (n + 1)).filter (fun r => 0 < r - w) = Ico (w + 1) (n + 1) := by
    ext
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  unfold cycles
  simp only [mul_assoc, ← mul_sum]
  rw [sum_congr rfl fun r _ => count_sum w (r - w) t (F r),
    sum_add_distrib, ← sum_filter, he, ← mul_sum, mul_add]
  congr 3
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd' : d ≤ n := by have := mem_Ico.1 hd; omega
  rw [show n + 1 = d + (n - d + 1) by omega, sum_range_add]
  have h₀ (r) (hr : r ∈ range d) : r - w - d = 0 := by have := mem_range.1 hr; omega
  rw [sum_eq_zero (s := range d) (fun r hr => by rw [h₀ r hr]; simp), zero_add]
  exact sum_congr rfl fun r _ => by rw [show d + r - w - d = r - w by omega]

variable {ι : Type*} [DecidableEq ι] (H : ℕ → Finset ι)

/-- Intermediate marks between two close marks do not enlarge the union. -/
def Contiguous (w : ℕ) : Prop :=
  ∀ (a d i : ℕ), i ≤ d → d ≤ w → H (a + i) ⊆ H a ∪ H (a + d)

/-- All sites reached by a cluster running from a to a+k. -/
def span (a k : ℕ) : Finset ι := (range (k + 1)).biUnion fun i => H (a + i)

@[simp] theorem span_zero (a : ℕ) : span H a 0 = H a := by simp [span]

theorem mem_span {a k : ℕ} {x : ι} :
    x ∈ span H a k ↔ ∃ i ≤ k, x ∈ H (a + i) := by
  simp only [span, mem_biUnion, mem_range, Nat.lt_succ_iff]

variable {H}

private theorem span_add (h : Contiguous H w) (a d k : ℕ) (hd : d ≤ w) :
    span H a (d + k) = H a ∪ span H (a + d) k := by
  ext x
  rw [mem_span, mem_union, mem_span]
  constructor
  · rintro ⟨i, hi, hx⟩
    by_cases h' : i ≤ d
    · rcases mem_union.1 (h a d i h' hd hx) with ha | ha
      · exact Or.inl ha
      exact Or.inr ⟨0, Nat.zero_le _, by simpa using ha⟩
    exact Or.inr ⟨i - d, by omega, by rwa [show a + d + (i - d) = a + i by omega]⟩
  rintro (hx | ⟨i, hi, hx⟩)
  · exact ⟨0, Nat.zero_le _, by simpa using hx⟩
  exact ⟨d + i, by omega, by rwa [← add_assoc]⟩

/-- Extract the first whole cycle. It has length r, of which the first
w+k sites are the run. The relative weight of its hidden marks is
t times the composition count at k. -/
theorem first_cycle (h : Contiguous H w) (t : ℝ) (f : Finset ι → ℝ) (a n : ℕ) :
    word H t f w a n = (if n = 0 then f ∅ else 0) +
      cycles w t n (fun r k => word H t (fun E => f (span H a k ∪ E)) w (a + r) (n - r)) := by
  induction n using Nat.strong_induction_on generalizing a f with
  | ind n ih =>
    rcases le_or_gt n w with hn | hn
    · rw [cycles_short hn, add_zero, word, ite_eq_right (not_lt.2 hn)]
    rw [ite_eq_right (show n ≠ 0 by omega), zero_add, cycles_step hn, next_mark H t f hn,
      ← sum_Ico_consecutive _ (show 1 ≤ w + 1 by omega) (show w + 1 ≤ n + 1 by omega), mul_add,
      add_comm]
    simp only [span_zero]
    congr 2
    refine sum_congr rfl fun d hd => ?_
    have hd' := mem_Ico.1 hd
    rw [ih (n - d) (by omega), ite_eq_right (show n - d ≠ 0 by omega), zero_add]
    refine cycles_congr fun r _ k _ => ?_
    simp only [span_add h a d k (by omega), union_assoc, add_assoc,
      show n - (d + r) = n - d - r by omega]

theorem cycles_add (F G : ℕ → ℕ → ℝ) :
    cycles w t n (fun r k => F r k + G r k) = cycles w t n F + cycles w t n G := by
  simp only [cycles, mul_add, sum_add_distrib]

private theorem triangle (n : ℕ) (P : ℕ → ℕ → ℝ) :
    ∑ r ∈ range (n + 1), ∑ s ∈ range (n - r + 1), P r s =
      ∑ s ∈ range (n + 1), ∑ r ∈ range (n - s + 1), P r s := by
  have he (r) (hr : r ∈ range (n + 1)) :
      range (n - r + 1) = (range (n + 1)).filter (fun s => r + s ≤ n) := by
    ext i
    simp only [mem_filter, mem_range] at hr ⊢
    omega
  rw [sum_congr rfl fun r hr => by rw [he r hr, sum_filter], sum_comm]
  exact sum_congr rfl fun s hs => by rw [he s hs, sum_filter]; simp only [Nat.add_comm s]

private theorem cycles_swap (w n : ℕ) (t : ℝ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    cycles w t n (fun r k => cycles w t (n - r) (F r k)) =
      cycles w t n (fun s l => cycles w t (n - s) (fun r k => F r k s l)) := by
  simp only [cycles, mul_sum]
  rw [sum_congr rfl fun _ _ => sum_comm, triangle]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := range (s - w))]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [mul_left_comm]

/-- Extract the last cycle. Over an array read backwards this gives
the same first-cycle lengths, with the gap preceding the run. -/
theorem last_cycle (h : Contiguous H w) (t : ℝ) (f : Finset ι → ℝ) (a n : ℕ) :
    word H t f w a n = (if n = 0 then f ∅ else 0) +
      cycles w t n (fun r k => word H t (fun E => f (span H (a + (n - r)) k ∪ E))
        w a (n - r)) := by
  induction n using Nat.strong_induction_on generalizing a f with
  | ind n ih =>
    rw [first_cycle h]
    refine congrArg (fun x => (if n = 0 then f ∅ else 0) + x) ?_
    let base (r k : ℕ) := if n - r = 0 then f (span H a k) else 0
    let both (r k s l : ℕ) := word H t
      (fun E => f (span H a k ∪ (span H (a + (n - s)) l ∪ E)))
      w (a + r) (n - r - s)
    refine Eq.trans (b := cycles w t n (fun r k =>
      base r k + cycles w t (n - r) (both r k))) ?_ ?_
    · refine cycles_congr fun r hr k hk => ?_
      rw [ih (n - r) (by omega), union_empty]
      refine congrArg (base r k + ·) ?_
      refine cycles_congr fun s hs l _ => ?_
      unfold both
      rw [show a + r + (n - r - s) = a + (n - s) by omega]
    rw [cycles_add, cycles_swap, ← cycles_add]
    refine cycles_congr fun s _ l _ => ?_
    rw [first_cycle h]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold base
      split_ifs with he
      · rw [he, Nat.add_zero, union_empty]
      rfl
    refine cycles_congr fun r _ k _ => ?_
    unfold both
    simp only [show n - r - s = n - s - r by omega, union_left_comm]

/-- Conservation of total weight after extracting a whole cycle. -/
theorem total_recurrence (w n : ℕ) (t : ℝ) (hn : 0 < n) :
    total w t n = ∑ r ∈ range (n + 1), t * mass w t (r - w) * total w t (n - r) := by
  have hc : Contiguous (fun _ => (∅ : Finset ℕ)) w := fun _ _ _ _ _ => empty_subset _
  have he := first_cycle hc t (fun _ => 1) 0 n
  simp only [word_const, mul_one, hn.ne', ↓reduceIte, zero_add, cycles] at he
  simpa only [← sum_mul, ← mul_sum, mass] using he

end Renewal
