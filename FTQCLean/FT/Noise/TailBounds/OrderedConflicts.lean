/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.BernoulliLaplace

/-!
# Sequential avoidance of ordered conflict sets

The first copy has independent flags on α. A flag j in the second copy
can fire only when the first copy misses N j. The sets N j are ordered
so that every input appears along an interval and successive overlaps
decrease with separation. This includes all sliding windows on a path.

This file isolates the one-coordinate identities for the construction.
All expectations below use independent flags at the same probability p.
-/

open Finset

namespace OrderedConflicts

variable {α : Type*} [DecidableEq α] {n D : ℕ}

/-- A first-copy coordinate is read on an interval of second-copy
positions. Two footprints d positions apart overlap on at most D − d
coordinates, including a single footprint's size at d = 0. -/
structure Windows (N : Fin n → Finset α) (D : ℕ) : Prop where
  interval : ∀ {k j i}, k ≤ j → j ≤ i → N k ∩ N i ⊆ N j
  overlap : ∀ {j i}, j ≤ i → #(N i ∩ N j) ≤ D + j.val - i.val

/-- Multiply by the indicator of missing U. -/
def cut (U : Finset α) (f : Finset α → ℝ) (A : Finset α) : ℝ :=
  if Disjoint U A then f A else 0

/-- Invariance to a change of one input bit. -/
def Fresh (a : α) (f : Finset α → ℝ) : Prop := ∀ A, f (insert a A) = f A

theorem Fresh.erase {a : α} {f : Finset α → ℝ} (h : Fresh a f) (A : Finset α) :
    f (A.erase a) = f A := by
  rw [← h (A.erase a), insert_erase_eq_insert, h A]

theorem Fresh.cut_of_notMem {a : α} {f : Finset α → ℝ} (h : Fresh a f)
    {U : Finset α} (ha : a ∉ U) : Fresh a (cut U f) := by
  intro A
  simp [cut, disjoint_insert_right, ha, h A]

variable [Fintype α]

/-- Expectation under the homogeneous product law. -/
noncomputable def avg (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ A, faultWeight (fun _ => p) A * f A

@[simp] theorem avg_one (p : ℝ) : avg p (fun _ : Finset α => 1) = 1 := by
  simp [avg, sum_faultWeight]

theorem avg_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Finset α → ℝ}
    (h : ∀ A, f A ≤ g A) : avg p f ≤ avg p g :=
  sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h A)
    (faultWeight_nonneg (fun _ => hp) (fun _ => hp') A)

theorem avg_cut_sub (p : ℝ) (f g : Finset α → ℝ) (U : Finset α) :
    avg p (cut U fun A => f A - p * g A) =
      avg p (cut U f) - p * avg p (cut U g) := by
  simp only [avg, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  unfold cut
  split_ifs <;> ring

theorem avg_div (p : ℝ) (f : Finset α → ℝ) (r : ℝ) :
    avg p (fun A => f A / r) = avg p f / r := by
  simp only [avg, div_eq_mul_inv, ← mul_assoc, ← sum_mul]

theorem avg_cut_else (p : ℝ) (f g : Finset α → ℝ) (T : Finset α) :
    avg p (cut T fun A => (f A - p * g A) / (1 - p)) =
      (avg p (cut T f) - p * avg p (cut T g)) / (1 - p) := by
  rw [← avg_cut_sub, ← avg_div]
  exact congrArg _ (funext fun A => by simp [cut, ite_div])

/-- Resampling a coordinate outside the support of both branches. -/
theorem avg_switch (p : ℝ) {a : α} {f g : Finset α → ℝ} (hf : Fresh a f) (hg : Fresh a g) :
    avg p (fun A => if a ∈ A then f A else g A) = p * avg p f + (1 - p) * avg p g := by
  unfold avg
  rw [sum_faultWeight_resample (fun _ => p) a (fun A => if a ∈ A then f A else g A)]
  simp only [mem_insert_self, ite_true, notMem_erase, ite_false, hf _, hg.erase]

/-- Missing an entirely fresh set has exactly its original probability
even after reweighting by f. -/
theorem avg_cut_of_fresh (p : ℝ) (f : Finset α → ℝ) (U : Finset α)
    (h : ∀ a ∈ U, Fresh a f) :
    avg p (cut U f) = (1 - p) ^ U.card * avg p f := by
  induction U using Finset.induction_on with
  | empty => simp [show cut ∅ f = f by ext; simp [cut]]
  | @insert a U ha ih =>
    have hi : cut (insert a U) f = fun A => if a ∈ A then 0 else cut U f A := by
      ext A
      by_cases ha' : a ∈ A <;> simp [cut, disjoint_insert_left, ha']
    rw [hi, avg_switch p (fun _ => rfl) ((h a (mem_insert_self _ _)).cut_of_notMem ha),
      ih (fun b hb => h b (mem_insert_of_mem hb)), card_insert_of_notMem ha, pow_succ]
    simp only [avg, mul_zero, sum_const_zero]
    ring

/-- The two branches are the conditional densities when the next flag
fires and when it does not fire, respectively. -/
noncomputable def split (p : ℝ) (a : α) (f g : Finset α → ℝ) (C : Finset α) : ℝ :=
  if a ∈ C then g C else (f C - p * g C) / (1 - p)

/-- A later step preserves all previous marginals. For an avoidance
event containing the pivot it subtracts exactly the firing contribution. -/
theorem avg_cut_split {p : ℝ} (hp' : p < 1) {a : α} {f g : Finset α → ℝ}
    (hf : Fresh a f) (hg : Fresh a g) (T : Finset α) :
    avg p (cut T (split p a f g)) =
      if a ∈ T then avg p (cut (T.erase a) f) - p * avg p (cut (T.erase a) g)
      else avg p (cut T f) := by
  have hq : 1 - p ≠ 0 := (sub_pos.2 hp').ne'
  let v C := (f C - p * g C) / (1 - p)
  have hv : Fresh a v := fun C => by simp [v, hf C, hg C]
  have he (U : Finset α) :
      (1 - p) * avg p (cut U v) = avg p (cut U f) - p * avg p (cut U g) := by
    unfold v
    rw [avg_cut_else, mul_div_cancel₀ _ hq]
  split_ifs with ha
  · have h : cut T (split p a f g) =
        fun C => if a ∈ C then 0 else cut (T.erase a) v C := by
      ext C
      have he' : Disjoint T C ↔ a ∉ C ∧ Disjoint (T.erase a) C := by
        rw [← disjoint_insert_left, insert_erase ha]
      by_cases hac : a ∈ C <;> simp [cut, split, v, he', hac]
    rw [h, avg_switch p (fun _ => rfl) (hv.cut_of_notMem (notMem_erase _ _)), he]
    simp [avg]
  · have h : cut T (split p a f g) =
        fun C => if a ∈ C then cut T g C else cut T v C := by
      ext C
      by_cases hac : a ∈ C <;> simp [cut, split, v, hac]
    rw [h, avg_switch p (hg.cut_of_notMem ha) (hv.cut_of_notMem ha), he]
    ring

/-- Reweight a density f by conditioning on missing U. -/
noncomputable def clear (p : ℝ) (U : Finset α) (f : Finset α → ℝ) (A : Finset α) : ℝ :=
  cut U f A / avg p (cut U f)

theorem avg_clear {p : ℝ} {f : Finset α → ℝ} {U : Finset α}
    (hs : 0 < avg p (cut U f)) : avg p (clear p U f) = 1 := by
  unfold clear
  rw [avg_div, div_self hs.ne']

/-- Conditional on avoiding U, only the as-yet unread coordinates of V
remain to be avoided. -/
theorem avg_cut_clear {p : ℝ} {f : Finset α → ℝ} {U V : Finset α}
    (hs : 0 < avg p (cut U f)) (hf : ∀ a ∈ V \ U, Fresh a f) :
    avg p (cut V (clear p U f)) = (1 - p) ^ #(V \ U) := by
  have he : cut V (clear p U f) = cut (V \ U) (clear p U f) := by
    ext A
    by_cases h : Disjoint U A
    · have hv : Disjoint V A ↔ Disjoint (V \ U) A := by
        exact ⟨fun hd => hd.mono_left sdiff_subset, fun hd => disjoint_left.2 fun i hi ha =>
          disjoint_left.1 hd (mem_sdiff.2 ⟨hi, disjoint_right.1 h ha⟩) ha⟩
      simp only [cut, hv]
    · simp [cut, clear, h]
  have hg (a) (ha : a ∈ V \ U) : Fresh a (clear p U f) := by
    intro A
    exact congrArg (· / _) ((hf a ha).cut_of_notMem (mem_sdiff.1 ha).2 A)
  rw [he, avg_cut_of_fresh _ _ _ hg, avg_clear hs, mul_one]

/-- A lower bound on the chance s of finding an m-site window clear,
scaled by q^d to avoid divisions. Here d bounds the overlap with the
next window to be tested. -/
def Availability (p : ℝ) (m d : ℕ) (s : ℝ) : Prop :=
  (1 - p) ^ m * (1 - d * p) ≤ (1 - p) ^ d * s

namespace Availability

variable {p s : ℝ} {m d e u : ℕ}

/-- With no previous tests, Bernoulli's inequality suffices. Also
applies immediately after a successful test of an overlapping window. -/
theorem initial (hp : 0 ≤ p) (hp' : p < 1) (hu : u ≤ m) (d : ℕ) :
    Availability p m d ((1 - p) ^ u) := by
  have hq := sub_pos.2 hp'
  have h : 1 - d * p ≤ (1 - p) ^ d := by
    simpa only [mul_neg, sub_eq_add_neg] using
      one_add_mul_le_pow (show -2 ≤ -p by linarith) d
  rw [Availability, mul_comm ((1 - p) ^ d)]
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg hq.le _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le (sub_le_self 1 hp) hu)
      (pow_nonneg hq.le _))

/-- A failed test uses one unit of overlap. Beyond the range of the
footprint, the previous bound remains unchanged. -/
theorem update (h : Availability p m d s) (hp : 0 ≤ p) (hp' : p < 1)
    (hu : m ≤ u + d) (he : e = d + 1 ∨ d = 0 ∧ e = 0) :
    Availability p m e ((s - p * (1 - p) ^ u) / (1 - p)) := by
  have hq := sub_pos.2 hp'
  have hpow := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hq.le (sub_le_self 1 hp) hu) hp
  rw [pow_add] at hpow
  unfold Availability at *
  rw [← mul_div_assoc, le_div_iff₀ hq]
  rcases he with rfl | ⟨rfl, rfl⟩
  · rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have ht := mul_le_mul_of_nonneg_right h hq.le
    have ht' := mul_le_mul_of_nonneg_right hpow hq.le
    linarith only [ht, ht']
  · simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, one_mul, mul_one] at *
    linarith only [h, hpow]

/-- At the actual test, the required success probability is available. -/
theorem at_test (h : Availability p m d s) (hp : 0 ≤ p) (hp' : p < 1)
    (hpos : 0 ≤ 1 - d * p) (hm : m ≤ d) :
    1 - d * p ≤ s := by
  have hq := sub_pos.2 hp'
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hq.le (sub_le_self 1 hp) hm) hpos).trans h) (pow_pos hq _)

end Availability

end OrderedConflicts
