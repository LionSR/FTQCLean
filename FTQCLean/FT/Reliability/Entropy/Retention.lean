/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy deficits on randomly retained sites

An instrument acts separately on disjoint groups of sites. For any union of
groups the increase of the entropy deficit is at least the sum of the appropriate
mutual information terms. The finite comparison below replaces complete groups
by independently chosen sites. Its hypotheses on the two set functions isolate
the entropy inequalities used in the proof.

The letter `p` denotes a retention probability.
-/

open Finset

namespace Reliability.Retention

noncomputable section

variable {α : Type*} [DecidableEq α]

/-- Expected value of a set function after retaining each listed site
independently with probability `p` and including `s` unconditionally. -/
def avg (p : ℝ) : List α → (Finset α → ℝ) → Finset α → ℝ
  | [], f, s => f s
  | i :: l, f, s => (1 - p) * avg p l f s + p * avg p l f (insert i s)

/-- Supermodularity expressed by increasing marginal increments. -/
def IncreasingDifferences (f : Finset α → ℝ) : Prop :=
  ∀ (i : α) (s t : Finset α), s ⊆ t → i ∉ t →
    f (insert i s) - f s ≤ f (insert i t) - f t

variable {f g : Finset α → ℝ} {p q : ℝ}

theorem avg_append (p : ℝ) (u v : List α) (f : Finset α → ℝ) (s : Finset α) :
    avg p (u ++ v) f s = avg p u (avg p v f) s := by
  induction u generalizing s with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, avg, ih]

theorem avg_mono (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : Monotone f) (l : List α) :
    Monotone (avg p l f) := by
  induction l with
  | nil => exact hm
  | cons i l ih =>
    intro s t hst
    simp only [avg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hst) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih (insert_subset_insert i hst)) hp)

theorem IncreasingDifferences.avg (h : IncreasingDifferences f)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (l : List α) :
    IncreasingDifferences (avg p l f) := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    intro i s t hst hit
    have hu := mul_le_mul_of_nonneg_left (ih i s t hst hit) (sub_nonneg.mpr hp')
    simp only [Reliability.Retention.avg]
    by_cases hij : i = j
    · subst j
      simp only [insert_idem]
      linarith
    have ht := ih i (insert j s) (insert j t) (insert_subset_insert _ hst)
      (by simp [hij, hit])
    rw [insert_comm j i s, insert_comm j i t]
    linarith [mul_le_mul_of_nonneg_left ht hp]

/-- Independent retention gives at most the value for keeping or dropping
the entire group with the same one-site probability. -/
theorem chord (hp : 0 ≤ p) (hp' : p ≤ 1) (h : IncreasingDifferences f)
    {l : List α} (hl : l.Nodup) (s : Finset α) :
    avg p l f s ≤ (1 - p) * f s + p * f (s ∪ l.toFinset) := by
  induction l generalizing s with
  | nil =>
    simp only [avg, List.toFinset_nil, union_empty]
    exact le_of_eq (by ring)
  | cons i l ih =>
    obtain ⟨hit, hd⟩ := List.nodup_cons.mp hl
    have hu : f (insert i s) - f s ≤ f (insert i (s ∪ l.toFinset)) - f (s ∪ l.toFinset) := by
      by_cases hi : i ∈ s
      · rw [insert_eq_of_mem hi, insert_eq_of_mem (mem_union_left _ hi)]
        simp
      exact h i _ _ subset_union_left (by simp [hi, hit])
    simp only [avg, List.toFinset_cons, union_insert, ← insert_union]
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih hd s) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih hd (insert i s)) hp)).trans
    rw [insert_union]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hp (sub_nonneg.mpr hp'))]

/-- The probability of retaining every site already gives a lower
bound for an increasing function. -/
theorem full (hp : 0 ≤ p) (hp' : p ≤ 1) (h : Monotone f) (l : List α)
    (s : Finset α) (hq : q ≤ p ^ l.length) :
    (1 - q) * f s + q * f (s ∪ l.toFinset) ≤ avg p l f s := by
  induction l generalizing s q with
  | nil =>
    simp only [avg, List.toFinset_nil, union_empty]
    exact le_of_eq (by ring)
  | cons i l ih =>
    have h₀ : f s ≤ avg p l f s := by
      simpa using ih s (show 0 ≤ p ^ l.length from pow_nonneg hp _)
    have h₁ := ih (insert i s) (le_refl (p ^ l.length))
    rw [insert_union] at h₁
    simp only [List.length_cons, pow_succ] at hq
    simp only [avg, List.toFinset_cons, union_insert]
    have h₂ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp')
    have h₃ := mul_le_mul_of_nonneg_left h₁ hp
    have h₄ := mul_le_mul_of_nonneg_left (h (subset_insert i s))
      (mul_nonneg hp (sub_nonneg.mpr (pow_le_one₀ hp hp' (n := l.length))))
    have h₅ := h (show s ⊆ insert i (s ∪ l.toFinset) from
      subset_union_left.trans (subset_insert _ _))
    linarith only [h₂, h₃, h₄, mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr h₅)]


/-- Passage from unions of whole groups to independent retention.
The offset allows the entropy drop for a previously selected subcollection
to be carried through the induction. -/
theorem layer (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hpre : IncreasingDifferences f) (hpost : Monotone g)
    (weight : List α → ℝ) (s : Finset α) (off : ℝ) (blocks : List (List α))
    (hn : ∀ u ∈ blocks, u.Nodup) (hpow : ∀ u ∈ blocks, q ≤ p ^ u.length)
    (hbal : ∀ a : List (List α), a.Sublist blocks →
      f (s ∪ a.flatten.toFinset) + off + (a.map weight).sum ≤
        g (s ∪ a.flatten.toFinset)) :
    avg q blocks.flatten f s + off + q * (blocks.map weight).sum ≤
      avg p blocks.flatten g s := by
  induction blocks generalizing s off with
  | nil => simpa [avg] using hbal [] (by simp)
  | cons u v ih =>
    have hd : ∀ w ∈ v, w.Nodup := fun w hw => hn w (List.mem_cons_of_mem u hw)
    have ht : ∀ w ∈ v, q ≤ p ^ w.length :=
      fun w hw => hpow w (List.mem_cons_of_mem u hw)
    have h₀ := ih s off hd ht (fun a ha => hbal a (ha.cons u))
    have h₁ := ih (s ∪ u.toFinset) (off + weight u) hd ht (by
      intro a ha
      have hb := hbal (u :: a) (ha.cons_cons u)
      simp only [List.flatten_cons, List.toFinset_append, List.map_cons, List.sum_cons,
        Finset.union_assoc] at hb ⊢
      linarith only [hb])
    simp only [List.flatten_cons, avg_append, List.map_cons, List.sum_cons]
    have hl := chord hq hq' (hpre.avg hq hq' v.flatten) (hn u (by simp)) s
    have hu := full hp hp' (avg_mono hp hp' hpost v.flatten) u s (hpow u (by simp))
    linarith only [hl, hu, mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq'),
      mul_le_mul_of_nonneg_left h₁ hq]

private theorem bernoulli {x : ℝ} (hx' : x ≤ 1) (m : ℕ) :
    1 - m * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have hn : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith only [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx'),
      mul_nonneg hn (sq_nonneg x)]

/-- The comparison in the instrument lemma, with each group of size
at most a and probability x of losing a site. -/
theorem instrument {x : ℝ} (a : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1) (ha : a * x ≤ 1)
    (hpre : IncreasingDifferences f) (hpost : Monotone g)
    (weight : List α → ℝ) (blocks : List (List α))
    (hn : ∀ u ∈ blocks, u.Nodup) (hs : ∀ u ∈ blocks, u.length ≤ a)
    (hbal : ∀ t : List (List α), t.Sublist blocks →
      f t.flatten.toFinset + (t.map weight).sum ≤ g t.flatten.toFinset) :
    avg (1 - a * x) blocks.flatten f ∅ + (1 - a * x) * (blocks.map weight).sum ≤
      avg (1 - x) blocks.flatten g ∅ := by
  have hp : ∀ u ∈ blocks, 1 - a * x ≤ (1 - x) ^ u.length := by
    intro u hu
    apply le_trans _ (bernoulli hx' _)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs u hu)) hx) 1
  have hab := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hx
  simpa using layer (sub_nonneg.mpr hx') (sub_le_self 1 hx)
    (sub_nonneg.mpr ha) (sub_le_self 1 hab) hpre hpost weight ∅ 0 blocks hn hp
    (by simpa using hbal)

/-- Sum of the marginal gains of adding the sites one by one to s,
each time starting again from s. Repeated sites would be counted repeatedly. -/
def missed (l : List α) (f : Finset α → ℝ) (s : Finset α) : ℝ :=
  (l.map fun i => f (insert i s) - f s).sum

theorem missed_le (h : IncreasingDifferences f) {l : List α} (hl : l.Nodup)
    (s : Finset α) : missed l f s ≤ f (s ∪ l.toFinset) - f s := by
  induction l with
  | nil => simp [missed]
  | cons i l ih =>
    obtain ⟨hit, hd⟩ := List.nodup_cons.mp hl
    have hu : f (insert i s) - f s ≤ f (insert i (s ∪ l.toFinset)) - f (s ∪ l.toFinset) := by
      by_cases hi : i ∈ s
      · rw [insert_eq_of_mem hi, insert_eq_of_mem (mem_union_left _ hi)]
        simp
      exact h i _ _ subset_union_left (by simp [hi, hit])
    have hv := ih hd
    simp only [missed, List.toFinset_cons, union_insert, List.map_cons, List.sum_cons] at hv ⊢
    linarith only [hu, hv]


private def inc (f : Finset α → ℝ) (i : α) (s : Finset α) : ℝ :=
  f (insert i s) - f s

private theorem avg_add (p : ℝ) (l : List α) (s : Finset α) (f g : Finset α → ℝ) :
    avg p l (fun t => f t + g t) s = avg p l f s + avg p l g s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [avg, ih]
    ring

private theorem avg_zero (p : ℝ) (l : List α) (s : Finset α) :
    avg p l (fun _ => 0) s = 0 := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp [avg, ih]

private theorem already (p : ℝ) (l : List α) (f : Finset α → ℝ)
    (i : α) (s : Finset α) (hi : i ∈ s) : avg p l (inc f i) s = 0 := by
  induction l generalizing s with
  | nil => simp [avg, inc, hi]
  | cons j l ih =>
    rw [avg, ih s hi, ih (insert j s) (mem_insert_of_mem hi)]
    ring

private theorem avg_inc (p : ℝ) (l : List α) (f : Finset α → ℝ)
    (i : α) (s : Finset α) (hi : i ∈ l) :
    avg p l (inc f i) s = (1 - p) * avg p (l.erase i) (inc f i) s := by
  induction l generalizing s with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with hij | ht
    · subst j
      rw [avg, already p l f i (insert i s) (mem_insert_self _ _), List.erase_cons_head]
      ring
    by_cases hij : j = i
    · subst j
      rw [avg, already p l f i (insert i s) (mem_insert_self _ _), List.erase_cons_head]
      ring
    rw [List.erase_cons_tail (by simpa using hij), avg, avg, ih s ht, ih _ ht]
    ring

/-- Sum of the expected increases from adjoining one site, with that
site first excluded from the sampling. -/
def slope (p : ℝ) (l : List α) (f : Finset α → ℝ) (s : Finset α) : ℝ :=
  (l.map fun i => avg p (l.erase i) (fun t => f (insert i t) - f t) s).sum

private theorem missed_mean (p : ℝ) (l : List α) (f : Finset α → ℝ) (s : Finset α)
    (u : List α) (hu : ∀ i ∈ u, i ∈ l) :
    avg p l (missed u f) s =
      (1 - p) * (u.map fun i => avg p (l.erase i) (inc f i) s).sum := by
  induction u with
  | nil =>
    change avg p l (fun _ => 0) s = _
    simp [avg_zero]
  | cons i u ih =>
    have hm : missed (i :: u) f = fun t => inc f i t + missed u f t := by
      funext t
      simp only [missed, inc, List.map_cons, List.sum_cons]
    rw [hm, avg_add, avg_inc p l f i s (hu i (by simp)),
      ih (fun j hj => hu j (List.mem_cons_of_mem _ hj)), List.map_cons, List.sum_cons]
    ring

/-- The expected gain summed over all unsampled sites. The remaining factor
is the chance of omitting a specified site from the original sample. -/
theorem avg_missed (p : ℝ) (l : List α) (f : Finset α → ℝ) (s : Finset α) :
    avg p l (missed l f) s = (1 - p) * slope p l f s :=
  missed_mean p l f s l (fun _ hi => hi)

private theorem missed_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (h : IncreasingDifferences f)
    {l : List α} (hl : l.Nodup) (s : Finset α) (u : List α) (hu : ∀ i ∈ u, i ∈ l) :
    avg p u (missed l f) s + avg p u f s ≤ f (s ∪ l.toFinset) := by
  induction u generalizing s with
  | nil =>
    simp only [avg]
    linarith only [missed_le h hl s]
  | cons i u ih =>
    have hi : i ∈ l.toFinset := List.mem_toFinset.mpr (hu i (by simp))
    have ht : ∀ j ∈ u, j ∈ l := fun j hj => hu j (List.mem_cons_of_mem _ hj)
    have h₁ := ih (insert i s) ht
    rw [insert_union, insert_eq_of_mem (mem_union_right _ hi)] at h₁
    simp only [avg]
    linarith only [mul_le_mul_of_nonneg_left (ih s ht) (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left h₁ hp]

/-- The expected sum of conditional deficits, times the omission
probability, is bounded by the difference between the full deficit and
its mean on the retained set. The inequality includes both endpoints. -/
theorem slope_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (h : IncreasingDifferences f)
    {l : List α} (hl : l.Nodup) (s : Finset α) :
    (1 - p) * slope p l f s + avg p l f s ≤ f (s ∪ l.toFinset) := by
  have hb := missed_bound hp hp' h hl s l (fun _ hi => hi)
  rw [missed_mean p l f s l (fun _ hi => hi)] at hb
  exact hb


/-- The potential for an interval whose cumulative arity is the reciprocal
of x. The three inputs are the expected deficit P on a random set,
the entropy S of the noise systems, and a lower bound A on that entropy. -/
def potential (x P S A : ℝ) : ℝ := P + (1 - x) * (S - A)

/-- A decrease in the entropy of the noise systems costs at least that
much entropy drop on the measured register. The estimate retains a
fraction of each new noise increment, even for signed increments. -/
theorem step {x y P Q S T A M u e : ℝ} (hy : y ≤ x) (hx : x ≤ 1) (ht : A ≤ T)
    (hin : S - T + u ≤ M) (hret : P + (1 - x) * M - e ≤ Q) :
    potential x P S A + ((1 - x) * u - e) ≤ potential y Q T A := by
  unfold potential
  linarith only [hret, mul_le_mul_of_nonneg_left hin (sub_nonneg.mpr hx),
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr ht)]

/-- The two-interval inequality before estimating the geometric sums.
In the entropy application, A comes from the recent environments, u
from the new environments and e from noise on the retained sets. -/
theorem charge (n : ℕ) (x P S M u e : ℕ → ℝ) (A : ℝ)
    (hx : ∀ i ≤ n, x i ≤ 1) (hx₀ : 0 ≤ x n) (hp : 0 ≤ P 0)
    (hs : ∀ i ≤ n, A ≤ S i) (hdec : ∀ i < n, x (i + 1) ≤ x i)
    (hin : ∀ i < n, S i - S (i + 1) + u i ≤ M i)
    (hret : ∀ i < n, P i + (1 - x i) * M i - e i ≤ P (i + 1)) :
    A + ∑ i ∈ range n, ((1 - x i) * u i - e i) ≤ P n + S n := by
  let v (i : ℕ) := potential (x i) (P i) (S i) A
  have ha : ∀ k ≤ n, ∑ i ∈ range k, ((1 - x i) * u i - e i) ≤ v k := by
    intro k hk
    induction k with
    | zero =>
      rw [sum_range_zero]
      exact add_nonneg hp (mul_nonneg (sub_nonneg.mpr (hx 0 hk)) (sub_nonneg.mpr (hs 0 hk)))
    | succ k ih =>
      have ht : k < n := hk
      rw [sum_range_succ]
      exact (add_le_add_left (ih ht.le) _).trans
        (step (hdec k ht) (hx k ht.le) (hs _ hk) (hin k ht) (hret k ht))
  have hb := ha n le_rfl
  change _ ≤ potential _ _ _ _ at hb
  unfold potential at hb
  linarith only [hb, mul_nonneg hx₀ (sub_nonneg.mpr (hs n le_rfl))]


end

end Reliability.Retention
