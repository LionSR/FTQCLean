/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MoveToFront
import Mathlib.Order.Interval.Finset.Nat

/-!
# LRU paging is `k`-competitive (Sleator–Tarjan)

A cache holds at most `k` pages; serving a request for a page not in the cache is a **fault**.
A (demand-paging) algorithm is a sequence of caches `C t` (`C t` = cache before request `t`)
with `|C t| ≤ k`, `σ t ∈ C (t + 1)` and `C (t + 1) ⊆ insert (σ t) (C t)`.

**LRU** keeps the `k` most recently used pages: it is the first `k` entries of the move-to-front
list (`MoveToFront.before`), so it faults at `t` iff at least `k` pages are ahead of `σ t` in that
list.

* `Paging.phases`: the requests split greedily into phases `[b i, b (i+1))` with at most `k`
  distinct pages, every phase but the last followed by a request for a `(k+1)`-st page.
* `Paging.lru_faults_le`: LRU faults at most once per page in a phase, so at most `k m` times.
* `Paging.alg_faults_ge`: every algorithm faults in each window `(b i, b (i+1)]`: those requests
  and `σ (b i)` involve `k + 1` distinct pages, which cannot all be in the cache after `b i`
  without a load.
* `Paging.lru_competitive`: `faults_LRU ≤ k (faults_ALG + 1)` for every algorithm.

## References

* D. D. Sleator, R. E. Tarjan, *Amortized efficiency of list update and paging rules*, CACM 28
  (1985).
-/

namespace Paging

open Finset MoveToFront

variable {α : Type*} [DecidableEq α] (σ : ℕ → α) (k : ℕ)

/-- A demand-paging algorithm with cache size `k`: `C t` is the cache before request `t`. -/
structure IsAlg (C : ℕ → Finset α) : Prop where
  card_le : ∀ t, (C t).card ≤ k
  serve : ∀ t, σ t ∈ C (t + 1)
  demand : ∀ t, C (t + 1) ⊆ insert (σ t) (C t)

/-- Number of faults of an algorithm on the first `T` requests. -/
def algFaults (C : ℕ → Finset α) (T : ℕ) : ℕ := ((range T).filter fun t => σ t ∉ C t).card

/-- LRU faults at time `t`: at least `k` pages are ahead of `σ t` in the recency list. -/
abbrev LRUFault [Fintype α] (r0 : α → ℕ) (t : ℕ) : Prop :=
  k ≤ (univ.filter fun y => before σ r0 t y (σ t) = true).card

/-- Number of LRU faults on the first `T` requests. -/
def lruFaults [Fintype α] (r0 : α → ℕ) (T : ℕ) : ℕ :=
  ((range T).filter fun t => LRUFault σ k r0 t).card

/-- Pages ahead of `x` in the recency list were requested since the last request of `x`. -/
lemma recent (r0 : α → ℕ) {t u : ℕ} (htu : t < u) {y : α}
    (h : before σ r0 u y (σ t) = true) : ∃ w, t < w ∧ w < u ∧ σ w = y := by
  induction u with
  | zero => omega
  | succ u ih =>
    rw [before_succ] at h
    obtain ⟨hne, hy | ⟨hx, hb⟩⟩ := h
    · refine ⟨u, ?_, by omega, hy.symm⟩
      rcases Nat.lt_or_ge t u with h | h
      · exact h
      · exact absurd (by rw [show u = t by omega] at hy; exact hy) hne
    · rcases Nat.lt_or_ge t u with h | h
      · obtain ⟨w, h1, h2, h3⟩ := ih h hb
        exact ⟨w, h1, by omega, h3⟩
      · exact absurd (by rw [show u = t by omega]) hx

/-- **LRU in a phase**: if the requests in `[s, e)` involve at most `k` pages, LRU faults at most
`k` times there (at most once per page). -/
theorem lru_block [Fintype α] (r0 : α → ℕ) {s e : ℕ}
    (hD : ((Ico s e).image σ).card ≤ k) :
    ((Ico s e).filter fun t => LRUFault σ k r0 t).card ≤ k := by
  refine le_trans (card_le_card_of_injOn σ (fun t ht => ?_) ?_) hD
  · exact mem_image_of_mem σ (mem_filter.mp ht).1
  · intro t ht t' ht' heq
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico] at ht ht'
    by_contra hne
    -- WLOG `t < t'`: the later request finds fewer than `k` pages ahead
    have key : ∀ a b, s ≤ a → b < e → a < b → σ a = σ b → ¬ LRUFault σ k r0 b := by
      intro a b ha hb hab he hf
      have hsub : (univ.filter fun y => before σ r0 b y (σ b) = true) ⊆
          ((Ico s e).image σ).erase (σ b) := by
        intro y hy
        rw [mem_filter] at hy
        rw [← he] at hy
        obtain ⟨w, hw1, hw2, hw3⟩ := recent σ r0 hab hy.2
        refine mem_erase.mpr ⟨fun h => ?_, mem_image.mpr ⟨w, mem_Ico.mpr ⟨by omega, by omega⟩, hw3⟩⟩
        exact ne_of_before σ r0 hy.2 (h.trans he.symm)
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_image_of_mem σ (mem_Ico.mpr ⟨by omega, hb⟩))] at this
      unfold LRUFault at hf
      have hpos : 0 < ((Ico s e).image σ).card :=
        card_pos.mpr ⟨σ b, mem_image_of_mem σ (mem_Ico.mpr ⟨by omega, hb⟩)⟩
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact key t t' ht.1.1 ht'.1.2 h heq ht'.2
    · exact key t' t ht'.1.1 ht.1.2 h heq.symm ht.2

/-- **Every algorithm faults in a window with `k + 1` pages**: if the requests in `[s, e]`
involve more than `k` pages, any algorithm faults at some time in `(s, e]`. -/
theorem alg_window {C : ℕ → Finset α} (hC : IsAlg σ k C) {s e : ℕ}
    (hD : k < ((Icc s e).image σ).card) : ∃ t, s < t ∧ t ≤ e ∧ σ t ∉ C t := by
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  -- the cache only shrinks during the window
  have hshrink : ∀ t, s < t → t ≤ e + 1 → C t ⊆ C (s + 1) := by
    intro t hst hte
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.lt_or_ge s t with h | h
      · have hin := hno t h (by omega)
        refine (hC.demand t).trans ?_
        rw [insert_eq_of_mem hin]
        exact ih h (by omega)
      · rw [show t = s by omega]
  have hsub : (Icc s e).image σ ⊆ C (s + 1) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    rw [mem_Icc] at ht
    rcases Nat.eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact hC.serve s
    · exact hshrink t h (by omega) (hno t h ht.2)
  have := (card_le_card hsub).trans (hC.card_le _)
  omega

/-- A phase decomposition of `[s, T)`: boundaries `s = b 0 < b 1 < ⋯ < b m = T`, phases with at
most `k` pages, each phase but the last followed by a request for a new page. -/
structure Phases (s T m : ℕ) (b : ℕ → ℕ) : Prop where
  zero : b 0 = s
  last : b m = T
  mono : ∀ i < m, b i < b (i + 1)
  small : ∀ i < m, ((Ico (b i) (b (i + 1))).image σ).card ≤ k
  full : ∀ i, i + 1 < m → k < ((Icc (b i) (b (i + 1))).image σ).card

/-- **Greedy phases exist.** -/
theorem phases (hk : 0 < k) (T : ℕ) : ∀ s ≤ T, ∃ m b, Phases σ k s T m b := by
  intro s hs
  induction h : T - s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases Nat.eq_or_lt_of_le hs with rfl | hlt
    · exact ⟨0, fun _ => s, rfl, rfl, by omega, by omega, by omega⟩
    -- the longest admissible phase starting at `s`
    have hex : ∃ e, s < e ∧ e ≤ T ∧ ((Ico s e).image σ).card ≤ k :=
      ⟨s + 1, by omega, hlt, by simp; omega⟩
    classical
    let P := fun d => s < T - d ∧ ((Ico s (T - d)).image σ).card ≤ k
    have hP : ∃ d, P d := by
      obtain ⟨e, h1, h2, h3⟩ := hex
      exact ⟨T - e, by omega, by rwa [show T - (T - e) = e by omega]⟩
    set d := Nat.find hP with hd
    have hdP : P d := Nat.find_spec hP
    set e := T - d with he
    have hse : s < e := hdP.1
    by_cases heT : e = T
    · have h2 := hdP.2
      rw [← he, heT] at h2
      refine ⟨1, fun i => if i = 0 then s else T, rfl, rfl, fun i hi => ?_, fun i hi => ?_,
        fun i hi => by omega⟩
      · obtain rfl : i = 0 := by omega
        simpa using hlt
      · obtain rfl : i = 0 := by omega
        simpa using h2
    · have hd0 : 0 < d := by omega
      have hnot : ¬ P (d - 1) := Nat.find_min hP (by omega)
      have hfull : k < ((Icc s e).image σ).card := by
        simp only [P, not_and, not_le] at hnot
        have := hnot (by omega)
        have heq : Ico s (e + 1) = Icc s e := by ext x; simp only [mem_Ico, mem_Icc]; omega
        rwa [show T - (d - 1) = e + 1 by omega, heq] at this
      obtain ⟨m, b, hb⟩ := ih (T - e) (by omega) e (by omega) rfl
      refine ⟨m + 1, fun i => if i = 0 then s else b (i - 1), rfl, ?_, fun i hi => ?_,
        fun i hi => ?_, fun i hi => ?_⟩
      · simp [hb.last]
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simp [hb.zero, hse]
        · simp only [show i ≠ 0 by omega, ↓reduceIte, show i + 1 ≠ 0 by omega]
          rw [show i + 1 - 1 = i - 1 + 1 by omega]
          exact hb.mono _ (by omega)
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simp only [↓reduceIte, zero_add, one_ne_zero, Nat.sub_self, hb.zero]
          exact hdP.2
        · simp only [show i ≠ 0 by omega, ↓reduceIte, show i + 1 ≠ 0 by omega]
          rw [show i + 1 - 1 = i - 1 + 1 by omega]
          exact hb.small _ (by omega)
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simp only [↓reduceIte, zero_add, one_ne_zero, Nat.sub_self, hb.zero]
          exact hfull
        · simp only [show i ≠ 0 by omega, ↓reduceIte, show i + 1 ≠ 0 by omega]
          rw [show i + 1 - 1 = i - 1 + 1 by omega]
          exact hb.full _ (by omega)

lemma mono_le {s T m : ℕ} {b : ℕ → ℕ} (hb : Phases σ k s T m b) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ m) : b i ≤ b j := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hb.mono j (by omega)).le

/-- **LRU faults at most `k` times per phase.** -/
theorem lru_faults_le [Fintype α] (r0 : α → ℕ) {T m : ℕ} {b : ℕ → ℕ}
    (hb : Phases σ k 0 T m b) : lruFaults σ k r0 T ≤ k * m := by
  have : ∀ j ≤ m, ((range (b j)).filter fun t => LRUFault σ k r0 t).card ≤ k * j := by
    intro j hj
    induction j with
    | zero => simp [hb.zero]
    | succ j ih =>
      have hsplit : range (b (j + 1)) = range (b j) ∪ Ico (b j) (b (j + 1)) := by
        rw [range_eq_Ico, range_eq_Ico,
          Ico_union_Ico_eq_Ico (Nat.zero_le _) (hb.mono j (by omega)).le]
      rw [hsplit, filter_union]
      refine (card_union_le _ _).trans ?_
      have := lru_block σ k r0 (hb.small j (by omega))
      have := ih (by omega)
      rw [Nat.mul_succ]
      omega
  have := this m le_rfl
  rwa [hb.last] at this

/-- **Every algorithm faults at least `m - 1` times.** -/
theorem alg_faults_ge {C : ℕ → Finset α} (hC : IsAlg σ k C) {T m : ℕ} {b : ℕ → ℕ}
    (hb : Phases σ k 0 T m b) : m - 1 ≤ algFaults σ C T := by
  classical
  -- one fault in each window `(b i, b (i + 1)]`, `i + 1 < m`
  have hw : ∀ i, i + 1 < m → ∃ t, b i < t ∧ t ≤ b (i + 1) ∧ σ t ∉ C t :=
    fun i hi => alg_window σ k hC (hb.full i hi)
  choose! f hf1 hf2 hf3 using hw
  have hinj : Set.InjOn f {i | i + 1 < m} := by
    intro i hi j hj hij
    simp only [Set.mem_ofPred_eq] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := mono_le σ k hb (show i + 1 ≤ j by omega) (by omega)
      have := hf2 i hi; have := hf1 j hj
      omega
    · have := mono_le σ k hb (show j + 1 ≤ i by omega) (by omega)
      have := hf2 j hj; have := hf1 i hi
      omega
  have hmaps : ∀ i ∈ range (m - 1), f i ∈ (range T).filter fun t => σ t ∉ C t := by
    intro i hi
    rw [mem_range] at hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hf3 i (by omega)⟩
    have := hf2 i (by omega)
    have := mono_le σ k hb (show i + 1 ≤ m by omega) le_rfl
    rw [hb.last] at this
    -- `f i ≤ b (i+1) < b m = T` unless `i + 1 = m`, excluded
    have h2 := hb.mono (m - 1) (by omega)
    have h3 := mono_le σ k hb (show i + 1 ≤ m - 1 by omega) (by omega)
    rw [show m - 1 + 1 = m by omega, hb.last] at h2
    omega
  have := card_le_card_of_injOn f hmaps fun i hi j hj h =>
    hinj (by simp only [coe_range, Set.mem_Iio] at hi; simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [coe_range, Set.mem_Iio] at hj; simp only [Set.mem_ofPred_eq]; omega) h
  rw [card_range] at this
  exact this

/-- **Sleator–Tarjan: LRU is `k`-competitive.** For every request sequence and every
demand-paging algorithm with cache size `k`, `faults_LRU ≤ k (faults_ALG + 1)`. -/
theorem lru_competitive [Fintype α] (hk : 0 < k) (r0 : α → ℕ) {C : ℕ → Finset α}
    (hC : IsAlg σ k C) (T : ℕ) : lruFaults σ k r0 T ≤ k * (algFaults σ C T + 1) := by
  obtain ⟨m, b, hb⟩ := phases σ k hk T 0 (Nat.zero_le _)
  have h1 := lru_faults_le σ k r0 hb
  have h2 := alg_faults_ge σ k hC hb
  calc lruFaults σ k r0 T ≤ k * m := h1
    _ ≤ k * (algFaults σ C T + 1) := Nat.mul_le_mul_left _ (by omega)

end Paging
