/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Paging
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# No deterministic online paging algorithm is better than `k`-competitive

Work with `k + 1` pages and cache size `k ≥ 1`.

* `PagingLowerBound.lfd`: Belady's offline rule (on a fault, evict the page whose next request
  is furthest in the future). With `k + 1` pages it misses one page at a time; the pages kept
  are requested before the evicted one, so consecutive faults are at least `k` requests apart
  (`PagingLowerBound.fault_gap`), and `k · faults_LFD ≤ T` on every sequence of length `T`
  (`PagingLowerBound.k_mul_lfd_faults_le`).
* `PagingLowerBound.lower_bound` (Sleator–Tarjan 1985): for every deterministic online
  algorithm with cache size `k` and every `T`, the adversary that always requests the page
  missing from the algorithm's cache produces a sequence on which the algorithm faults `T`
  times while an offline algorithm faults at most `T / k` times.

## References

* L. A. Belady, *A study of replacement algorithms for a virtual-storage computer*, IBM Syst. J.
  5 (1966).
* D. D. Sleator, R. E. Tarjan, *Amortized efficiency of list update and paging rules*, CACM 28
  (1985).
-/

namespace PagingLowerBound

open Finset Paging

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (σ : ℕ → α) (T : ℕ)

/-- The next request of `y` in `[t, T)`, or `T` if there is none. -/
noncomputable def nxt (t : ℕ) (y : α) : ℕ :=
  if h : ((Ico t T).filter fun u => σ u = y).Nonempty then
    ((Ico t T).filter fun u => σ u = y).min' h else T

omit [Fintype α] [Nonempty α] in
theorem nxt_spec (t : ℕ) (y : α) :
    (nxt σ T t y < T → t ≤ nxt σ T t y ∧ σ (nxt σ T t y) = y) ∧
      ∀ u, t ≤ u → u < nxt σ T t y → σ u ≠ y := by
  unfold nxt
  split_ifs with h
  · have hm := min'_mem _ h
    rw [mem_filter, mem_Ico] at hm
    refine ⟨fun _ => ⟨hm.1.1, hm.2⟩, fun u htu hu hσ => ?_⟩
    have hu' : u ∈ (Ico t T).filter fun u => σ u = y :=
      mem_filter.2 ⟨mem_Ico.2 ⟨htu, lt_trans hu hm.1.2⟩, hσ⟩
    have := min'_le _ u hu'
    omega
  · refine ⟨fun h' => absurd h' (lt_irrefl _), fun u htu hu hσ => h ⟨u, ?_⟩⟩
    exact mem_filter.2 ⟨mem_Ico.2 ⟨htu, hu⟩, hσ⟩

/-- A page of `S` whose next request is furthest away. -/
noncomputable def far (t : ℕ) (S : Finset α) : α :=
  if h : S.Nonempty then Classical.choose (S.exists_max_image (nxt σ T t) h)
  else Classical.arbitrary α

omit [Fintype α] in
theorem far_spec (t : ℕ) {S : Finset α} (hS : S.Nonempty) :
    far σ T t S ∈ S ∧ ∀ y ∈ S, nxt σ T t y ≤ nxt σ T t (far σ T t S) := by
  unfold far
  simp only [hS, ↓reduceDIte]
  exact Classical.choose_spec (S.exists_max_image (nxt σ T t) hS)

/-- The page missing from Belady's cache before request `t`. -/
noncomputable def Y : ℕ → α
  | 0 => far σ T 0 univ
  | t + 1 => if σ t = Y t then far σ T (t + 1) (univ.erase (σ t)) else Y t

/-- Belady's cache: all pages but `Y t`. -/
noncomputable def lfd (t : ℕ) : Finset α := univ.erase (Y σ T t)

variable {k : ℕ} (hcard : Fintype.card α = k + 1) (hk : 1 ≤ k)
include hcard hk

theorem lfd_isAlg : IsAlg σ k (lfd σ T) where
  card_le t := by
    rw [lfd, card_erase_of_mem (mem_univ _), card_univ, hcard]; omega
  serve t := by
    rw [lfd, mem_erase]
    refine ⟨?_, mem_univ _⟩
    simp only [Y]
    split_ifs with h
    · have hne : (univ.erase (σ t)).Nonempty := by
        rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ, hcard]; omega
      exact fun e => (mem_erase.1 (far_spec σ T (t + 1) hne).1).1 e.symm
    · exact h
  demand t := by
    intro x hx
    rw [lfd, mem_erase] at hx
    rw [mem_insert, lfd, mem_erase]
    by_cases hxt : x = σ t
    · exact Or.inl hxt
    · refine Or.inr ⟨fun e => ?_, mem_univ _⟩
      replace hx := hx.1
      simp only [Y] at hx
      split_ifs at hx with h
      · exact hxt (e.trans h.symm)
      · exact hx e

omit hcard hk in
/-- Between resets the missing page does not change. -/
theorem Y_const {s u : ℕ} (hsu : s ≤ u) (hno : ∀ v, s ≤ v → v < u → σ v ≠ Y σ T v) :
    Y σ T u = Y σ T s := by
  induction u, hsu using Nat.le_induction with
  | base => rfl
  | succ u hsu ih =>
    have h := hno u hsu (by omega)
    simp only [Y, h, ↓reduceIte]
    exact ih fun v hv hvu => hno v hv (by omega)

omit hcard hk [Fintype α] in
/-- The counting step: a fault at `u ≥ s` on the page `far s D` comes after the next requests
of all other pages of `D`. -/
theorem count_step {s u : ℕ} {D : Finset α} (hD : D.Nonempty) (hsu : s ≤ u) (huT : u < T)
    (hσu : σ u = far σ T s D) : (D.erase (far σ T s D)).card ≤ u - s := by
  obtain ⟨hyD, hymax⟩ := far_spec σ T s hD
  set y := far σ T s D
  have hny : nxt σ T s y ≤ u := by
    by_contra h
    exact (nxt_spec σ T s y).2 u hsu (by omega) hσu
  have hmap : ∀ z ∈ D.erase y, nxt σ T s z ∈ Ico s u := by
    intro z hz
    obtain ⟨hzy, hzD⟩ := mem_erase.1 hz
    have hle := hymax z hzD
    have hlt : nxt σ T s z < T := by omega
    obtain ⟨h1, h2⟩ := (nxt_spec σ T s z).1 hlt
    rw [mem_Ico]
    refine ⟨h1, lt_of_le_of_ne (hle.trans hny) fun e => hzy ?_⟩
    rw [← h2, e, hσu]
  have hinj : Set.InjOn (nxt σ T s) (D.erase y) := by
    intro z hz z' hz' e
    have hz1 := hmap z hz
    have hz2 := hmap z' hz'
    rw [mem_Ico] at hz1 hz2
    have a1 := ((nxt_spec σ T s z).1 (by omega)).2
    have a2 := ((nxt_spec σ T s z').1 (by omega)).2
    rw [← a1, ← a2]
    exact congrArg σ e
  have := card_le_card_of_injOn _ hmap hinj
  rwa [Nat.card_Ico] at this

/-- The faults of Belady's rule before time `T`. -/
noncomputable def faults : Finset ℕ := (range T).filter fun u => σ u = Y σ T u

/-- **Consecutive faults are `k` apart.** The first fault is at time `≥ k`, and a fault at `t`
is followed by no fault before `t + k`. -/
theorem fault_gap :
    (∀ u ∈ faults σ T, k ≤ u) ∧ ∀ t ∈ faults σ T, ∀ u ∈ faults σ T, t < u → t + k ≤ u := by
  have huniv : (univ : Finset α).Nonempty := univ_nonempty
  -- first fault after a reset time `s`
  have first : ∀ s u, s ≤ u → u < T → σ u = Y σ T u → (∀ v, s ≤ v → v < u → σ v ≠ Y σ T v) →
      Y σ T u = Y σ T s := fun s u hsu _ _ hno => Y_const σ T hsu hno
  constructor
  · intro u hu
    rw [faults, mem_filter, mem_range] at hu
    -- the earliest fault `u₀ ≤ u`
    have hex : ∃ v, v < T ∧ σ v = Y σ T v := ⟨u, hu.1, hu.2⟩
    set u₀ := Nat.find hex
    obtain ⟨hu₀T, hu₀⟩ := Nat.find_spec hex
    have hmin : ∀ v, 0 ≤ v → v < u₀ → σ v ≠ Y σ T v := fun v _ hv h =>
      Nat.find_min hex hv ⟨by omega, h⟩
    have hY := first 0 u₀ (Nat.zero_le _) hu₀T hu₀ hmin
    have hc := count_step σ T huniv (Nat.zero_le _) hu₀T (hu₀.trans hY)
    rw [card_erase_of_mem (mem_univ _), card_univ, hcard] at hc
    have := Nat.find_min' hex ⟨hu.1, hu.2⟩
    omega
  · intro t ht u hu htu
    rw [faults, mem_filter, mem_range] at ht hu
    have hex : ∃ v, t < v ∧ v < T ∧ σ v = Y σ T v := ⟨u, htu, hu.1, hu.2⟩
    set u₀ := Nat.find hex
    obtain ⟨htu₀, hu₀T, hu₀⟩ := Nat.find_spec hex
    have hmin : ∀ v, t + 1 ≤ v → v < u₀ → σ v ≠ Y σ T v := fun v hv hvu h =>
      Nat.find_min hex hvu ⟨by omega, by omega, h⟩
    have hY := first (t + 1) u₀ (by omega) hu₀T hu₀ hmin
    have hYs : Y σ T (t + 1) = far σ T (t + 1) (univ.erase (σ t)) := by
      simp only [Y, ht.2, ↓reduceIte]
    have hD : (univ.erase (σ t)).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ, hcard]; omega
    have hc := count_step σ T hD (by omega) hu₀T (hu₀.trans (hY.trans hYs))
    rw [card_erase_of_mem (far_spec σ T (t + 1) hD).1, card_erase_of_mem (mem_univ _),
      card_univ, hcard] at hc
    have := Nat.find_min' hex ⟨htu, hu.1, hu.2⟩
    omega

/-- **Belady's rule faults at most `T / k` times.** -/
theorem k_mul_lfd_faults_le : k * algFaults σ (lfd σ T) T ≤ T := by
  obtain ⟨hfirst, hgap⟩ := fault_gap σ T hcard hk
  have hfa : algFaults σ (lfd σ T) T = (faults σ T).card := by
    unfold algFaults faults lfd
    congr 1
    ext u
    simp only [mem_filter, mem_range, mem_erase, mem_univ, and_true, not_not]
  rw [hfa]
  have hmap : ∀ u ∈ faults σ T, u / k ∈ Ico 1 (T / k + 1) := by
    intro u hu
    have h1 := hfirst u hu
    have h2 : u < T := mem_range.1 (mem_filter.1 hu).1
    rw [mem_Ico]
    exact ⟨(Nat.one_le_div_iff (by omega)).2 h1,
      Nat.lt_succ_of_le (Nat.div_le_div_right h2.le)⟩
  have hinj : Set.InjOn (· / k) (faults σ T) := by
    intro u hu v hv e
    simp only at e
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hgap u hu v hv h
      have : u / k + 1 ≤ v / k := by
        rw [← Nat.add_div_right _ (by omega)]; exact Nat.div_le_div_right this
      omega
    · have := hgap v hv u hu h
      have : v / k + 1 ≤ u / k := by
        rw [← Nat.add_div_right _ (by omega)]; exact Nat.div_le_div_right this
      omega
  have hc := card_le_card_of_injOn _ hmap hinj
  rw [Nat.card_Ico, Nat.add_sub_cancel] at hc
  have hc' : (faults σ T).card ≤ T / k := hc
  calc k * (faults σ T).card ≤ k * (T / k) := Nat.mul_le_mul_left k hc'
    _ ≤ T := Nat.mul_div_le T k

omit hcard hk in
/-- A deterministic online paging algorithm: the cache as a function of the request history. -/
structure OnlineAlg (α : Type*) [DecidableEq α] (k : ℕ) where
  cache : List α → Finset α
  card_le : ∀ h, (cache h).card ≤ k
  serve : ∀ h x, x ∈ cache (h ++ [x])
  demand : ∀ h x, cache (h ++ [x]) ⊆ insert x (cache h)

/-- **No deterministic online algorithm is better than `k`-competitive.** For every online
algorithm with cache size `k` on `k + 1` pages and every `T` there is a request sequence on
which it faults on all `T` requests, while Belady's offline rule faults at most `T / k`
times. -/
theorem lower_bound (A : OnlineAlg α k) (T : ℕ) :
    ∃ (σ : ℕ → α) (C : ℕ → Finset α), IsAlg σ k C ∧ algFaults σ C T = T ∧
      k * algFaults σ (lfd σ T) T ≤ T := by
  classical
  have hmiss : ∀ h, ∃ x, x ∉ A.cache h := by
    intro h
    by_contra hn
    push Not at hn
    have := card_le_card (fun x _ => hn x : (univ : Finset α) ⊆ A.cache h)
    rw [card_univ, hcard] at this
    have := A.card_le h
    omega
  choose miss hmiss using hmiss
  let hist : ℕ → List α := fun t => Nat.rec [] (fun _ h => h ++ [miss h]) t
  have hhist : ∀ t, hist (t + 1) = hist t ++ [miss (hist t)] := fun t => rfl
  let σ : ℕ → α := fun t => miss (hist t)
  refine ⟨σ, fun t => A.cache (hist t), ⟨fun t => A.card_le _, fun t => ?_, fun t => ?_⟩, ?_,
    k_mul_lfd_faults_le σ T hcard hk⟩
  · rw [hhist]; exact A.serve _ _
  · rw [hhist]; exact A.demand _ _
  · unfold algFaults
    rw [filter_true_of_mem (fun t _ => hmiss (hist t)), card_range]

end PagingLowerBound
