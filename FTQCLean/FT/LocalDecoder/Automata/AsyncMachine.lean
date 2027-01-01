/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Hierarchical.GateDecoder

/-!
# Machines without a common clock and with one rule for all sites

A machine with nearest-neighbour signals (`Pipeline.StreamMachine`) on the torus `(ℤ/L)^D` is run
without a common clock. Every site has a counter of its own rounds, its position, and its last two
states. The sites are activated in an arbitrary order, one at a time (`e k` is the site of the event
`k`). An activated site makes its next round if no neighbour is behind; from a neighbour that is one
round ahead it takes the previous state. This is the "marching soldiers" scheme of P. Berman and
J. Simon, *Investigations of fault-tolerant networks of computers* (STOC 1988), used for local
decoders by E. Lake, arXiv:2506.03266 and arXiv:2510.08056.

* `localRule`: one function for all sites. It uses only the input and the local states of the site
  and its neighbours; the position and the round are read from the local state.
* `asyncRun_eq`: whatever the order of activation, the state of a site after `n` of its own rounds
  is that of the synchronous machine after `n` rounds.
* `le_count`: if every site is activated at least once in every `P` consecutive events, then after
  `n P` events every site has made `n` rounds.
* `sum_applied`: the corrections made in the run are those of the synchronous machine.

The initial local states are not translation invariant, because they contain the positions.
-/

open Finset Pipeline

namespace LocalDecoder.Memory.Async

open Torus

variable {D L : ℕ} {B : Type}

/-- The local state of a site. -/
@[ext] structure LocalState (D L N : ℕ) (B : Type) where
  /-- the position -/
  pos : Site D L
  /-- the number of rounds made by the site, at most `N` -/
  count : Fin (N + 1)
  /-- the state after these rounds -/
  cur : B
  /-- the state one round before -/
  prev : B

variable {N : ℕ}

/-- The site may make its next round: it is not finished, and no neighbour is behind. -/
def Ready (s : LocalState D L N B) (nbr : Fin D × Bool → LocalState D L N B) : Prop :=
  (s.count : ℕ) < N ∧ ∀ d, s.count ≤ (nbr d).count

instance (s : LocalState D L N B) (nbr : Fin D × Bool → LocalState D L N B) :
    Decidable (Ready s nbr) := inferInstanceAs (Decidable (_ ∧ _))

open Classical in
/-- The states of the round of the site, as far as the site can see them. -/
noncomputable def seen (s : LocalState D L N B) (nbr : Fin D × Bool → LocalState D L N B)
    (y : Site D L) : B :=
  if y = s.pos then s.cur
  else if h : ∃ d, y = nbSite s.pos d then
    (if (nbr h.choose).count = s.count then (nbr h.choose).cur else (nbr h.choose).prev)
  else s.cur

/-- **The rule**, the same function for all sites and events. -/
noncomputable def localRule (M : StreamMachine (Site D L) F2 B SiteAdj) (a : F2)
    (s : LocalState D L N B) (nbr : Fin D × Bool → LocalState D L N B) : LocalState D L N B :=
  if h : Ready s nbr then
    { pos := s.pos
      count := ⟨s.count + 1, Nat.succ_lt_succ h.1⟩
      cur := M.next s.count s.pos a (seen s nbr)
      prev := s.cur }
  else s

/-- The states of all sites after `k` events. The site `e k` is activated by the event `k`. Its
input is the outcome `m n x` of its own round `n`. -/
noncomputable def asyncRun (M : StreamMachine (Site D L) F2 B SiteAdj) (N : ℕ) (e : ℕ → Site D L)
    (m : ℕ → Site D L → F2) : ℕ → Site D L → LocalState D L N B
  | 0 => fun x => ⟨x, 0, M.init x, M.init x⟩
  | k + 1 => fun x => if x = e k then
      localRule M (m (asyncRun M N e m k x).count x) (asyncRun M N e m k x)
        fun d => asyncRun M N e m k (nbSite x d)
    else asyncRun M N e m k x

/-- The opposite direction. -/
def opp (d : Fin D × Bool) : Fin D × Bool := (d.1, !d.2)

theorem nbSite_opp (x : Site D L) (d : Fin D × Bool) : nbSite (nbSite x d) (opp d) = x := by
  obtain ⟨i, b⟩ := d
  cases b <;> simp [nbSite, opp]

variable {M : StreamMachine (Site D L) F2 B SiteAdj} {e : ℕ → Site D L} {m : ℕ → Site D L → F2}

/-- What holds after every event. -/
structure Good (M : StreamMachine (Site D L) F2 B SiteAdj) (m : ℕ → Site D L → F2)
    (c : Site D L → LocalState D L N B) : Prop where
  pos : ∀ x, (c x).pos = x
  cur : ∀ x, (c x).cur = M.run m (c x).count x
  prev : ∀ x n, ((c x).count : ℕ) = n + 1 → (c x).prev = M.run m n x
  near : ∀ x d, ((c (nbSite x d)).count : ℕ) ≤ (c x).count + 1

theorem good_step {c : Site D L → LocalState D L N B} (h : Good M m c) (y : Site D L) :
    Good M m fun x => if x = y then localRule M (m (c x).count x) (c x) fun d => c (nbSite x d)
      else c x := by
  by_cases hr : Ready (c y) fun d => c (nbSite y d)
  swap
  · have h1 : (fun x => if x = y then localRule M (m (c x).count x) (c x) fun d => c (nbSite x d)
        else c x) = c := by
      funext x
      split_ifs with hx
      · subst hx; exact dite_eq_right hr
      · rfl
    rwa [h1]
  -- the site `y` makes a round
  have hnew : localRule M (m (c y).count y) (c y) (fun d => c (nbSite y d)) =
      { pos := (c y).pos
        count := ⟨(c y).count + 1, Nat.succ_lt_succ hr.1⟩
        cur := M.next (c y).count (c y).pos (m (c y).count y) (seen (c y) fun d => c (nbSite y d))
        prev := (c y).cur } := dite_eq_left hr
  have hcur : M.next (c y).count (c y).pos (m (c y).count y)
      (seen (c y) fun d => c (nbSite y d)) = M.run m ((c y).count + 1) y := by
    rw [h.pos y]
    change _ = M.next (c y).count y (m (c y).count y) (M.run m (c y).count)
    refine M.next_congr _ _ _ _ _ ?_ fun x' hx' => ?_
    · unfold seen
      rw [ite_eq_left (h.pos y).symm]
      exact h.cur y
    · unfold seen
      rw [h.pos y]
      by_cases hxy : x' = y
      · rw [ite_eq_left hxy, h.cur y, hxy]
      rw [ite_eq_right hxy]
      have hex : ∃ d, x' = nbSite y d := exists_nbSite hx'
      rw [dite_eq_left hex]
      have hd := hex.choose_spec
      generalize hex.choose = d at hd ⊢
      subst hd
      have h1 := hr.2 d
      have h2 := h.near y d
      split_ifs with heq
      · rw [h.cur, heq]
      · refine h.prev _ _ ?_
        have h3 : ((c y).count : ℕ) ≤ (c (nbSite y d)).count := h1
        have h4 : ((c (nbSite y d)).count : ℕ) ≠ (c y).count := fun h => heq (Fin.ext h)
        omega
  refine ⟨fun x => ?_, fun x => ?_, fun x n hn => ?_, fun x d => ?_⟩
  · by_cases hx : x = y
    · subst hx; rw [ite_eq_left rfl, hnew]; exact h.pos x
    · rw [ite_eq_right hx]; exact h.pos x
  · by_cases hx : x = y
    · subst hx; rw [ite_eq_left rfl, hnew]; exact hcur
    · rw [ite_eq_right hx]; exact h.cur x
  · by_cases hx : x = y
    · subst hx
      rw [ite_eq_left rfl, hnew] at hn ⊢
      have h1 : ((c x).count : ℕ) = n := Nat.succ_injective hn
      change (c x).cur = _
      rw [h.cur, h1]
    · rw [ite_eq_right hx] at hn ⊢; exact h.prev x n hn
  · have h0 := h.near x d
    by_cases hx : x = y
    · subst hx
      rw [ite_eq_left rfl, hnew]
      by_cases hxd : nbSite x d = x
      · rw [hxd, ite_eq_left rfl, hnew]
        exact Nat.le_succ _
      · rw [ite_eq_right hxd]
        exact h0.trans (Nat.le_succ _)
    · rw [ite_eq_right hx]
      by_cases hxd : nbSite x d = y
      · rw [ite_eq_left hxd, hxd, hnew]
        have h1 : (c y).count ≤ (c (nbSite y (opp d))).count := hr.2 (opp d)
        have h2 : nbSite y (opp d) = x := by rw [← hxd]; exact nbSite_opp x d
        rw [h2] at h1
        exact Nat.succ_le_succ h1
      · rw [ite_eq_right hxd]; exact h0

theorem good_asyncRun (k : ℕ) : Good M m (asyncRun M N e m k) := by
  induction k with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => absurd h (Nat.succ_ne_zero _).symm,
      fun _ _ => Nat.zero_le _⟩
  | succ k ih => exact good_step ih (e k)

/-- **The order of the updates does not matter**: the state of a site after `n` of its own rounds is
that of the synchronous machine after `n` rounds. -/
theorem asyncRun_eq (k : ℕ) (x : Site D L) :
    (asyncRun M N e m k x).cur = M.run m (asyncRun M N e m k x).count x :=
  (good_asyncRun k).cur x

/-! ### Progress -/

/-- The number of rounds made by a site, for a given order of activation. -/
def count (N : ℕ) (e : ℕ → Site D L) : ℕ → Site D L → ℕ
  | 0 => fun _ => 0
  | k + 1 => fun x => if x = e k ∧ count N e k x < N ∧
      ∀ d, count N e k x ≤ count N e k (nbSite x d) then count N e k x + 1 else count N e k x

/-- The counters depend only on the order of activation. -/
theorem count_eq (k : ℕ) (x : Site D L) :
    ((asyncRun M N e m k x).count : ℕ) = count N e k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change (((if x = e k then _ else _ : LocalState D L N B)).count : ℕ) = if _ then _ else _
    by_cases hx : x = e k
    · rw [ite_eq_left hx]
      by_cases hr : Ready (asyncRun M N e m k x) fun d => asyncRun M N e m k (nbSite x d)
      · have h1 : count N e k x < N ∧ ∀ d, count N e k x ≤ count N e k (nbSite x d) := by
          rw [← ih]
          exact ⟨hr.1, fun d => by rw [← ih]; exact hr.2 d⟩
        rw [ite_eq_left ⟨hx, h1⟩, ← ih]
        unfold localRule
        rw [dite_eq_left hr]
      · have h1 : ¬ (count N e k x < N ∧ ∀ d, count N e k x ≤ count N e k (nbSite x d)) := by
          rw [← ih]
          exact fun h => hr ⟨h.1, fun d => by
            have := h.2 d
            rwa [← ih] at this⟩
        rw [ite_eq_right fun h => h1 h.2, ← ih]
        unfold localRule
        rw [dite_eq_right hr]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx h.1, ih]

theorem count_mono (x : Site D L) : Monotone fun k => count N e k x := by
  refine monotone_nat_of_le_succ fun k => ?_
  change _ ≤ if _ then _ else _
  split_ifs
  · exact Nat.le_succ _
  · exact le_rfl

theorem count_le (k : ℕ) (x : Site D L) : count N e k x ≤ N := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    change (if _ then _ else _) ≤ N
    split_ifs with h
    · exact h.2.1
    · exact ih

/-- The counters of neighbours differ by at most one. -/
theorem count_near (k : ℕ) (x : Site D L) (d : Fin D × Bool) :
    count N e k (nbSite x d) ≤ count N e k x + 1 := by
  let M₀ : StreamMachine (Site D L) F2 Unit SiteAdj :=
    { init := fun _ => (), next := fun _ _ _ _ => (), next_congr := fun _ _ _ _ _ _ _ => rfl }
  have h := (good_asyncRun (M := M₀) (N := N) (e := e) (m := 0) k).near x d
  rwa [count_eq, count_eq] at h

/-- **Progress**: if every site is activated at least once in every `P` consecutive events, then
after `n P` events every site has made at least `n` rounds. -/
theorem le_count {P : ℕ} (he : ∀ k x, ∃ j < P, e (k + j) = x) {n : ℕ} (hn : n ≤ N)
    (x : Site D L) : n ≤ count N e (n * P) x := by
  induction n generalizing x with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hall := ih (by omega)
    obtain ⟨j, hj, hx⟩ := he (n * P) x
    by_cases h1 : n + 1 ≤ count N e (n * P + j) x
    · exact h1.trans (count_mono x (by rw [add_mul, one_mul]; omega))
    have h2 : count N e (n * P + j) x = n := by
      have := (hall x).trans (count_mono (N := N) (e := e) x (Nat.le_add_right (n * P) j))
      simp only at this
      omega
    have h3 : count N e (n * P + j + 1) x = n + 1 := by
      change (if _ then _ else _) = _
      rw [h2, ite_eq_left]
      exact ⟨hx.symm, by omega, fun d => (hall _).trans
        (count_mono (N := N) (e := e) (nbSite x d) (Nat.le_add_right (n * P) j))⟩
    have h4 : n * P + j + 1 ≤ (n + 1) * P := by rw [add_mul, one_mul]; omega
    exact h3.symm.le.trans (count_mono (N := N) (e := e) x h4)

/-! ### Corrections -/

/-- The corrections on the edges at `x` made by the event `k`: if `x` makes its round `t`, the
corrections of this round, from its new state. -/
noncomputable def applied (M : StreamMachine (Site D L) F2 B SiteAdj)
    (read : ℕ → Site D L → B → Fin D → F2) (N : ℕ) (e : ℕ → Site D L) (m : ℕ → Site D L → F2)
    (k : ℕ) (x : Site D L) (i : Fin D) : F2 :=
  if (asyncRun M N e m (k + 1) x).count = (asyncRun M N e m k x).count then 0
  else read (asyncRun M N e m k x).count x (asyncRun M N e m (k + 1) x).cur i

/-- **The corrections are those of the synchronous machine.** -/
theorem sum_applied (read : ℕ → Site D L → B → Fin D → F2) (K : ℕ) (x : Site D L) (i : Fin D) :
    ∑ k ∈ range K, applied M read N e m k x i =
      ∑ t ∈ range (count N e K x), read t x (M.run m (t + 1) x) i := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [sum_range_succ, ih]
    unfold applied
    by_cases h : (asyncRun M N e m (K + 1) x).count = (asyncRun M N e m K x).count
    · rw [ite_eq_left h, add_zero, ← count_eq (M := M) (m := m) (K + 1), h, count_eq]
    · rw [ite_eq_right h, asyncRun_eq, count_eq, count_eq]
      have h1 : count N e (K + 1) x = count N e K x + 1 := by
        have h2 : count N e (K + 1) x ≠ count N e K x := by
          rw [← count_eq (M := M) (m := m), ← count_eq (M := M) (m := m)]
          exact fun h' => h (Fin.ext h')
        change (if _ then _ else _) ≠ _ at h2
        change (if _ then _ else _) = _
        split_ifs at h2 ⊢ with h3
        · rfl
        · exact absurd rfl h2
      rw [h1, sum_range_succ]

end LocalDecoder.Memory.Async
