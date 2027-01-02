/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic

/-!
# Lake's message-passing decoder with instantaneous messages, on a line

E. Lake, arXiv:2506.03266, Definition 3.1, is a decoder for the repetition code on a ring: anyons
send messages at speed `v`, and every anyon moves one site towards the side whose message is
smaller. Here the speed is infinite: every anyon moves one site towards the nearer of its two
neighbouring anyons, does not move on a tie, and moves towards its only neighbour if it has one
neighbour. The feedback of Lake's rule flips the edge `⟨x, x+1⟩` if the anyon at `x` moves right
**or** the anyon at `x+1` moves left.

The configuration is the set `E` of edges carrying an error (edge `e` joins the sites `e` and
`e + 1`); the anyons are the sites with exactly one error edge.

## Main results

* `step_runs`: if `E` is the union of runs `[lo m, hi m)`, `m < N`, sorted and separated, one step
  moves every end of a run by one site towards the nearer neighbouring end.
-/

open Finset

namespace LakeInf

/-- The anyons of the error set `E`: the sites `x` with exactly one of the edges `x - 1`, `x` in
`E`. -/
def anyons (E : Finset ℤ) : Finset ℤ :=
  (E ∪ E.image (· + 1)).filter fun x => decide (x - 1 ∈ E) ≠ decide (x ∈ E)

theorem mem_anyons {E : Finset ℤ} {x : ℤ} :
    x ∈ anyons E ↔ (decide (x - 1 ∈ E) ≠ decide (x ∈ E)) := by
  unfold anyons
  rw [mem_filter, mem_union, mem_image]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_cases hx : x ∈ E
    · exact Or.inl hx
    · refine Or.inr ⟨x - 1, ?_, by ring⟩
      by_contra h1
      exact h (by simp [h1, hx])

/-- An anyon has an error edge on one of its two sides. -/
theorem mem_or_sub_one_mem_of_mem_anyons {E : Finset ℤ} {x : ℤ} (hx : x ∈ anyons E) :
    x ∈ E ∨ x - 1 ∈ E := by
  rw [mem_anyons] at hx
  by_contra h
  push Not at h
  exact hx (by simp [h.1, h.2])

/-- The anyons of an error set of edges in `[c, d)` lie in `[c, d]`. -/
theorem anyons_subset_Icc {E : Finset ℤ} {c d : ℤ} (hE : E ⊆ Ico c d) {x : ℤ}
    (hx : x ∈ anyons E) : c ≤ x ∧ x ≤ d := by
  rcases mem_or_sub_one_mem_of_mem_anyons hx with h | h
  · have := mem_Ico.1 (hE h); omega
  · have := mem_Ico.1 (hE h); omega

/-- Without anyons at the sites `a + 1, …, b`, the edges `a` and `b` agree. -/
theorem mem_iff_of_no_anyons {E : Finset ℤ} {a b : ℤ} (hab : a ≤ b)
    (h : ∀ y, a + 1 ≤ y → y ≤ b → y ∉ anyons E) : (a ∈ E ↔ b ∈ E) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (by omega) fun y h1 h2 => h y h1 (by push_cast; omega)
    have h2 := h (a + n + 1) (by omega) (by push_cast; omega)
    rw [mem_anyons] at h2
    push_cast
    rw [h1, ← add_assoc]
    have : a + n + 1 - 1 = a + n := by ring
    rw [this] at h2
    simpa [decide_eq_decide] using h2

/-- A finite error set without anyons is empty. -/
theorem eq_empty_of_anyons_eq_empty {F : Finset ℤ} (h : anyons F = ∅) : F = ∅ := by
  by_contra hne
  have hne' : F.Nonempty := Finset.ne_empty_iff_nonempty.1 hne
  have hm : F.min' hne' ∈ anyons F := by
    rw [mem_anyons]
    have h1 : F.min' hne' ∈ F := F.min'_mem hne'
    have h2 : F.min' hne' - 1 ∉ F := fun h2 => by
      have := F.min'_le _ h2; omega
    simp [h1, h2]
  rw [h] at hm
  exact notMem_empty _ hm

/-- The anyon at `x` moves right: some anyon to the right is strictly nearer than every anyon to
the left. -/
def MoveR (E : Finset ℤ) (x : ℤ) : Prop :=
  ∃ y ∈ anyons E, x < y ∧ ∀ z ∈ anyons E, z < x → y - x < x - z

/-- The anyon at `x` moves left. -/
def MoveL (E : Finset ℤ) (x : ℤ) : Prop :=
  ∃ z ∈ anyons E, z < x ∧ ∀ y ∈ anyons E, x < y → x - z < y - x

open Classical in
/-- The edges flipped by the feedback: `⟨x, x+1⟩` if the anyon at `x` moves right or the anyon at
`x + 1` moves left. -/
noncomputable def flips (E : Finset ℤ) : Finset ℤ :=
  (anyons E).filter (MoveR E) ∪ ((anyons E).filter (MoveL E)).image (· - 1)

/-- One step of the decoder. -/
noncomputable def step (E : Finset ℤ) : Finset ℤ :=
  (E \ flips E) ∪ (flips E \ E)

theorem mem_step {E : Finset ℤ} {e : ℤ} : e ∈ step E ↔ (e ∈ E ↔ e ∉ flips E) := by
  unfold step
  rw [mem_union, mem_sdiff, mem_sdiff]
  tauto

/-- A step leaves the empty error set empty. -/
theorem step_empty : step (∅ : Finset ℤ) = ∅ := by
  ext e; simp [mem_step, flips, anyons]

/-- The empty error set stays empty. -/
theorem iterate_step_empty : ∀ t, step^[t] (∅ : Finset ℤ) = ∅
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply, step_empty, iterate_step_empty t]

theorem mem_flips {E : Finset ℤ} {e : ℤ} :
    e ∈ flips E ↔ (e ∈ anyons E ∧ MoveR E e) ∨ (e + 1 ∈ anyons E ∧ MoveL E (e + 1)) := by
  classical
  unfold flips
  rw [mem_union, mem_filter, mem_image]
  constructor
  · rintro (h | ⟨x, hx, rfl⟩)
    · exact Or.inl h
    · rw [mem_filter] at hx
      exact Or.inr (by rw [sub_add_cancel]; exact hx)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨e + 1, mem_filter.2 h, by ring⟩

/-! ### Sorted runs -/

/-- `N` runs `[lo m, hi m)`, nonempty, sorted and separated by nonempty gaps. -/
structure Runs (N : ℕ) (lo hi : ℕ → ℤ) : Prop where
  pos : ∀ m < N, lo m < hi m
  sep : ∀ m, m + 1 < N → hi m < lo (m + 1)

/-- The union of the runs. -/
def runsSet (N : ℕ) (lo hi : ℕ → ℤ) : Finset ℤ :=
  (range N).biUnion fun m => Ico (lo m) (hi m)

theorem mem_runsSet {N : ℕ} {lo hi : ℕ → ℤ} {e : ℤ} :
    e ∈ runsSet N lo hi ↔ ∃ m < N, lo m ≤ e ∧ e < hi m := by
  simp [runsSet]

variable {N : ℕ} {lo hi : ℕ → ℤ}

theorem Runs.hi_lt_lo (h : Runs N lo hi) {m m' : ℕ} (hm : m < m') (hm' : m' < N) :
    hi m < lo m' := by
  induction m', hm using Nat.le_induction with
  | base => exact h.sep m hm'
  | succ k hk ih =>
    have h1 := ih (by omega)
    have h2 := h.pos k (by omega)
    have h3 := h.sep k hm'
    omega

theorem Runs.lo_lt_lo (h : Runs N lo hi) {m m' : ℕ} (hm : m < m') (hm' : m' < N) :
    lo m < lo m' :=
  (h.pos m (by omega)).trans (h.hi_lt_lo hm hm')

theorem Runs.hi_lt_hi (h : Runs N lo hi) {m m' : ℕ} (hm : m < m') (hm' : m' < N) :
    hi m < hi m' :=
  (h.hi_lt_lo hm hm').trans (h.pos m' hm')

/-- The run containing an edge is unique. -/
theorem Runs.eq_of_mem (h : Runs N lo hi) {m m' : ℕ} (hm : m < N) (hm' : m' < N) {e : ℤ}
    (he : lo m ≤ e ∧ e < hi m) (he' : lo m' ≤ e ∧ e < hi m') : m = m' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h.hi_lt_lo hlt hm'; omega
  · have := h.hi_lt_lo hlt hm; omega

theorem Runs.anyons_eq (h : Runs N lo hi) {x : ℤ} :
    x ∈ anyons (runsSet N lo hi) ↔ ∃ m < N, x = lo m ∨ x = hi m := by
  rw [mem_anyons]
  constructor
  · intro hx
    by_cases h1 : x ∈ runsSet N lo hi
    · have h2 : x - 1 ∉ runsSet N lo hi := by
        intro h2; exact hx (by simp [h1, h2])
      obtain ⟨m, hm, hlo, hhi⟩ := mem_runsSet.1 h1
      refine ⟨m, hm, Or.inl ?_⟩
      by_contra hne
      exact h2 (mem_runsSet.2 ⟨m, hm, by omega, by omega⟩)
    · have h2 : x - 1 ∈ runsSet N lo hi := by
        by_contra h2; exact hx (by simp [h1, h2])
      obtain ⟨m, hm, hlo, hhi⟩ := mem_runsSet.1 h2
      refine ⟨m, hm, Or.inr ?_⟩
      by_contra hne
      exact h1 (mem_runsSet.2 ⟨m, hm, by omega, by omega⟩)
  · rintro ⟨m, hm, rfl | rfl⟩
    · have h1 : lo m ∈ runsSet N lo hi := mem_runsSet.2 ⟨m, hm, le_rfl, h.pos m hm⟩
      have h2 : lo m - 1 ∉ runsSet N lo hi := by
        rw [mem_runsSet]
        rintro ⟨m', hm', h3, h4⟩
        rcases lt_trichotomy m' m with hlt | rfl | hlt
        · have := h.hi_lt_lo hlt hm; omega
        · omega
        · have := h.lo_lt_lo hlt hm'; omega
      simp [h1, h2]
    · have h1 : hi m ∉ runsSet N lo hi := by
        rw [mem_runsSet]
        rintro ⟨m', hm', h3, h4⟩
        rcases lt_trichotomy m' m with hlt | rfl | hlt
        · have := h.hi_lt_hi hlt hm; omega
        · omega
        · have := h.hi_lt_lo hlt hm'; omega
      have h2 : hi m - 1 ∈ runsSet N lo hi :=
        mem_runsSet.2 ⟨m, hm, by have := h.pos m hm; omega, by omega⟩
      simp [h1, h2]

theorem Runs.lo_le_lo (h : Runs N lo hi) {m m' : ℕ} (hm : m ≤ m') (hm' : m' < N) :
    lo m ≤ lo m' := by
  rcases hm.lt_or_eq with hlt | rfl
  · exact (h.lo_lt_lo hlt hm').le
  · exact le_rfl

theorem Runs.hi_le_hi (h : Runs N lo hi) {m m' : ℕ} (hm : m ≤ m') (hm' : m' < N) :
    hi m ≤ hi m' := by
  rcases hm.lt_or_eq with hlt | rfl
  · exact (h.hi_lt_hi hlt hm').le
  · exact le_rfl

theorem Runs.lo_sub_one_notMem (h : Runs N lo hi) {m : ℕ} (hm : m < N) :
    lo m - 1 ∉ runsSet N lo hi := by
  rw [mem_runsSet]
  rintro ⟨m', hm', h3, h4⟩
  rcases lt_trichotomy m' m with hlt | rfl | hlt
  · have := h.hi_lt_lo hlt hm; omega
  · omega
  · have := h.lo_lt_lo hlt hm'; omega

theorem Runs.hi_notMem (h : Runs N lo hi) {m : ℕ} (hm : m < N) : hi m ∉ runsSet N lo hi := by
  rw [mem_runsSet]
  rintro ⟨m', hm', h3, h4⟩
  rcases lt_trichotomy m' m with hlt | rfl | hlt
  · have := h.hi_lt_hi hlt hm; omega
  · omega
  · have := h.hi_lt_lo hlt hm'; omega

/-- The anyons to the left of `lo m` are at most `hi (m - 1)`. -/
theorem Runs.le_of_lt_lo (h : Runs N lo hi) {m : ℕ} (hm : m < N) {z : ℤ}
    (hz : z ∈ anyons (runsSet N lo hi)) (hlt : z < lo m) : 0 < m ∧ z ≤ hi (m - 1) := by
  obtain ⟨m', hm', rfl | rfl⟩ := h.anyons_eq.1 hz
  · have hm'm : m' < m := by
      by_contra hc; have := h.lo_le_lo (not_lt.1 hc) hm'; omega
    have := h.hi_le_hi (show m' ≤ m - 1 by omega) (by omega)
    have := h.pos m' hm'
    exact ⟨by omega, by omega⟩
  · have hm'm : m' < m := by
      by_contra hc
      have := h.lo_le_lo (not_lt.1 hc) hm'
      have := h.pos m' hm'
      omega
    exact ⟨by omega, h.hi_le_hi (by omega) (by omega)⟩

/-- The anyons to the right of `lo m` are at least `hi m`. -/
theorem Runs.ge_of_gt_lo (h : Runs N lo hi) {m : ℕ} (hm : m < N) {y : ℤ}
    (hy : y ∈ anyons (runsSet N lo hi)) (hlt : lo m < y) : hi m ≤ y := by
  obtain ⟨m', hm', rfl | rfl⟩ := h.anyons_eq.1 hy
  · have hm'm : m < m' := by
      by_contra hc; have := h.lo_le_lo (not_lt.1 hc) hm; omega
    exact (h.hi_lt_lo hm'm hm').le
  · have hm'm : m ≤ m' := by
      by_contra hc; have := h.hi_lt_lo (not_le.1 hc) hm; omega
    exact h.hi_le_hi hm'm hm'

/-- The anyons to the left of `hi m` are at most `lo m`. -/
theorem Runs.le_of_lt_hi (h : Runs N lo hi) {m : ℕ} (hm : m < N) {z : ℤ}
    (hz : z ∈ anyons (runsSet N lo hi)) (hlt : z < hi m) : z ≤ lo m := by
  obtain ⟨m', hm', rfl | rfl⟩ := h.anyons_eq.1 hz
  · have hm'm : m' ≤ m := by
      by_contra hc; have := h.hi_lt_lo (not_le.1 hc) hm'; omega
    exact h.lo_le_lo hm'm hm
  · have hm'm : m' < m := by
      by_contra hc; have := h.hi_le_hi (not_lt.1 hc) hm'; omega
    exact (h.hi_lt_lo hm'm hm).le

/-- The anyons to the right of `hi m` are at least `lo (m + 1)`. -/
theorem Runs.ge_of_gt_hi (h : Runs N lo hi) {m : ℕ} (hm : m < N) {y : ℤ}
    (hy : y ∈ anyons (runsSet N lo hi)) (hlt : hi m < y) : m + 1 < N ∧ lo (m + 1) ≤ y := by
  obtain ⟨m', hm', rfl | rfl⟩ := h.anyons_eq.1 hy
  · have hm'm : m < m' := by
      by_contra hc
      have := h.lo_le_lo (not_lt.1 hc) hm
      have := h.pos m hm
      omega
    exact ⟨by omega, h.lo_le_lo (by omega) hm'⟩
  · have hm'm : m < m' := by
      by_contra hc; have := h.hi_le_hi (not_lt.1 hc) hm; omega
    have := h.pos m' hm'
    exact ⟨by omega, by have := h.lo_le_lo (show m + 1 ≤ m' by omega) hm'; omega⟩

theorem Runs.lo_mem (h : Runs N lo hi) {m : ℕ} (hm : m < N) : lo m ∈ anyons (runsSet N lo hi) :=
  h.anyons_eq.2 ⟨m, hm, Or.inl rfl⟩

theorem Runs.hi_mem (h : Runs N lo hi) {m : ℕ} (hm : m < N) : hi m ∈ anyons (runsSet N lo hi) :=
  h.anyons_eq.2 ⟨m, hm, Or.inr rfl⟩

/-! ### Moves of the ends of the runs -/

/-- The move of the left end of run `m`: `1` (right), `-1` (left) or `0`. -/
def dlo (lo hi : ℕ → ℤ) (m : ℕ) : ℤ :=
  if m = 0 then 1 else if hi m - lo m < lo m - hi (m - 1) then 1
  else if lo m - hi (m - 1) < hi m - lo m then -1 else 0

/-- The move of the right end of run `m`. -/
def dhi (N : ℕ) (lo hi : ℕ → ℤ) (m : ℕ) : ℤ :=
  if m + 1 = N then -1 else if lo (m + 1) - hi m < hi m - lo m then 1
  else if hi m - lo m < lo (m + 1) - hi m then -1 else 0

theorem Runs.moveR_lo (h : Runs N lo hi) {m : ℕ} (hm : m < N) :
    MoveR (runsSet N lo hi) (lo m) ↔ dlo lo hi m = 1 := by
  have hp := h.pos m hm
  constructor
  · rintro ⟨y, hy, hxy, hall⟩
    have hy' := h.ge_of_gt_lo hm hy hxy
    unfold dlo
    by_cases h0 : m = 0
    · simp [h0]
    · have hz := hall (hi (m - 1)) (h.hi_mem (by omega)) (h.sep (m - 1) (by omega) |>.trans_eq
        (by rw [Nat.sub_add_cancel (by omega)]))
      split_ifs <;> omega
  · intro hd
    refine ⟨hi m, h.hi_mem hm, hp, fun z hz hzx => ?_⟩
    obtain ⟨hm0, hz'⟩ := h.le_of_lt_lo hm hz hzx
    unfold dlo at hd
    split_ifs at hd with h1 h2 <;> omega

theorem Runs.moveL_lo (h : Runs N lo hi) {m : ℕ} (hm : m < N) :
    MoveL (runsSet N lo hi) (lo m) ↔ dlo lo hi m = -1 := by
  have hp := h.pos m hm
  constructor
  · rintro ⟨z, hz, hzx, hall⟩
    obtain ⟨hm0, hz'⟩ := h.le_of_lt_lo hm hz hzx
    have hy := hall (hi m) (h.hi_mem hm) hp
    unfold dlo
    split_ifs <;> omega
  · intro hd
    unfold dlo at hd
    split_ifs at hd with h0 h1 h2
    refine ⟨hi (m - 1), h.hi_mem (by omega), ?_, fun y hy hxy => ?_⟩
    · have := h.sep (m - 1) (by omega); rw [Nat.sub_add_cancel (by omega)] at this; exact this
    · have := h.ge_of_gt_lo hm hy hxy; omega

theorem Runs.moveR_hi (h : Runs N lo hi) {m : ℕ} (hm : m < N) :
    MoveR (runsSet N lo hi) (hi m) ↔ dhi N lo hi m = 1 := by
  have hp := h.pos m hm
  constructor
  · rintro ⟨y, hy, hxy, hall⟩
    obtain ⟨hN, hy'⟩ := h.ge_of_gt_hi hm hy hxy
    have hz := hall (lo m) (h.lo_mem hm) hp
    unfold dhi
    split_ifs <;> omega
  · intro hd
    unfold dhi at hd
    split_ifs at hd with h0 h1 h2 <;> try omega
    refine ⟨lo (m + 1), h.lo_mem (by omega), h.sep m (by omega), fun z hz hzx => ?_⟩
    have := h.le_of_lt_hi hm hz hzx
    omega

theorem Runs.moveL_hi (h : Runs N lo hi) {m : ℕ} (hm : m < N) :
    MoveL (runsSet N lo hi) (hi m) ↔ dhi N lo hi m = -1 := by
  have hp := h.pos m hm
  constructor
  · rintro ⟨z, hz, hzx, hall⟩
    have hz' := h.le_of_lt_hi hm hz hzx
    unfold dhi
    by_cases hN : m + 1 = N
    · simp [hN]
    · have hy := hall (lo (m + 1)) (h.lo_mem (by omega)) (h.sep m (by omega))
      split_ifs <;> omega
  · intro hd
    refine ⟨lo m, h.lo_mem hm, hp, fun y hy hxy => ?_⟩
    obtain ⟨hN, hy'⟩ := h.ge_of_gt_hi hm hy hxy
    unfold dhi at hd
    split_ifs at hd with h1 h2 <;> omega

theorem dlo_cases (lo hi : ℕ → ℤ) (m : ℕ) :
    dlo lo hi m = 1 ∨ dlo lo hi m = -1 ∨ dlo lo hi m = 0 := by
  unfold dlo; split_ifs <;> simp

theorem dhi_cases (N : ℕ) (lo hi : ℕ → ℤ) (m : ℕ) :
    dhi N lo hi m = 1 ∨ dhi N lo hi m = -1 ∨ dhi N lo hi m = 0 := by
  unfold dhi; split_ifs <;> simp

theorem Runs.mem_flips (h : Runs N lo hi) {e : ℤ} :
    e ∈ flips (runsSet N lo hi) ↔ ∃ m < N, (e = lo m ∧ dlo lo hi m = 1) ∨
      (e = hi m ∧ dhi N lo hi m = 1) ∨ (e + 1 = lo m ∧ dlo lo hi m = -1) ∨
      (e + 1 = hi m ∧ dhi N lo hi m = -1) := by
  rw [LakeInf.mem_flips]
  constructor
  · rintro (⟨he, hR⟩ | ⟨he, hL⟩)
    · obtain ⟨m, hm, rfl | rfl⟩ := h.anyons_eq.1 he
      · exact ⟨m, hm, Or.inl ⟨rfl, (h.moveR_lo hm).1 hR⟩⟩
      · exact ⟨m, hm, Or.inr (Or.inl ⟨rfl, (h.moveR_hi hm).1 hR⟩)⟩
    · obtain ⟨m, hm, h1 | h1⟩ := h.anyons_eq.1 he
      · exact ⟨m, hm, Or.inr (Or.inr (Or.inl ⟨h1, (h.moveL_lo hm).1 (h1 ▸ hL)⟩))⟩
      · exact ⟨m, hm, Or.inr (Or.inr (Or.inr ⟨h1, (h.moveL_hi hm).1 (h1 ▸ hL)⟩))⟩
  · rintro ⟨m, hm, ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨h1, hd⟩ | ⟨h1, hd⟩⟩
    · exact Or.inl ⟨h.lo_mem hm, (h.moveR_lo hm).2 hd⟩
    · exact Or.inl ⟨h.hi_mem hm, (h.moveR_hi hm).2 hd⟩
    · exact Or.inr ⟨h1 ▸ h.lo_mem hm, h1 ▸ (h.moveL_lo hm).2 hd⟩
    · exact Or.inr ⟨h1 ▸ h.hi_mem hm, h1 ▸ (h.moveL_hi hm).2 hd⟩

/-- **One step on sorted runs**: every end of a run moves by one site towards the nearer
neighbouring end (the left end of the first run and the right end of the last run move inwards),
and the error set after the step is the union of the moved runs (which may touch or overlap,
when two runs merge, or be empty, when a run disappears). -/
theorem Runs.step_eq (h : Runs N lo hi) :
    step (runsSet N lo hi) =
      runsSet N (fun m => lo m + dlo lo hi m) (fun m => hi m + dhi N lo hi m) := by
  ext e
  rw [mem_step, h.mem_flips, @mem_runsSet N (fun m => lo m + dlo lo hi m)]
  constructor
  · intro he
    by_cases hE : e ∈ runsSet N lo hi
    · have hF := he.1 hE
      obtain ⟨m, hm, hlo, hhi⟩ := mem_runsSet.1 hE
      refine ⟨m, hm, ?_, ?_⟩
      · rcases dlo_cases lo hi m with hd | hd | hd <;> rw [hd]
        · have : e ≠ lo m := fun heq => hF ⟨m, hm, Or.inl ⟨heq, hd⟩⟩
          omega
        · omega
        · omega
      · rcases dhi_cases N lo hi m with hd | hd | hd <;> rw [hd]
        · omega
        · have : e + 1 ≠ hi m := fun heq => hF ⟨m, hm, Or.inr (Or.inr (Or.inr ⟨heq, hd⟩))⟩
          omega
        · omega
    · have hF : ∃ m < N, (e = lo m ∧ dlo lo hi m = 1) ∨ (e = hi m ∧ dhi N lo hi m = 1) ∨
          (e + 1 = lo m ∧ dlo lo hi m = -1) ∨ (e + 1 = hi m ∧ dhi N lo hi m = -1) := by
        by_contra hc; exact hE (he.2 hc)
      obtain ⟨m, hm, ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨h1, hd⟩ | ⟨h1, hd⟩⟩ := hF
      · exact absurd (mem_runsSet.2 ⟨m, hm, le_rfl, h.pos m hm⟩) hE
      · refine ⟨m, hm, ?_, ?_⟩
        · rcases dlo_cases lo hi m with h2 | h2 | h2 <;> rw [h2] <;> have := h.pos m hm <;> omega
        · rw [hd]; omega
      · refine ⟨m, hm, ?_, ?_⟩
        · rw [hd]; omega
        · rcases dhi_cases N lo hi m with h2 | h2 | h2 <;> rw [h2] <;> have := h.pos m hm <;> omega
      · exact absurd (mem_runsSet.2 ⟨m, hm, by have := h.pos m hm; omega, by omega⟩) hE
  · rintro ⟨m, hm, hlo, hhi⟩
    by_cases hin : lo m ≤ e ∧ e < hi m
    · have hE : e ∈ runsSet N lo hi := mem_runsSet.2 ⟨m, hm, hin⟩
      refine ⟨fun _ => ?_, fun _ => hE⟩
      rintro ⟨m', hm', ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨h1, hd⟩ | ⟨h1, hd⟩⟩
      · have := h.eq_of_mem hm hm' hin ⟨le_rfl, h.pos m' hm'⟩
        subst this; rw [hd] at hlo; omega
      · exact h.hi_notMem hm' hE
      · exact h.lo_sub_one_notMem hm' (by rw [show lo m' - 1 = e by omega]; exact hE)
      · have := h.eq_of_mem hm hm' hin ⟨by have := h.pos m' hm'; omega, by omega⟩
        subst this; rw [hd] at hhi; omega
    · have hcase : (e = lo m - 1 ∧ dlo lo hi m = -1) ∨ (e = hi m ∧ dhi N lo hi m = 1) := by
        rcases dlo_cases lo hi m with h1 | h1 | h1 <;>
          rcases dhi_cases N lo hi m with h2 | h2 | h2 <;>
          rw [h1] at hlo <;> rw [h2] at hhi <;> omega
      have hF : ∃ m < N, (e = lo m ∧ dlo lo hi m = 1) ∨ (e = hi m ∧ dhi N lo hi m = 1) ∨
          (e + 1 = lo m ∧ dlo lo hi m = -1) ∨ (e + 1 = hi m ∧ dhi N lo hi m = -1) := by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨m, hm, Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩))⟩
        · exact ⟨m, hm, Or.inr (Or.inl ⟨h1, h2⟩)⟩
      have hE : e ∉ runsSet N lo hi := by
        rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact h.lo_sub_one_notMem hm
        · exact h.hi_notMem hm
      exact ⟨fun h' => absurd h' hE, fun h' => absurd hF h'⟩

end LakeInf
