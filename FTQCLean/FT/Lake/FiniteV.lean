/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.InfRuns

/-!
# Lake's message-passing decoder at finite speed `v`, on a line

E. Lake, arXiv:2506.03266 (v4), Definition 3.1. Every site `r` carries two messages
`m⁺_r, m⁻_r ∈ ℕ`, where `0` means no message; there is no cap, as Lake allows `m_max = L`.

* **Substep** (eq. (15)): `m⁺_r ← 1` if `r - 1` is an anyon, else `m⁺_{r-1} + 1` if that is
  nonzero, else `0`; symmetrically for `m⁻` from the right. This is a shift register: a message
  travels one site per substep and counts its distance.
* **Time step** (eq. (16)–(18)): `v` substeps with the anyons fixed, then the feedback. An anyon
  moves one site towards the smaller nonzero message and does not move on a tie. The edge `⟨r, r+1⟩`
  is flipped if the anyon at `r` moves right or the anyon at `r + 1` moves left.
* **Sign convention.** Lake's printed force `f_r = sgn(-m⁺_r + m⁻_r)` points the other way from his
  verbal rule ("in the ± direction if `m^∓ < m^±`") when both messages are nonzero. We follow the
  verbal rule, which is the one consistent with "towards the nearest anyon".

## Main results

* `LakeFin.iterate_substepP_of_mem`, `LakeFin.iterate_substepP_of_none`: after `j` substeps, `m⁺_r`
  is the distance to the nearest anyon among `r - 1, …, r - j`, or else the old message from
  `r - j` advanced by `j`.
* `LakeFin.msgP_of_hit`, `LakeFin.msgP_of_no_hit`, `LakeFin.run_msg`, **messages are backward
  light rays**: from trivial messages, `m⁺_r` after `τ` substeps is the least `k ≥ 1` such that
  `r - k` holds an anyon during substep `τ - k`, or `0` if there is none.
* `LakeFin.Confined.iterate`, **confinement**: an error set inside `[c, d)` with no messages
  entering from outside stays inside `[c, d)` forever.
* `LakeFin.LocalRule.hasPartner`, `LakeFin.localRule_run`, **partners from decoding**: for the
  decoder at any speed (any rule flipping edges only next to anyons), if no anyon is left at time
  `T`, every anyon at time `t ≤ T` has another within `2 (T - t) + 1`.
* `LakeFin.stepF_E_eq`, **agreement with infinite speed**: every anyon has its nearest anyon on each
  side within distance `v`, or no anyon at all on that side and no stale message arriving from it
  (`LakeFin.Fresh`). Then one step at speed `v` moves the errors exactly as `LakeInf.step`.

## Not done

The finite-`v` dynamics when gaps exceed `v`: stale messages, and anyons that do not yet see a
partner. This is the regime of the late stages of the Gerrymandered pattern and of isolated
background islands. See `docs/research/lake_conjecture2.md`.
-/

open Finset

namespace LakeFin

open LakeInf

/-- One message substep for the messages travelling right (`m⁺`, Lake's eq. (15)): a message
starts with value `1` next to an anyon and grows by one per site. -/
def substepP (A : Finset ℤ) (m : ℤ → ℕ) (r : ℤ) : ℕ :=
  if r - 1 ∈ A then 1 else if m (r - 1) = 0 then 0 else m (r - 1) + 1

/-- One message substep for the messages travelling left (`m⁻`). -/
def substepM (A : Finset ℤ) (m : ℤ → ℕ) (r : ℤ) : ℕ :=
  if r + 1 ∈ A then 1 else if m (r + 1) = 0 then 0 else m (r + 1) + 1

theorem substepP_apply (A : Finset ℤ) (m : ℤ → ℕ) (r : ℤ) :
    substepP A m r = if r - 1 ∈ A then 1 else if m (r - 1) = 0 then 0 else m (r - 1) + 1 := rfl

theorem iterate_substepP_of_mem {A : Finset ℤ} (m : ℤ → ℕ) {j i : ℕ} {r : ℤ} (hi1 : 1 ≤ i)
    (hij : i ≤ j) (hA : r - i ∈ A) (hno : ∀ i' : ℕ, 1 ≤ i' → i' < i → r - i' ∉ A) :
    (substepP A)^[j] m r = i := by
  induction j generalizing r i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply', substepP_apply]
    by_cases h1 : i = 1
    · subst h1
      simp only [Nat.cast_one] at hA
      simp [hA]
    · have hr1 : r - 1 ∉ A := hno 1 le_rfl (by omega)
      simp only [hr1, ↓reduceIte]
      have h := ih (r := r - 1) (i := i - 1) (by omega) (by omega)
        (by rw [show r - 1 - ((i - 1 : ℕ) : ℤ) = r - i by
              push_cast [Nat.cast_sub (by omega : 1 ≤ i)]; ring]; exact hA)
        (fun i' h1' h2' => by
          have := hno (i' + 1) (by omega) (by omega)
          rw [show r - 1 - (i' : ℤ) = r - ((i' + 1 : ℕ) : ℤ) by push_cast; ring]
          exact this)
      have hne : i - 1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceIte]
      omega

theorem iterate_substepP_of_none {A : Finset ℤ} (m : ℤ → ℕ) (j : ℕ) {r : ℤ}
    (hno : ∀ i : ℕ, 1 ≤ i → i ≤ j → r - i ∉ A) :
    (substepP A)^[j] m r = if m (r - j) = 0 then 0 else m (r - j) + j := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', substepP_apply]
    have h1 : r - 1 ∉ A := by simpa using hno 1 le_rfl (by omega)
    simp only [h1, ↓reduceIte]
    rw [ih (r := r - 1) (fun i h1 h2 => by
      have := hno (i + 1) (by omega) (by omega)
      rw [show r - 1 - (i : ℤ) = r - ((i + 1 : ℕ) : ℤ) by push_cast; ring]
      exact this)]
    have e : r - 1 - (j : ℤ) = r - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    split_ifs <;> omega

theorem substepM_apply (A : Finset ℤ) (m : ℤ → ℕ) (r : ℤ) :
    substepM A m r = if r + 1 ∈ A then 1 else if m (r + 1) = 0 then 0 else m (r + 1) + 1 := rfl

theorem iterate_substepM_of_mem {A : Finset ℤ} (m : ℤ → ℕ) {j i : ℕ} {r : ℤ} (hi1 : 1 ≤ i)
    (hij : i ≤ j) (hA : r + i ∈ A) (hno : ∀ i' : ℕ, 1 ≤ i' → i' < i → r + i' ∉ A) :
    (substepM A)^[j] m r = i := by
  induction j generalizing r i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply', substepM_apply]
    by_cases h1 : i = 1
    · subst h1
      simp only [Nat.cast_one] at hA
      simp [hA]
    · have hr1 : r + 1 ∉ A := by simpa using hno 1 le_rfl (by omega)
      simp only [hr1, ↓reduceIte]
      have h := ih (r := r + 1) (i := i - 1) (by omega) (by omega)
        (by rw [show r + 1 + ((i - 1 : ℕ) : ℤ) = r + i by
              push_cast [Nat.cast_sub (by omega : 1 ≤ i)]; ring]; exact hA)
        (fun i' h1' h2' => by
          have := hno (i' + 1) (by omega) (by omega)
          rw [show r + 1 + (i' : ℤ) = r + ((i' + 1 : ℕ) : ℤ) by push_cast; ring]
          exact this)
      have hne : i - 1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceIte]
      omega

theorem iterate_substepM_of_none {A : Finset ℤ} (m : ℤ → ℕ) (j : ℕ) {r : ℤ}
    (hno : ∀ i : ℕ, 1 ≤ i → i ≤ j → r + i ∉ A) :
    (substepM A)^[j] m r = if m (r + j) = 0 then 0 else m (r + j) + j := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', substepM_apply]
    have h1 : r + 1 ∉ A := by simpa using hno 1 le_rfl (by omega)
    simp only [h1, ↓reduceIte]
    rw [ih (r := r + 1) (fun i h1 h2 => by
      have := hno (i + 1) (by omega) (by omega)
      rw [show r + 1 + (i : ℤ) = r + ((i + 1 : ℕ) : ℤ) by push_cast; ring]
      exact this)]
    have e : r + 1 + (j : ℤ) = r + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    split_ifs <;> omega

/-! ### The decoder at speed `v` -/

/-- A state of the decoder: the error edges and the two message fields. -/
structure St where
  E : Finset ℤ
  mp : ℤ → ℕ
  mm : ℤ → ℕ

/-- The feedback: the anyon at `x` moves right if its left-travelling message `m⁻` is nonzero and
smaller than `m⁺` (or `m⁺ = 0`); no move on a tie. -/
def MoveRF (mp mm : ℤ → ℕ) (x : ℤ) : Prop := mm x ≠ 0 ∧ (mp x = 0 ∨ mm x < mp x)

def MoveLF (mp mm : ℤ → ℕ) (x : ℤ) : Prop := mp x ≠ 0 ∧ (mm x = 0 ∨ mp x < mm x)

instance (mp mm : ℤ → ℕ) : DecidablePred (MoveRF mp mm) := fun _ => by
  unfold MoveRF; infer_instance

instance (mp mm : ℤ → ℕ) : DecidablePred (MoveLF mp mm) := fun _ => by
  unfold MoveLF; infer_instance

/-- The flipped edges (OR-feedback, Lake's eq. (17)–(18)). -/
def flipsF (A : Finset ℤ) (mp mm : ℤ → ℕ) : Finset ℤ :=
  A.filter (MoveRF mp mm) ∪ (A.filter (MoveLF mp mm)).image (· - 1)

/-- **One time step at speed `v`** (Lake, Definition 3.1): `v` synchronous message substeps, then
the feedback. -/
def stepF (v : ℕ) (s : St) : St :=
  let A := anyons s.E
  let mp := (substepP A)^[v] s.mp
  let mm := (substepM A)^[v] s.mm
  ⟨(s.E \ flipsF A mp mm) ∪ (flipsF A mp mm \ s.E), mp, mm⟩

/-! ### Agreement with infinite speed -/

/-- Every anyon has its nearest anyon on each side within distance `v`, or no anyon at all on that
side and no stale message arriving from that side. -/
def Fresh (v : ℕ) (s : St) : Prop :=
  ∀ x ∈ anyons s.E,
    ((∃ y ∈ anyons s.E, y < x ∧ x - y ≤ v) ∨
      ((∀ y ∈ anyons s.E, ¬ y < x) ∧ s.mp (x - v) = 0)) ∧
    ((∃ y ∈ anyons s.E, x < y ∧ y - x ≤ v) ∨
      ((∀ y ∈ anyons s.E, ¬ x < y) ∧ s.mm (x + v) = 0))

/-- After the substeps, `m⁺` at an anyon `x` is the distance to the nearest anyon on its left, or
`0` if there is none. -/
theorem mp_eq {v : ℕ} {s : St} (hF : Fresh v s) {x : ℤ} (hx : x ∈ anyons s.E) :
    ((∀ y ∈ anyons s.E, ¬ y < x) ∧ (substepP (anyons s.E))^[v] s.mp x = 0) ∨
    (∃ y ∈ anyons s.E, y < x ∧ (∀ z ∈ anyons s.E, z < x → z ≤ y) ∧
      ((substepP (anyons s.E))^[v] s.mp x : ℤ) = x - y) := by
  rcases (hF x hx).1 with ⟨y, hy, hyx, hyv⟩ | ⟨hno, h0⟩
  · right
    set L := (anyons s.E).filter (· < x)
    have hL : L.Nonempty := ⟨y, mem_filter.2 ⟨hy, hyx⟩⟩
    set y0 := L.max' hL
    have hy0 := mem_filter.1 (L.max'_mem hL)
    have hyy0 : y ≤ y0 := L.le_max' y (mem_filter.2 ⟨hy, hyx⟩)
    refine ⟨y0, hy0.1, hy0.2, fun z hz hzx => L.le_max' z (mem_filter.2 ⟨hz, hzx⟩), ?_⟩
    have := iterate_substepP_of_mem (A := anyons s.E) s.mp (j := v) (i := (x - y0).toNat)
      (r := x) (by omega) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; simpa using hy0.1)
      (fun i' h1 h2 hz => by
        have := L.le_max' _ (mem_filter.2 ⟨hz, by omega⟩)
        omega)
    rw [this]
    omega
  · left
    refine ⟨hno, ?_⟩
    rw [iterate_substepP_of_none s.mp v (fun i h1 h2 hi => hno _ hi (by omega)), h0]
    simp

theorem mm_eq {v : ℕ} {s : St} (hF : Fresh v s) {x : ℤ} (hx : x ∈ anyons s.E) :
    ((∀ y ∈ anyons s.E, ¬ x < y) ∧ (substepM (anyons s.E))^[v] s.mm x = 0) ∨
    (∃ y ∈ anyons s.E, x < y ∧ (∀ z ∈ anyons s.E, x < z → y ≤ z) ∧
      ((substepM (anyons s.E))^[v] s.mm x : ℤ) = y - x) := by
  rcases (hF x hx).2 with ⟨y, hy, hyx, hyv⟩ | ⟨hno, h0⟩
  · right
    set L := (anyons s.E).filter (x < ·)
    have hL : L.Nonempty := ⟨y, mem_filter.2 ⟨hy, hyx⟩⟩
    set y0 := L.min' hL
    have hy0 := mem_filter.1 (L.min'_mem hL)
    have hyy0 : y0 ≤ y := L.min'_le y (mem_filter.2 ⟨hy, hyx⟩)
    refine ⟨y0, hy0.1, hy0.2, fun z hz hzx => L.min'_le z (mem_filter.2 ⟨hz, hzx⟩), ?_⟩
    have := iterate_substepM_of_mem (A := anyons s.E) s.mm (j := v) (i := (y0 - x).toNat)
      (r := x) (by omega) (by omega) (by rw [Int.toNat_of_nonneg (by omega)]; simpa using hy0.1)
      (fun i' h1 h2 hz => by
        have := L.min'_le _ (mem_filter.2 ⟨hz, by omega⟩)
        omega)
    rw [this]
    omega
  · left
    refine ⟨hno, ?_⟩
    rw [iterate_substepM_of_none s.mm v (fun i h1 h2 hi => hno _ hi (by omega)), h0]
    simp

theorem moveRF_iff {v : ℕ} {s : St} (hF : Fresh v s) {x : ℤ} (hx : x ∈ anyons s.E) :
    MoveRF ((substepP (anyons s.E))^[v] s.mp) ((substepM (anyons s.E))^[v] s.mm) x ↔
      MoveR s.E x := by
  unfold MoveRF MoveR
  rcases mm_eq hF hx with ⟨hnoR, hR⟩ | ⟨y1, hy1, hxy1, hmin, hR⟩
  · rw [hR]
    simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_exists, not_and]
    exact fun y hy hxy => absurd hxy (hnoR y hy)
  · rcases mp_eq hF hx with ⟨hnoL, hL⟩ | ⟨y0, hy0, hy0x, hmax, hL⟩
    · rw [hL]
      constructor
      · intro _
        exact ⟨y1, hy1, hxy1, fun z hz hzx => absurd hzx (hnoL z hz)⟩
      · intro _
        refine ⟨by omega, Or.inl rfl⟩
    · constructor
      · rintro ⟨-, h | h⟩
        · omega
        · refine ⟨y1, hy1, hxy1, fun z hz hzx => ?_⟩
          have := hmax z hz hzx
          omega
      · rintro ⟨y, hy, hxy, hz⟩
        have := hmin y hy hxy
        have := hz y0 hy0 hy0x
        refine ⟨by omega, Or.inr (by omega)⟩

theorem moveLF_iff {v : ℕ} {s : St} (hF : Fresh v s) {x : ℤ} (hx : x ∈ anyons s.E) :
    MoveLF ((substepP (anyons s.E))^[v] s.mp) ((substepM (anyons s.E))^[v] s.mm) x ↔
      MoveL s.E x := by
  unfold MoveLF MoveL
  rcases mp_eq hF hx with ⟨hnoL, hL⟩ | ⟨y0, hy0, hy0x, hmax, hL⟩
  · rw [hL]
    simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_exists, not_and]
    exact fun y hy hxy => absurd hxy (hnoL y hy)
  · rcases mm_eq hF hx with ⟨hnoR, hR⟩ | ⟨y1, hy1, hxy1, hmin, hR⟩
    · rw [hR]
      constructor
      · intro _
        exact ⟨y0, hy0, hy0x, fun z hz hzx => absurd hzx (hnoR z hz)⟩
      · intro _
        refine ⟨by omega, Or.inl rfl⟩
    · constructor
      · rintro ⟨-, h | h⟩
        · omega
        · refine ⟨y0, hy0, hy0x, fun z hz hzx => ?_⟩
          have := hmin z hz hzx
          omega
      · rintro ⟨y, hy, hxy, hz⟩
        have := hmax y hy hxy
        have := hz y1 hy1 hxy1
        refine ⟨by omega, Or.inr (by omega)⟩

/-- **Agreement with infinite speed.** If every anyon has its nearest anyons within distance `v`
(and no stale message arrives from an empty side), one step of Lake's decoder at speed `v` moves
the errors exactly as the infinite-speed rule `LakeInf.step`. -/
theorem stepF_E_eq {v : ℕ} {s : St} (hF : Fresh v s) : (stepF v s).E = step s.E := by
  have hfl : flipsF (anyons s.E) ((substepP (anyons s.E))^[v] s.mp)
      ((substepM (anyons s.E))^[v] s.mm) = flips s.E := by
    ext e
    rw [mem_flips]
    unfold flipsF
    rw [mem_union, mem_filter, mem_image]
    constructor
    · rintro (⟨hx, hm⟩ | ⟨x, hx, rfl⟩)
      · exact Or.inl ⟨hx, (moveRF_iff hF hx).1 hm⟩
      · rw [mem_filter] at hx
        exact Or.inr ⟨by simpa using hx.1, (moveLF_iff hF (by simpa using hx.1)).1
          (by simpa using hx.2)⟩
    · rintro (⟨hx, hm⟩ | ⟨hx, hm⟩)
      · exact Or.inl ⟨hx, (moveRF_iff hF hx).2 hm⟩
      · exact Or.inr ⟨e + 1, mem_filter.2 ⟨hx, (moveLF_iff hF hx).2 hm⟩, by ring⟩
  simp only [stepF, hfl]
  rfl

/-! ### Confinement at finite speed -/

/-- An error set inside `[c, d)` with no `m⁺` message at or left of `c` and no `m⁻` message at or
right of `d`. -/
structure Confined (s : St) (c d : ℤ) : Prop where
  sub : s.E ⊆ Ico c d
  mp_zero : ∀ r, r ≤ c → s.mp r = 0
  mm_zero : ∀ r, d ≤ r → s.mm r = 0

theorem anyons_subset_Icc' {E : Finset ℤ} {c d : ℤ} (hE : E ⊆ Ico c d) {x : ℤ}
    (hx : x ∈ anyons E) : c ≤ x ∧ x ≤ d := by
  rw [mem_anyons] at hx
  by_cases h : x ∈ E
  · have := mem_Ico.1 (hE h); omega
  · have h' : x - 1 ∈ E := by by_contra h'; exact hx (by simp [h, h'])
    have := mem_Ico.1 (hE h'); omega

/-- **Confinement.** An isolated error set at finite speed never leaves its interval: no anyon at
the edge receives a message from outside, so none moves outwards, and no message leaks out. -/
theorem Confined.next {v : ℕ} {s : St} {c d : ℤ} (h : Confined s c d) :
    Confined (stepF v s) c d := by
  have hA : ∀ x ∈ anyons s.E, c ≤ x ∧ x ≤ d := fun x hx => anyons_subset_Icc' h.sub hx
  have hmp : ∀ j : ℕ, ∀ r, r ≤ c → (substepP (anyons s.E))^[j] s.mp r = 0 := by
    intro j
    induction j with
    | zero => exact h.mp_zero
    | succ j ih =>
      intro r hr
      rw [Function.iterate_succ_apply', substepP_apply]
      have h1 : r - 1 ∉ anyons s.E := fun h1 => by have := hA _ h1; omega
      simp [h1, ih (r - 1) (by omega)]
  have hmm : ∀ j : ℕ, ∀ r, d ≤ r → (substepM (anyons s.E))^[j] s.mm r = 0 := by
    intro j
    induction j with
    | zero => exact h.mm_zero
    | succ j ih =>
      intro r hr
      rw [Function.iterate_succ_apply', substepM_apply]
      have h1 : r + 1 ∉ anyons s.E := fun h1 => by have := hA _ h1; omega
      simp [h1, ih (r + 1) (by omega)]
  refine ⟨fun e he => ?_, hmp v, hmm v⟩
  simp only [stepF, mem_union, mem_sdiff] at he
  rcases he with ⟨he, -⟩ | ⟨hf, -⟩
  · exact h.sub he
  · unfold flipsF at hf
    rw [mem_union, mem_filter, mem_image] at hf
    rcases hf with ⟨hx, hm⟩ | ⟨x, hx, rfl⟩
    · have := hA e hx
      have hne : e ≠ d := fun hed => hm.1 (hmm v e (by omega))
      rw [mem_Ico]; omega
    · rw [mem_filter] at hx
      have := hA x hx.1
      have hne : x ≠ c := fun hxc => hx.2.1 (hmp v x (by omega))
      rw [mem_Ico]; omega

theorem Confined.iterate {v : ℕ} {s : St} {c d : ℤ} (h : Confined s c d) (t : ℕ) :
    Confined ((stepF v)^[t] s) c d := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.next

/-! ### Messages as backward light rays -/

section Rays

variable (A : ℕ → Finset ℤ)

/-- The `m⁺` field after `τ` substeps, starting from no messages, when the anyon set during
substep `σ` is `A σ`. -/
def msgP : ℕ → ℤ → ℕ
  | 0 => fun _ => 0
  | τ + 1 => substepP (A τ) (msgP τ)

/-- The `m⁻` field after `τ` substeps. -/
def msgM : ℕ → ℤ → ℕ
  | 0 => fun _ => 0
  | τ + 1 => substepM (A τ) (msgM τ)

variable {A}

/-- **A message is the first hit of a backward light ray.** If `r - k` holds an anyon during
substep `τ - k`, and no `r - k'` with `1 ≤ k' < k` holds one during substep `τ - k'`, then `m⁺_r`
after `τ` substeps is `k`. -/
theorem msgP_of_hit {τ k : ℕ} {r : ℤ} (hk1 : 1 ≤ k) (hkτ : k ≤ τ) (hA : r - k ∈ A (τ - k))
    (hno : ∀ k' : ℕ, 1 ≤ k' → k' < k → r - k' ∉ A (τ - k')) : msgP A τ r = k := by
  induction τ generalizing r k with
  | zero => omega
  | succ τ ih =>
    simp only [msgP]
    rw [substepP_apply]
    by_cases h1 : k = 1
    · subst h1
      simp only [Nat.cast_one, Nat.add_sub_cancel] at hA
      simp [hA]
    · have hr1 : r - 1 ∉ A τ := by simpa using hno 1 le_rfl (by omega)
      simp only [hr1, ↓reduceIte]
      have h := ih (r := r - 1) (k := k - 1) (by omega) (by omega)
        (by
          rw [show r - 1 - ((k - 1 : ℕ) : ℤ) = r - k by
            push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring,
            show τ - (k - 1) = τ + 1 - k by omega]
          exact hA)
        (fun k' h1' h2' => by
          have := hno (k' + 1) (by omega) (by omega)
          rw [show r - 1 - (k' : ℤ) = r - ((k' + 1 : ℕ) : ℤ) by push_cast; ring,
            show τ - k' = τ + 1 - (k' + 1) by omega]
          exact this)
      have hne : k - 1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceIte]
      omega

/-- With no hit on the backward light ray, there is no message. -/
theorem msgP_of_no_hit {τ : ℕ} {r : ℤ} (hno : ∀ k : ℕ, 1 ≤ k → k ≤ τ → r - k ∉ A (τ - k)) :
    msgP A τ r = 0 := by
  induction τ generalizing r with
  | zero => rfl
  | succ τ ih =>
    simp only [msgP]
    rw [substepP_apply]
    have hr1 : r - 1 ∉ A τ := by simpa using hno 1 le_rfl (by omega)
    have h := ih (r := r - 1) (fun k h1 h2 => by
      have := hno (k + 1) (by omega) (by omega)
      rw [show r - 1 - (k : ℤ) = r - ((k + 1 : ℕ) : ℤ) by push_cast; ring,
        show τ - k = τ + 1 - (k + 1) by omega]
      exact this)
    simp [hr1, h]

theorem msgM_of_hit {τ k : ℕ} {r : ℤ} (hk1 : 1 ≤ k) (hkτ : k ≤ τ) (hA : r + k ∈ A (τ - k))
    (hno : ∀ k' : ℕ, 1 ≤ k' → k' < k → r + k' ∉ A (τ - k')) : msgM A τ r = k := by
  induction τ generalizing r k with
  | zero => omega
  | succ τ ih =>
    simp only [msgM]
    rw [substepM_apply]
    by_cases h1 : k = 1
    · subst h1
      simp only [Nat.cast_one, Nat.add_sub_cancel] at hA
      simp [hA]
    · have hr1 : r + 1 ∉ A τ := by simpa using hno 1 le_rfl (by omega)
      simp only [hr1, ↓reduceIte]
      have h := ih (r := r + 1) (k := k - 1) (by omega) (by omega)
        (by
          rw [show r + 1 + ((k - 1 : ℕ) : ℤ) = r + k by
            push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring,
            show τ - (k - 1) = τ + 1 - k by omega]
          exact hA)
        (fun k' h1' h2' => by
          have := hno (k' + 1) (by omega) (by omega)
          rw [show r + 1 + (k' : ℤ) = r + ((k' + 1 : ℕ) : ℤ) by push_cast; ring,
            show τ - k' = τ + 1 - (k' + 1) by omega]
          exact this)
      have hne : k - 1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceIte]
      omega

theorem msgM_of_no_hit {τ : ℕ} {r : ℤ} (hno : ∀ k : ℕ, 1 ≤ k → k ≤ τ → r + k ∉ A (τ - k)) :
    msgM A τ r = 0 := by
  induction τ generalizing r with
  | zero => rfl
  | succ τ ih =>
    simp only [msgM]
    rw [substepM_apply]
    have hr1 : r + 1 ∉ A τ := by simpa using hno 1 le_rfl (by omega)
    have h := ih (r := r + 1) (fun k h1 h2 => by
      have := hno (k + 1) (by omega) (by omega)
      rw [show r + 1 + (k : ℤ) = r + ((k + 1 : ℕ) : ℤ) by push_cast; ring,
        show τ - k = τ + 1 - (k + 1) by omega]
      exact this)
    simp [hr1, h]

end Rays

/-! ### The decoder's messages are light-ray messages -/

/-- The run of the decoder at speed `v` from the error set `E` with no messages. -/
def run (v : ℕ) (E : Finset ℤ) (t : ℕ) : St := (stepF v)^[t] ⟨E, fun _ => 0, fun _ => 0⟩

/-- The anyon set during global substep `σ`: that of the error set at step `σ / v`. -/
def hist (v : ℕ) (E : Finset ℤ) (σ : ℕ) : Finset ℤ := anyons (run v E (σ / v)).E

theorem msgP_add_of_const {A : ℕ → Finset ℤ} {τ : ℕ} {B : Finset ℤ} (j : ℕ)
    (hB : ∀ σ, τ ≤ σ → σ < τ + j → A σ = B) : msgP A (τ + j) = (substepP B)^[j] (msgP A τ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ← ih (fun σ h1 h2 => hB σ h1 (by omega))]
    simp only [msgP, hB (τ + j) (by omega) (by omega)]

theorem msgM_add_of_const {A : ℕ → Finset ℤ} {τ : ℕ} {B : Finset ℤ} (j : ℕ)
    (hB : ∀ σ, τ ≤ σ → σ < τ + j → A σ = B) : msgM A (τ + j) = (substepM B)^[j] (msgM A τ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ← ih (fun σ h1 h2 => hB σ h1 (by omega))]
    simp only [msgM, hB (τ + j) (by omega) (by omega)]

/-- **The decoder's messages after `t` steps are the light-ray messages of its anyon history.** -/
theorem run_msg (v : ℕ) (E : Finset ℤ) (t : ℕ) :
    (run v E t).mp = msgP (hist v E) (t * v) ∧ (run v E t).mm = msgM (hist v E) (t * v) := by
  induction t with
  | zero => exact ⟨by simp [run, msgP], by simp [run, msgM]⟩
  | succ t ih =>
    have hrun : run v E (t + 1) = stepF v (run v E t) := by
      simp only [run]; rw [Function.iterate_succ_apply']
    have hB : ∀ σ, t * v ≤ σ → σ < t * v + v → hist v E σ = anyons (run v E t).E := by
      intro σ h1 h2
      unfold hist
      congr 3
      exact Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)
    rw [hrun, Nat.succ_mul]
    exact ⟨by rw [msgP_add_of_const v hB, ← ih.1]; rfl,
      by rw [msgM_add_of_const v hB, ← ih.2]; rfl⟩

/-! ### Partners from decoding, for any rule that flips edges only next to anyons -/

section Local

/-- A sequence of error sets in which an edge changes only next to an anyon. -/
def LocalRule (Es : ℕ → Finset ℤ) : Prop :=
  ∀ t e, (e ∈ Es (t + 1) ↔ e ∈ Es t) ∨ e ∈ anyons (Es t) ∨ e + 1 ∈ anyons (Es t)

variable {Es : ℕ → Finset ℤ}

theorem LocalRule.near (h : LocalRule Es) {t : ℕ} {y : ℤ} (hy : y ∈ anyons (Es (t + 1))) :
    ∃ x ∈ anyons (Es t), |x - y| ≤ 1 := by
  by_contra hc
  push Not at hc
  have hno : ∀ x, y - 1 ≤ x → x ≤ y + 1 → x ∉ anyons (Es t) := fun x h1 h2 hx => by
    have := hc x hx
    rw [lt_abs] at this
    omega
  have hsame : ∀ e, y - 1 ≤ e → e ≤ y → (e ∈ Es (t + 1) ↔ e ∈ Es t) := by
    intro e h1 h2
    rcases h t e with h' | h' | h'
    · exact h'
    · exact absurd h' (hno e (by omega) (by omega))
    · exact absurd h' (hno (e + 1) (by omega) (by omega))
  have hyE : y ∉ anyons (Es t) := hno y (by omega) (by omega)
  rw [mem_anyons] at hy hyE
  have h1 := hsame (y - 1) (by omega) (by omega)
  have h2 := hsame y (by omega) (by omega)
  simp only [ne_eq, decide_eq_decide, not_not] at hy hyE
  exact hy (h1.trans (hyE.trans h2.symm))

/-- Without anyons at the sites `a + 1, …, b`, the edges `a` and `b` agree. -/
theorem mem_iff_of_no_anyons' {E : Finset ℤ} {a b : ℤ} (hab : a ≤ b)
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

/-- **An isolated anyon survives**, for any rule flipping edges only next to anyons. -/
theorem LocalRule.anyons_nonempty (h : LocalRule Es) {t : ℕ} {x : ℤ}
    (hx : x ∈ anyons (Es t)) (u : ℕ)
    (hiso : ∀ y ∈ anyons (Es t), y ≠ x → 2 * (u : ℤ) + 1 < |x - y|) :
    (anyons (Es (t + u))).Nonempty := by
  set s : ℤ := 2 * u + 1 with hs
  set pL : ℤ := x - u - 1
  set pR : ℤ := x + u
  have inv : ∀ u' : ℕ, u' ≤ u →
      (∀ y ∈ anyons (Es (t + u')), x - s + u' ≤ y → y ≤ x + s - u' → |y - x| ≤ u') ∧
      (pL ∈ Es (t + u') ↔ pL ∈ Es t) ∧ (pR ∈ Es (t + u') ↔ pR ∈ Es t) := by
    intro u' hu'
    induction u' with
    | zero =>
      refine ⟨fun y hy h1 h2 => ?_, Iff.rfl, Iff.rfl⟩
      by_cases hyx : y = x
      · simp [hyx]
      · have := hiso y hy hyx
        rw [abs_sub_comm, lt_abs] at this
        push_cast at h1 h2
        omega
    | succ u' ih =>
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have hu'' : (u' : ℤ) < u := by exact_mod_cast hu'
      have hkeep : ∀ p, (p = pL ∨ p = pR) → (p ∈ Es (t + (u' + 1)) ↔ p ∈ Es (t + u')) := by
        intro p hp
        rcases h (t + u') p with h' | h' | h'
        · exact h'
        · exfalso
          have := i1 _ h' (by rcases hp with rfl | rfl <;> omega)
            (by rcases hp with rfl | rfl <;> omega)
          rw [abs_le] at this
          rcases hp with rfl | rfl <;> omega
        · exfalso
          have := i1 _ h' (by rcases hp with rfl | rfl <;> omega)
            (by rcases hp with rfl | rfl <;> omega)
          rw [abs_le] at this
          rcases hp with rfl | rfl <;> omega
      refine ⟨fun y hy h1 h2 => ?_, ?_, ?_⟩
      · rw [← add_assoc] at hy
        obtain ⟨y', hy', hyy⟩ := h.near hy
        rw [abs_le] at hyy
        push_cast at h1 h2 ⊢
        have := i1 y' hy' (by omega) (by omega)
        rw [abs_le] at this ⊢
        omega
      · rw [hkeep pL (Or.inl rfl), i2]
      · rw [hkeep pR (Or.inr rfl), i3]
  obtain ⟨-, hL, hR⟩ := inv u le_rfl
  have hnoL : ∀ y, pL + 1 ≤ y → y ≤ x - 1 → y ∉ anyons (Es t) := fun y h1 h2 hy => by
    have := hiso y hy (by omega)
    rw [lt_abs] at this
    omega
  have hnoR : ∀ y, x + 1 ≤ y → y ≤ pR → y ∉ anyons (Es t) := fun y h1 h2 hy => by
    have := hiso y hy (by omega)
    rw [lt_abs] at this
    omega
  have e1 := mem_iff_of_no_anyons' (E := Es t) (a := pL) (b := x - 1) (by omega) hnoL
  have e2 := mem_iff_of_no_anyons' (E := Es t) (a := x) (b := pR) (by omega) hnoR
  rw [mem_anyons] at hx
  have hdiff : ¬ (pL ∈ Es t ↔ pR ∈ Es t) := by
    rw [e1, ← e2]
    intro h
    exact hx (by simp [h])
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  apply hdiff
  rw [← hL, ← hR]
  exact mem_iff_of_no_anyons' (by omega) fun y _ _ hy => by rw [hne] at hy; exact notMem_empty y hy

/-- **Partners from decoding.** If the sequence has no anyon at time `T`, then at every time
`t ≤ T` every anyon has another anyon within distance `2 (T - t) + 1`. -/
theorem LocalRule.hasPartner (h : LocalRule Es) {T : ℕ} (hT : anyons (Es T) = ∅) {t : ℕ}
    (ht : t ≤ T) : ∀ x ∈ anyons (Es t), ∃ y ∈ anyons (Es t), y ≠ x ∧
      |x - y| ≤ 2 * ((T - t : ℕ) : ℤ) + 1 := by
  intro x hx
  by_contra hc
  push Not at hc
  have := h.anyons_nonempty hx (T - t) fun y hy hyx => hc y hy hyx
  rw [Nat.add_sub_cancel' ht, hT] at this
  exact not_nonempty_empty this

end Local

/-- The decoder at speed `v` flips edges only next to anyons. -/
theorem localRule_run (v : ℕ) (E : Finset ℤ) : LocalRule fun t => (run v E t).E := by
  intro t e
  have hrun : run v E (t + 1) = stepF v (run v E t) := by
    simp only [run]; rw [Function.iterate_succ_apply']
  simp only [hrun, stepF]
  by_cases hf : e ∈ flipsF (anyons (run v E t).E)
      ((substepP (anyons (run v E t).E))^[v] (run v E t).mp)
      ((substepM (anyons (run v E t).E))^[v] (run v E t).mm)
  · right
    unfold flipsF at hf
    rw [mem_union, mem_filter, mem_image] at hf
    rcases hf with ⟨hx, -⟩ | ⟨x, hx, rfl⟩
    · exact Or.inl hx
    · right; simpa using (mem_filter.1 hx).1
  · left
    simp only [mem_union, mem_sdiff]
    tauto

/-! ### Light rays with arbitrary initial messages -/

section RaysInit

variable (A : ℕ → Finset ℤ) (m₀ : ℤ → ℕ)

/-- The `m⁺` field after `τ` substeps from the initial field `m₀`. -/
def msgPi : ℕ → ℤ → ℕ
  | 0 => m₀
  | τ + 1 => substepP (A τ) (msgPi τ)

/-- The `m⁻` field after `τ` substeps from the initial field `m₀`. -/
def msgMi : ℕ → ℤ → ℕ
  | 0 => m₀
  | τ + 1 => substepM (A τ) (msgMi τ)

variable {A m₀}

theorem msgPi_of_hit {τ k : ℕ} {r : ℤ} (hk1 : 1 ≤ k) (hkτ : k ≤ τ) (hA : r - k ∈ A (τ - k))
    (hno : ∀ k' : ℕ, 1 ≤ k' → k' < k → r - k' ∉ A (τ - k')) : msgPi A m₀ τ r = k := by
  induction τ generalizing r k with
  | zero => omega
  | succ τ ih =>
    simp only [msgPi]
    rw [substepP_apply]
    by_cases h1 : k = 1
    · subst h1
      simp only [Nat.cast_one, Nat.add_sub_cancel] at hA
      simp [hA]
    · have hr1 : r - 1 ∉ A τ := by simpa using hno 1 le_rfl (by omega)
      simp only [hr1, ↓reduceIte]
      have h := ih (r := r - 1) (k := k - 1) (by omega) (by omega)
        (by
          rw [show r - 1 - ((k - 1 : ℕ) : ℤ) = r - k by
            push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring,
            show τ - (k - 1) = τ + 1 - k by omega]
          exact hA)
        (fun k' h1' h2' => by
          have := hno (k' + 1) (by omega) (by omega)
          rw [show r - 1 - (k' : ℤ) = r - ((k' + 1 : ℕ) : ℤ) by push_cast; ring,
            show τ - k' = τ + 1 - (k' + 1) by omega]
          exact this)
      have hne : k - 1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceIte]
      omega

/-- **Old messages only grow.** With no hit on the backward light ray, the message is the initial
message from `r - τ`, advanced by `τ`. -/
theorem msgPi_of_no_hit {τ : ℕ} {r : ℤ} (hno : ∀ k : ℕ, 1 ≤ k → k ≤ τ → r - k ∉ A (τ - k)) :
    msgPi A m₀ τ r = if m₀ (r - τ) = 0 then 0 else m₀ (r - τ) + τ := by
  induction τ generalizing r with
  | zero => simp [msgPi]
  | succ τ ih =>
    simp only [msgPi]
    rw [substepP_apply]
    have hr1 : r - 1 ∉ A τ := by simpa using hno 1 le_rfl (by omega)
    have h := ih (r := r - 1) (fun k h1 h2 => by
      have := hno (k + 1) (by omega) (by omega)
      rw [show r - 1 - (k : ℤ) = r - ((k + 1 : ℕ) : ℤ) by push_cast; ring,
        show τ - k = τ + 1 - (k + 1) by omega]
      exact this)
    simp only [hr1, ↓reduceIte, h]
    have e : r - 1 - (τ : ℤ) = r - ((τ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    split_ifs <;> omega

theorem msgMi_of_hit {τ k : ℕ} {r : ℤ} (hk1 : 1 ≤ k) (hkτ : k ≤ τ) (hA : r + k ∈ A (τ - k))
    (hno : ∀ k' : ℕ, 1 ≤ k' → k' < k → r + k' ∉ A (τ - k')) : msgMi A m₀ τ r = k := by
  induction τ generalizing r k with
  | zero => omega
  | succ τ ih =>
    simp only [msgMi]
    rw [substepM_apply]
    by_cases h1 : k = 1
    · subst h1
      simp only [Nat.cast_one, Nat.add_sub_cancel] at hA
      simp [hA]
    · have hr1 : r + 1 ∉ A τ := by simpa using hno 1 le_rfl (by omega)
      simp only [hr1, ↓reduceIte]
      have h := ih (r := r + 1) (k := k - 1) (by omega) (by omega)
        (by
          rw [show r + 1 + ((k - 1 : ℕ) : ℤ) = r + k by
            push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring,
            show τ - (k - 1) = τ + 1 - k by omega]
          exact hA)
        (fun k' h1' h2' => by
          have := hno (k' + 1) (by omega) (by omega)
          rw [show r + 1 + (k' : ℤ) = r + ((k' + 1 : ℕ) : ℤ) by push_cast; ring,
            show τ - k' = τ + 1 - (k' + 1) by omega]
          exact this)
      have hne : k - 1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceIte]
      omega

theorem msgMi_of_no_hit {τ : ℕ} {r : ℤ} (hno : ∀ k : ℕ, 1 ≤ k → k ≤ τ → r + k ∉ A (τ - k)) :
    msgMi A m₀ τ r = if m₀ (r + τ) = 0 then 0 else m₀ (r + τ) + τ := by
  induction τ generalizing r with
  | zero => simp [msgMi]
  | succ τ ih =>
    simp only [msgMi]
    rw [substepM_apply]
    have hr1 : r + 1 ∉ A τ := by simpa using hno 1 le_rfl (by omega)
    have h := ih (r := r + 1) (fun k h1 h2 => by
      have := hno (k + 1) (by omega) (by omega)
      rw [show r + 1 + (k : ℤ) = r + ((k + 1 : ℕ) : ℤ) by push_cast; ring,
        show τ - k = τ + 1 - (k + 1) by omega]
      exact this)
    simp only [hr1, ↓reduceIte, h]
    have e : r + 1 + (τ : ℤ) = r + ((τ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    split_ifs <;> omega

end RaysInit

/-- The run of the decoder at speed `v` from an arbitrary state. -/
def runFrom (v : ℕ) (s : St) (t : ℕ) : St := (stepF v)^[t] s

/-- The anyon set during global substep `σ` of the run from `s`. -/
def histFrom (v : ℕ) (s : St) (σ : ℕ) : Finset ℤ := anyons (runFrom v s (σ / v)).E

theorem msgPi_add_of_const {A : ℕ → Finset ℤ} {m₀ : ℤ → ℕ} {τ : ℕ} {B : Finset ℤ} (j : ℕ)
    (hB : ∀ σ, τ ≤ σ → σ < τ + j → A σ = B) :
    msgPi A m₀ (τ + j) = (substepP B)^[j] (msgPi A m₀ τ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ← ih (fun σ h1 h2 => hB σ h1 (by omega))]
    simp only [msgPi, hB (τ + j) (by omega) (by omega)]

theorem msgMi_add_of_const {A : ℕ → Finset ℤ} {m₀ : ℤ → ℕ} {τ : ℕ} {B : Finset ℤ} (j : ℕ)
    (hB : ∀ σ, τ ≤ σ → σ < τ + j → A σ = B) :
    msgMi A m₀ (τ + j) = (substepM B)^[j] (msgMi A m₀ τ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ← ih (fun σ h1 h2 => hB σ h1 (by omega))]
    simp only [msgMi, hB (τ + j) (by omega) (by omega)]

/-- **The decoder's messages from an arbitrary state are light-ray messages with that state's
messages as initial field.** -/
theorem runFrom_msg (v : ℕ) (s : St) (t : ℕ) :
    (runFrom v s t).mp = msgPi (histFrom v s) s.mp (t * v) ∧
      (runFrom v s t).mm = msgMi (histFrom v s) s.mm (t * v) := by
  induction t with
  | zero => exact ⟨by simp [runFrom, msgPi], by simp [runFrom, msgMi]⟩
  | succ t ih =>
    have hrun : runFrom v s (t + 1) = stepF v (runFrom v s t) := by
      simp only [runFrom]; rw [Function.iterate_succ_apply']
    have hB : ∀ σ, t * v ≤ σ → σ < t * v + v → histFrom v s σ = anyons (runFrom v s t).E := by
      intro σ h1 h2
      unfold histFrom
      congr 3
      exact Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)
    rw [hrun, Nat.succ_mul]
    exact ⟨by rw [msgPi_add_of_const v hB, ← ih.1]; rfl,
      by rw [msgMi_add_of_const v hB, ← ih.2]; rfl⟩

end LakeFin
