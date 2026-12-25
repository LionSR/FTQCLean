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
* `LakeFin.Confined.iterate`, **confinement**: an error set inside `[c, d)` with no messages
  entering from outside stays inside `[c, d)` forever.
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

end LakeFin
