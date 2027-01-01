/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Unitary.Frame

/-!
# The measurement-free circuit is Toom's rule with new errors and measurement errors

For each of the two sectors `s` the data errors at the beginning of its half rounds `2 t + s` follow
the process `SweepRule.Dim.errors` for `toomRule`, exactly, with new errors `newE` and measurement
errors `measE` (`errors_add_newE`). Everything that a half round of the sector and the following
half round of the other sector change, except the correction for the record, is a new error.

`exists_cause_newE`, `exists_cause_measE`: where these are not zero, there is a Pauli error in the
circuit at a qubit `q` that is near in the sense of `nearM`, `nearW`, `nearU`.
-/

open Finset

namespace SweepRule.Unitary

variable {L : ℕ} (P : ℕ → ℕ → Frame L)

/-- The data errors that the half round `h` corrects, at its beginning. -/
def obs (h : ℕ) (c : Cell 4 L) : F2 := if #c.2 = 2 then st P h false c else 0

/-- The values of the ancillas after step 7. -/
def record (h : ℕ) (c : Cell 4 L) : F2 := run (P h) (st P h) 8 true c

/-- The new errors of the sector `s`. -/
def newE (s : ℕ) : ℕ → Cell 4 L → F2
  | 0 => obs P s
  | t + 1 => obs P (2 * t + s + 2) + obs P (2 * t + s) +
      correction toomRule (record P (2 * t + s))

/-- The measurement errors of the sector `s`. -/
def measE (s t : ℕ) (c : Cell 4 L) : F2 :=
  if #c.2 = 1 then record P (2 * t + s) c + boundary (obs P (2 * t + s)) c else 0

theorem correction_congr {r r' : Cell 4 L → F2} (h : ∀ v i, r (v, {i}) = r' (v, {i})) :
    correction toomRule r = correction toomRule r' := by
  funext c
  simp only [correction, toomRule, h]

/-- **One sector of the circuit is Toom's rule**, with these errors. -/
theorem errors_add_newE (s n : ℕ) :
    Dim.errors (fun _ => toomRule) (newE P s) (measE P s) n + newE P s n = obs P (2 * n + s) := by
  have h2 : ∀ a b : F2, a + (b + a) = b := by decide
  have h3 : ∀ a b c : F2, a + b + (c + a + b) = c := by decide
  induction n with
  | zero => rw [Dim.errors, zero_add, newE, mul_zero, zero_add]
  | succ n ih =>
    rw [Dim.errors, ih, correction_congr (r' := record P (2 * n + s)) fun v i => ?_, newE,
      show 2 * (n + 1) + s = 2 * n + s + 2 by ring]
    · funext c
      exact h3 _ _ _
    · simp only [Pi.add_apply, measE, card_singleton, ite_true]
      exact h2 _ _

theorem st_succ (h : ℕ) (k : Bool) (c : Cell 4 L) :
    st P (h + 1) k c = half (P h) (st P h) (!k) (dualCell c) := rfl

/-! ### Causes -/

/-- The edges of a face. -/
def edg (q : Cell 4 L) : Finset (Cell 4 L) := q.2.biUnion fun i => (q.2.erase i).biUnion fun j =>
  univ.image fun s => (q.1 + sh s j, {i})

/-- The faces of an edge. -/
def cof (q : Cell 4 L) : Finset (Cell 4 L) := (q.2)ᶜ.biUnion fun j =>
  univ.image fun s => (q.1 - sh s j, insert j q.2)

/-- The faces that an ancilla controls. -/
def fwd (q : Cell 4 L) : Finset (Cell 4 L) := (q.2)ᶜ.image fun j => (q.1, insert j q.2)

/-- Measurement errors that an error at `q` after the step `m` can cause. -/
def nearM (m : ℕ) (q : Cell 4 L) : Finset (Cell 4 L) :=
  if #q.2 = 2 ∧ m ≤ 6 then edg q else if #q.2 = 1 ∧ m ≤ 7 then {q} else ∅

/-- New errors that an error in a half round of the same sector can cause. -/
def nearW (m : ℕ) (q : Cell 4 L) : Finset (Cell 4 L) :=
  if #q.2 = 2 then {q} else if #q.2 = 1 ∧ 8 ≤ m then fwd q else ∅

/-- New errors, on the dual lattice, that an error in a half round of the other sector can cause. -/
def nearU (m : ℕ) (q : Cell 4 L) : Finset (Cell 4 L) :=
  if #q.2 = 2 then {q} else if #q.2 = 1 ∧ m ≤ 6 then cof q else ∅

/-- An error at `q` after the step `m` of the half round `h` can cause the fault `(t, d)` of the
sector `s`: a measurement error if `d` is an edge and a new error if it is a face. -/
def Rel (s h m : ℕ) (q : Cell 4 L) (t : ℕ) (d : Cell 4 L) : Prop :=
  (h = 2 * t + s ∧ d ∈ nearM m q) ∨ (h + 2 = 2 * t + s ∧ d ∈ nearW m q) ∨
    (h + 1 = 2 * t + s ∧ dualCell d ∈ nearU m q)

variable {P}

theorem mem_edg {f : Cell 4 L} {i j : Fin 4} (hi : i ∈ f.2) (hj : j ∈ f.2.erase i) (s : Bool) :
    ((f.1 + sh s j, {i}) : Cell 4 L) ∈ edg f :=
  mem_biUnion.2 ⟨i, hi, mem_biUnion.2 ⟨j, hj, mem_image_of_mem _ (mem_univ s)⟩⟩

theorem mem_cof {f : Cell 4 L} (hf : #f.2 = 2) {i j : Fin 4} (hi : i ∈ f.2) (hj : j ∈ f.2.erase i)
    (s : Bool) : f ∈ cof ((f.1 + sh s j, {i}) : Cell 4 L) := by
  have h : ∀ S : Finset (Fin 4), #S = 2 → ∀ i ∈ S, ∀ j ∈ S.erase i,
      j ∈ ({i} : Finset (Fin 4))ᶜ ∧ insert j {i} = S := by decide
  obtain ⟨h1, h2⟩ := h _ hf i hi j hj
  refine mem_biUnion.2 ⟨j, h1, mem_image.2 ⟨s, mem_univ _, Prod.ext ?_ h2⟩⟩
  exact add_sub_cancel_right _ _

theorem mem_fwd {f : Cell 4 L} (hf : #f.2 = 2) {i : Fin 4} (hi : i ∈ f.2) :
    f ∈ fwd ((f.1, {i}) : Cell 4 L) := by
  have h : ∀ S : Finset (Fin 4), #S = 2 → ∀ i ∈ S,
      ∃ j ∈ ({i} : Finset (Fin 4))ᶜ, insert j {i} = S := by decide
  obtain ⟨j, h1, h2⟩ := h _ hf i hi
  exact mem_image.2 ⟨j, h1, Prod.ext rfl h2⟩

theorem card_dual {c : Cell 4 L} (h : #c.2 = 2) : #(dualCell c).2 = 2 :=
  (Dim.card_dualCell c rfl).2 h

/-- The spreading of errors in a half round of the other sector. -/
theorem exists_cause_spread {h : ℕ} {f : Cell 4 L} (hf : #f.2 = 2)
    (hne : half (P h) (st P h) true f ≠ st P h true f) :
    ∃ m < 11, ∃ k q, P h m k q ≠ 0 ∧ f ∈ nearU m q := by
  by_contra hno
  push Not at hno
  refine hne (run_spread hf (fun m hm => ?_) fun i hi j hj s m hm => ?_) <;> by_contra h1
  · exact hno m hm _ _ h1 (by simp [nearU, hf])
  · refine hno m (by omega) _ _ h1 ?_
    rw [nearU, ite_eq_right (by simp), ite_eq_left ⟨card_singleton i, hm⟩]
    exact mem_cof hf hi hj s

/-- **The causes of the new errors.** -/
theorem exists_cause_newE {s : ℕ} (hs : s ≤ 1) {t : ℕ} {d : Cell 4 L} (hd : newE P s t d ≠ 0) :
    ∃ h, ∃ m < 11, ∃ k q, P h m k q ≠ 0 ∧ Rel s h m q t d := by
  have h2 : #d.2 = 2 := by
    by_contra h
    cases t <;> simp [newE, obs, correction, h] at hd
  cases t with
  | zero =>
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · simp [newE, obs, st] at hd
    · have h0 : st P 0 true (dualCell d) = 0 := rfl
      have h1 : st P (0 + 1) false d = half (P 0) (st P 0) true (dualCell d) := by
        rw [st_succ, Bool.not_false]
      rw [newE, obs, ite_eq_left h2, ← zero_add 1, h1] at hd
      obtain ⟨m, hm, k, q, h3, h4⟩ := exists_cause_spread (P := P) (card_dual h2) (h := 0) (h0 ▸ hd)
      exact ⟨0, m, hm, k, q, h3, .inr (.inr ⟨rfl, h4⟩)⟩
  | succ t =>
    obtain ⟨h, hh⟩ : ∃ h, h = 2 * t + s := ⟨_, rfl⟩
    by_contra hno
    push Not at hno
    -- the other sector does not change the errors
    have h3 : st P (h + 2) false d = half (P h) (st P h) false d := by
      have h5 : st P (h + 1) true (dualCell d) = half (P h) (st P h) false d := by
        rw [st_succ, Dim.dualCell_dualCell, Bool.not_true]
      rw [st_succ, Bool.not_false, ← h5]
      by_contra h4
      obtain ⟨m, hm, k, q, h6, h7⟩ := exists_cause_spread (card_dual h2) h4
      exact hno (h + 1) m hm k q h6 (.inr (.inr ⟨by omega, h7⟩))
    -- the correction is the one for the record
    have h4 := run_correct (P := P h) (S := st P h) h2 (fun m hm => by
        by_contra h5
        exact hno h m hm _ _ h5 (.inr (.inl ⟨by omega, by simp [nearW, h2]⟩)))
      (fun i hi m hm hm' => by
        by_contra h5
        refine hno h m hm' _ _ h5 (.inr (.inl ⟨by omega, ?_⟩))
        rw [nearW, ite_eq_right (by simp), ite_eq_left ⟨card_singleton i, hm⟩]
        exact mem_fwd h2 hi)
    refine hd ?_
    simp only [newE, ← hh, Pi.add_apply, obs, ite_eq_left h2, correction, toomRule, record]
    rw [h3, h4]
    generalize st P h false d = a
    generalize (∏ i ∈ d.2, _ : F2) = b
    revert a b
    decide

/-- **The causes of the measurement errors.** -/
theorem exists_cause_measE {s t : ℕ} {d : Cell 4 L} (hd : measE P s t d ≠ 0) :
    ∃ h, ∃ m < 11, ∃ k q, P h m k q ≠ 0 ∧ Rel s h m q t d := by
  obtain ⟨v, S⟩ := d
  have h1 : #S = 1 := by
    by_contra h
    exact hd (ite_eq_right h)
  obtain ⟨i, rfl⟩ := card_eq_one.1 h1
  set h := 2 * t + s with hh
  by_contra hno
  push Not at hno
  have hl : ∀ m ≤ 7, ((v, {i}) : Cell 4 L) ∈ nearM m (v, {i}) := fun m hm => by
    simp [nearM, hm]
  have h2 := run_record (P := P h) (S := st P h) (v := v) (i := i)
    (fun m hm => by
      by_contra h3
      exact hno h m (by omega) _ _ h3 (.inl ⟨hh, hl m (by omega)⟩))
    (by
      by_contra h3
      exact hno h 7 (by omega) _ _ h3 (.inl ⟨hh, hl 7 le_rfl⟩))
    (fun j hj s' m hm => by
      by_contra h3
      refine hno h m (by omega) _ _ h3 (.inl ⟨hh, ?_⟩)
      rw [nearM, ite_eq_left ⟨card_pair hj, hm⟩]
      have h4 := mem_edg (f := (v - sh s' j, {j, i})) (i := i) (j := j) (by simp) (by simp [hj]) s'
      rwa [sub_add_cancel] at h4)
  refine hd ?_
  have h3 : boundary (obs P h) (v, {i}) = boundary (st P h false) (v, {i}) := by
    refine sum_congr rfl fun j hj => ?_
    have h4 : #(insert j ({i} : Finset (Fin 4))) = 2 := card_pair (by simpa using hj)
    simp only [obs, h4, ite_true]
  have hF : ∀ a : F2, a + a = 0 := by decide
  rw [measE, ite_eq_left (card_singleton i), record, ← hh, h2, h3]
  exact hF _

/-! ### The number of effects -/

theorem card_edg {q : Cell 4 L} (h : #q.2 = 2) : #(edg q) ≤ 4 := by
  refine (card_biUnion_le_card_mul _ _ 2 fun i hi => ?_).trans (by omega)
  refine (card_biUnion_le_card_mul _ _ 2 fun j _ => card_image_le.trans (by simp)).trans ?_
  rw [card_erase_of_mem hi, h]

theorem card_cof {q : Cell 4 L} (h : #q.2 = 1) : #(cof q) ≤ 6 := by
  refine (card_biUnion_le_card_mul _ _ 2 fun j _ => card_image_le.trans (by simp)).trans ?_
  rw [card_compl, h, Fintype.card_fin]

theorem card_fwd {q : Cell 4 L} (h : #q.2 = 1) : #(fwd q) ≤ 3 :=
  card_image_le.trans (by rw [card_compl, h, Fintype.card_fin])

/-- The number of effects of an error at one qubit. -/
theorem card_near (m : ℕ) (q : Cell 4 L) :
    #(nearM m q ∪ nearW m q) ≤ (if #q.2 = 2 then if m ≤ 6 then 5 else 1 else
      if #q.2 = 1 then if m ≤ 7 then 1 else 3 else 0) ∧
    #(nearU m q) ≤ (if #q.2 = 2 then 1 else if #q.2 = 1 then if m ≤ 6 then 6 else 0 else 0) := by
  by_cases h2 : #q.2 = 2
  · have := card_edg h2
    refine ⟨(card_union_le _ _).trans ?_, ?_⟩ <;> simp only [nearM, nearW, nearU, h2, true_and,
      ite_true, card_singleton]
    · split_ifs <;> simp_all
      omega
    · exact le_rfl
  · by_cases h1 : #q.2 = 1
    · have := card_cof h1
      have := card_fwd h1
      refine ⟨(card_union_le _ _).trans ?_, ?_⟩ <;> simp only [nearM, nearW, nearU, h1,
        true_and, ite_true] <;> split_ifs <;> simp_all
      omega
    · simp [nearM, nearW, nearU, h1, h2]

end SweepRule.Unitary
