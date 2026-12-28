/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.ParitySearch
import FTQCLean.Binary.F2
import Mathlib.Data.Finset.Card

/-!
# Soundness of the sparse parity search

New general certificate for excluding small even supports. Let `T` be
the unknown remaining columns and `b` the number of odd distinguished
checks. Every column lies in exactly one such check, so `b ≤ |T|`.
The budget invariant is `|T| ≤ 2 * cap + b`. Hitting an even distinguished
check consumes one unit of budget, while hitting an odd one preserves
the budget. This rules out the former choice when the budget is zero.

The search is complete for the purpose of an exclusion proof. The
selected row must be odd, and at least one remaining column in any
solution must hit that row. All such choices are tested.
-/

open Finset

namespace ParitySearch

variable {ι ρ : Type}

private theorem bit_and (s i : ℕ) : Nat.land s (2 ^ i) = 0 ↔ s.testBit i = false := by
  change s &&& 2 ^ i = 0 ↔ _
  rw [Nat.and_two_pow]
  cases s.testBit i <;> simp

private theorem hit_tags {e : Entry} {es : List Entry} {s : ℕ}
    (he : e ∈ es) (h : Nat.land s e.tag ≠ 0) : Nat.land s (tags es) ≠ 0 := by
  suffices ∀ k, e.tag.testBit k = true → (tags es).testBit k = true by
    intro hs
    apply h
    refine Nat.eq_of_testBit_eq fun k => ?_
    change (s &&& e.tag).testBit k = _
    have hk := congrArg (fun a => Nat.testBit a k) hs
    change (s &&& tags es).testBit k = _ at hk
    rw [Nat.testBit_and] at hk ⊢
    cases ht : e.tag.testBit k with
    | false => simp
    | true => rwa [this k ht] at hk
  intro k hk
  induction es with
  | nil => simp at he
  | cons x xs ih =>
    change (x.tag ||| tags xs).testBit k = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl hk
    · exact Or.inr (ih he)

private theorem scan_odd {query : ℕ → Row} {fuel used s cap : ℕ}
    (h : scan query fuel used s cap = true) : oddRow (query s) s = true := by
  cases fuel with
  | zero => exact h
  | succ n => exact (Bool.and_eq_true _ _ ▸ h : _ ∧ _).1

private theorem scan_step {query : ℕ → Row} {fuel used s cap : ℕ} {a : Entry}
    (h : scan query (fuel + 1) used s cap = true) (ha : a ∈ (query s).entries)
    (hr : (query s).tags = tags (query s).entries)
    (hf : Nat.land used a.mark = 0) (ht : cap = 0 → Nat.land s a.tag ≠ 0) :
    scan query fuel (Nat.lor used a.mark) (Nat.xor s a.bits)
      (bif Nat.beq (Nat.land s a.tag) 0 then Nat.sub cap 1 else cap) = true := by
  have hc := (Bool.and_eq_true _ _ ▸ h : _ ∧ _).2
  have hf' := Nat.beq_eq.mpr hf
  by_cases h0 : cap = 0
  · have he := ht h0
    have hm := hit_tags ha he
    subst cap
    rw [show Nat.beq 0 0 = true by rfl,Bool.cond_true,Bool.or_eq_true] at hc
    obtain hh | hh := hc
    · rw [hr,Nat.beq_eq] at hh
      exact (hm hh).elim
    have hi := BitCheck.of_allR hh a ha
    have hb : Nat.beq (Nat.land s a.tag) 0 = false :=
      Bool.eq_false_iff.mpr (fun h => he (Nat.beq_eq.mp h))
    rw [hb,Bool.cond_false]
    rw [hf',hb] at hi
    exact hi
  · have hb : cap.beq 0 = false :=
      Bool.eq_false_iff.mpr (fun h => h0 (Nat.beq_eq.mp h))
    rw [hb,Bool.cond_false] at hc
    have hi := BitCheck.of_allR hc a ha
    rw [hf'] at hi
    exact hi

namespace Layout

variable {L : Layout ι ρ} {H : ρ → ι → F2} {T : Finset ι} {s used cap fuel k : ℕ}

/-- The semantic checks on the packed data. There is no need for the
lists of incident columns to be sorted or free of duplicates. -/
structure Valid (L : Layout ι ρ) (H : ρ → ι → F2) : Prop where
  inj : Function.Injective L.slot
  bit (i : ι) (j : ρ) : (L.packed i).testBit (L.index j) = true ↔ H j i = 1
  mem (i : ι) : L.choose i ∈ L.block
  unique (i : ι) (j : ρ) : j ∈ L.block → (H j i = 1 ↔ j = L.choose i)
  cover (i : ι) (j : ρ) : H j i = 1 → i ∈ L.incident j

/-- Agreement of the packed syndrome with all equations of the
remaining support. Bits unused by the layout are irrelevant. -/
def Represents (L : Layout ι ρ) (H : ρ → ι → F2) (T : Finset ι) (s : ℕ) : Prop :=
  ∀ j, s.testBit (L.index j) = true ↔ ∑ i ∈ T, H j i = 1

def boundary (L : Layout ι ρ) (s : ℕ) := {j ∈ L.block | s.testBit (L.index j)}

private theorem Represents.exists_column (ht : L.Represents H T s) (j : ρ)
    (hj : s.testBit (L.index j) = true) : ∃ i ∈ T, H j i = 1 := by
  by_contra! h
  have he : ∑ i ∈ T, H j i = 0 :=
    sum_eq_zero fun i hi => (F2.eq_zero_or_eq_one _).resolve_right (h i hi)
  exact zero_ne_one (he.symm.trans ((ht j).mp hj))

theorem Valid.boundary_le (hv : L.Valid H) (ht : L.Represents H T s) :
    #(L.boundary s) ≤ #T := by
  classical
  refine (card_le_card (t := T.image L.choose) ?_).trans card_image_le
  intro j hj
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  obtain ⟨i,hi,he⟩ := ht.exists_column j hb
  exact mem_image.mpr ⟨i,hi,((hv.unique i j hj).mp he).symm⟩


private theorem Represents.erase [DecidableEq ι] (ht : L.Represents H T s) (hv : L.Valid H)
    {i : ι} (hi : i ∈ T) : L.Represents H (T.erase i) (Nat.xor s (L.packed i)) := by
  intro j
  change (s ^^^ L.packed i).testBit (L.index j) = true ↔ _
  rw [Nat.testBit_xor]
  have h₁ := ht j
  rw [← sum_erase_add T (H j) hi] at h₁
  have h₂ := hv.bit i j
  rcases F2.eq_zero_or_eq_one (H j i) with he | he
  · rw [he,add_zero] at h₁
    have hb : (L.packed i).testBit (L.index j) = false := by simpa [he] using not_congr h₂
    simpa [hb]
  · rw [he,add_eq_right] at h₁
    rw [h₂.mpr he]
    rcases F2.eq_zero_or_eq_one (∑ a ∈ T.erase i, H j a) with h | h
    · simp [h,h₁]
    · have hz : s.testBit (L.index j) = false :=
        Bool.eq_false_iff.mpr fun ha => one_ne_zero (h.symm.trans (h₁.mp ha))
      simp [h,hz]

private theorem Valid.boundary_hit (hv : L.Valid H) (s : ℕ) (i : ι) :
    #(L.boundary s) ≤ #(L.boundary (Nat.xor s (L.packed i))) + 1 := by
  classical
  refine (card_le_card (t := insert (L.choose i) (L.boundary (Nat.xor s (L.packed i)))) ?_).trans
    (card_insert_le _ _)
  intro j hj
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  rcases eq_or_ne j (L.choose i) with he | he
  · exact mem_insert.mpr (Or.inl he)
  have hz : (L.packed i).testBit (L.index j) = false := by
    exact Bool.eq_false_iff.mpr fun h => he ((hv.unique i j hj).mp ((hv.bit i j).mp h))
  refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hj,?_⟩))
  change (s ^^^ L.packed i).testBit (L.index j) = true
  simp [hb,hz]

private theorem Valid.boundary_miss (hv : L.Valid H) (i : ι)
    (h : s.testBit (L.index (L.choose i)) = false) :
    #(L.boundary s) + 1 ≤ #(L.boundary (Nat.xor s (L.packed i))) := by
  classical
  rw [← card_insert_of_notMem (show L.choose i ∉ L.boundary s by simp [boundary,h])]
  apply card_le_card
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · refine mem_filter.mpr ⟨hv.mem _,?_⟩
    change (s ^^^ L.packed i).testBit _ = true
    simp [h,hv.bit,hv.unique i _ (hv.mem i)]
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  have he : j ≠ L.choose i := by rintro rfl; simp [hb] at h
  have hz : (L.packed i).testBit (L.index j) = false := by
    exact Bool.eq_false_iff.mpr fun h => he ((hv.unique i j hj).mp ((hv.bit i j).mp h))
  refine mem_filter.mpr ⟨hj,?_⟩
  change (s ^^^ L.packed i).testBit _ = true
  simp [hb,hz]

variable {query : ℕ → Row}

private theorem row_bit {j : ρ} (h : oddRow (L.row j) s = true) :
    s.testBit (L.index j) = true := by
  by_contra he
  have hbit := Nat.beq_eq.mpr ((bit_and s (L.index j)).mpr (Bool.eq_false_iff.mpr he))
  change (!Nat.beq (Nat.land s (2 ^ L.index j)) 0) = true at h
  rw [hbit] at h
  contradiction

/-- **Soundness of the recursion.** If a compatible remaining support
exists, a branch starting in this state cannot pass the exclusion test. -/
theorem Valid.scan_false (hv : L.Valid H) (hq : ∀ s, ∃ j, query s = L.row j)
    (ht : L.Represents H T s) (hf : ∀ i ∈ T, used.testBit (L.slot i) = false)
    (hn : #T ≤ fuel) (hc : #T ≤ 2 * cap + #(L.boundary s)) :
    scan query fuel used s cap ≠ true := by
  classical
  induction fuel generalizing used s cap T with
  | zero =>
    intro h
    obtain ⟨j,hj⟩ := hq s
    have ho := scan_odd h
    rw [hj] at ho
    have hs := row_bit ho
    obtain ⟨i,hi,_⟩ := ht.exists_column j hs
    exact (not_lt_of_ge hn) (card_pos.mpr ⟨i,hi⟩)
  | succ n ih =>
    intro h
    obtain ⟨j,hj⟩ := hq s
    have ho := scan_odd h
    rw [hj] at ho
    have hs := row_bit ho
    obtain ⟨i,hi,he⟩ := ht.exists_column j hs
    have hri : L.entry i ∈ (query s).entries := by
      rw [hj]
      exact List.mem_map_of_mem (hv.cover i j he)
    have hf' : Nat.land used (L.entry i).mark = 0 := (bit_and _ _).mpr (hf i hi)
    have hti := ht.erase hv hi
    have hn' := card_erase_of_mem hi
    have hle := hv.boundary_le hti
    have hcap : cap = 0 → Nat.land s (L.entry i).tag ≠ 0 := by
      intro h0 htag
      have := hv.boundary_miss i ((bit_and _ _).mp htag)
      omega
    have step := scan_step h hri (by rw [hj]; rfl) hf' hcap
    refine ih hti ?_ (by omega) ?_ step
    · intro i' hi'
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi'
      change (used ||| 2 ^ L.slot i).testBit (L.slot i') = false
      rw [Nat.testBit_or,hf i' hi',Nat.testBit_two_pow]
      simp [hv.inj.ne hne.symm]
    · cases htag : Nat.beq (Nat.land s (L.entry i).tag) 0 with
      | true =>
        rw [Bool.cond_true,Nat.sub_eq]
        have hm := hv.boundary_miss i ((bit_and _ _).mp (Nat.beq_eq.mp htag))
        omega
      | false =>
        rw [Bool.cond_false]
        have := hv.boundary_hit s i
        omega

/-- **Exclusion from a least site.** Odd rows and the budget test
suffice to verify that no nonempty even support of size at most
`2 * k` has the prescribed least column. -/
theorem Valid.branch_excludes (hv : L.Valid H) (hq : ∀ s, ∃ j, query s = L.row j)
    {i : ι} (h : L.branch query k i = true)
    (he : ∀ j, ∑ a ∈ T, H j a = 0) (hi : i ∈ T)
    (hm : ∀ a ∈ T, L.slot i ≤ L.slot a) (hn : #T ≤ 2 * k) : False := by
  classical
  have ht : L.Represents H T 0 := by intro j; simp [he]
  have hr := ht.erase hv hi
  change L.Represents H (T.erase i) (0 ^^^ L.packed i) at hr
  rw [Nat.zero_xor] at hr
  have hT := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
  have hT' := card_erase_of_mem hi
  refine hv.scan_false hq hr ?_ (by omega) ?_ h
  · intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    have hlt := lt_of_le_of_ne (hm a ha) (hv.inj.ne hne.symm)
    change (2 ^ L.slot i * 2 - 1).testBit (L.slot a) = false
    rw [← pow_succ,Nat.testBit_two_pow_sub_one]
    simp [hlt]
  · have hh : L.choose i ∈ L.boundary (L.packed i) :=
      mem_filter.mpr ⟨hv.mem i,(hv.bit _ _).mpr ((hv.unique _ _ (hv.mem i)).mpr rfl)⟩
    have hpos := card_pos.mpr (show (L.boundary (L.packed i)).Nonempty from ⟨_,hh⟩)
    omega

end Layout

end ParitySearch
