/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.InfRuns

/-!
# Background noise under Lake's rule at infinite message speed: deterministic part

This file starts the probabilistic part of the argument against Lake's Conjecture 2
(arXiv:2506.03266; `docs/research/lake_conjecture2.md`). The decoder is `LakeInf.step`
(`FTQCLean.FT.Lake.InfRuns`): every anyon moves one site towards the nearer of its neighbouring
anyons. Here are the two deterministic facts that the multi-scale argument rests on.

* **Linear erosion** (`LakeInf.step_subset_Ico`, `LakeInf.iterate_step_eq_empty`): an error set
  inside `[c, d)`, evolving alone, lies in `[c + t, d - t)` after `t` steps. So it never leaves
  `[c, d)` and is cleared after `⌈(d - c) / 2⌉` steps. The leftmost anyon has neighbours only on its
  right, and the rightmost only on its left.
* **Locality** (`LakeInf.Separated.step_union`, `LakeInf.Separated.iterate_step_union`): if
  `E₁ ⊆ [c₁, d₁)` and `E₂ ⊆ [c₂, d₂)` are separated by a gap `c₂ - d₁` larger than both widths, then
  `E₁ ∪ E₂` evolves as `E₁` and `E₂` separately, for all times. No anyon prefers a neighbour across
  the gap, and erosion keeps the gap larger than the widths.

## Not done here

The multi-scale (Gács-type) statement for i.i.d. noise is not proved yet. In that statement, small
islands sit inside the neighbourhood of large ones, and locality must be replaced by a displacement
bound. The probability estimate is not proved either.
-/

open Finset

namespace LakeInf

/-- An anyon has an error edge on one of its two sides. -/
theorem mem_or_sub_one_mem_of_mem_anyons {E : Finset ℤ} {x : ℤ} (hx : x ∈ anyons E) :
    x ∈ E ∨ x - 1 ∈ E := by
  rw [mem_anyons] at hx
  by_contra h
  push Not at h
  exact hx (by simp [h.1, h.2])

/-- **Linear erosion.** One step maps an error set inside `[c, d)` into `[c + 1, d - 1)`: the
leftmost anyon has neighbours only on its right and moves right, and the rightmost anyon moves
left. -/
theorem step_subset_Ico {E : Finset ℤ} {c d : ℤ} (hE : E ⊆ Ico c d) :
    step E ⊆ Ico (c + 1) (d - 1) := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · intro e he
    rw [mem_step] at he
    have : e ∉ flips (∅ : Finset ℤ) := by
      rw [mem_flips]
      simp [anyons]
    simp_all
  set a := E.min' hne
  set b := E.max' hne + 1
  have haE : a ∈ E := E.min'_mem hne
  have hbE : b - 1 ∈ E := by simpa [b] using E.max'_mem hne
  have hle : ∀ e ∈ E, a ≤ e ∧ e < b := fun e he =>
    ⟨E.min'_le e he, by have := E.le_max' e he; omega⟩
  have ha1 : a - 1 ∉ E := fun h => by have := (hle _ h).1; omega
  have hb : b ∉ E := fun h => by have := (hle _ h).2; omega
  have haA : a ∈ anyons E := by rw [mem_anyons]; simp [haE, ha1]
  have hbA : b ∈ anyons E := by rw [mem_anyons]; simp [hbE, hb]
  have hab : a < b := (hle a haE).2
  have hA : ∀ x ∈ anyons E, a ≤ x ∧ x ≤ b := by
    intro x hx
    rcases mem_or_sub_one_mem_of_mem_anyons hx with h | h
    · have := hle x h; omega
    · have := hle _ h; omega
  have hac : c ≤ a := (mem_Ico.1 (hE haE)).1
  have hbd : b ≤ d := by have := (mem_Ico.1 (hE hbE)).2; omega
  -- the flipped edges lie in `[a, b)`
  have hF : ∀ e ∈ flips E, a ≤ e ∧ e < b := by
    intro e he
    rcases mem_flips.1 he with ⟨h1, y, hy, hey, -⟩ | ⟨h1, z, hz, hze, -⟩
    · exact ⟨(hA e h1).1, by have := (hA y hy).2; omega⟩
    · exact ⟨by have := (hA z hz).1; omega, by have := (hA _ h1).2; omega⟩
  have haF : a ∈ flips E := by
    rw [mem_flips]
    refine Or.inl ⟨haA, b, hbA, hab, fun z hz hza => ?_⟩
    exact absurd (hA z hz).1 (not_le.2 hza)
  have hbF : b - 1 ∈ flips E := by
    rw [mem_flips]
    refine Or.inr ⟨by simpa using hbA, a, haA, by omega, fun y hy hyb => ?_⟩
    exact absurd (hA y hy).2 (by omega)
  intro e he
  rw [mem_step] at he
  rw [mem_Ico]
  by_cases heE : e ∈ E
  · have hnF := he.1 heE
    have := hle e heE
    have hea : e ≠ a := fun h => hnF (h ▸ haF)
    have heb : e ≠ b - 1 := fun h => hnF (h ▸ hbF)
    omega
  · have heF : e ∈ flips E := by
      by_contra h
      exact heE (he.2 h)
    have := hF e heF
    have hea : e ≠ a := fun h => heE (h ▸ haE)
    have heb : e ≠ b - 1 := fun h => heE (h ▸ hbE)
    omega

/-- After `t` steps an error set inside `[c, d)` lies in `[c + t, d - t)`. -/
theorem iterate_step_subset_Ico {E : Finset ℤ} {c d : ℤ} (hE : E ⊆ Ico c d) (t : ℕ) :
    step^[t] E ⊆ Ico (c + t) (d - t) := by
  induction t with
  | zero => simpa using hE
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine (step_subset_Ico ih).trans ?_
    intro e he
    rw [mem_Ico] at he ⊢
    push_cast
    omega

/-- **An isolated error set inside `[c, d)` is cleared after `⌈(d - c) / 2⌉` steps**, and it never
leaves `[c, d)`. -/
theorem iterate_step_eq_empty {E : Finset ℤ} {c d : ℤ} (hE : E ⊆ Ico c d) {t : ℕ}
    (ht : d - c ≤ 2 * t) : step^[t] E = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro e he
  have := mem_Ico.1 (iterate_step_subset_Ico hE t he)
  omega

/-! ### Locality -/

theorem anyons_subset_Icc {E : Finset ℤ} {c d : ℤ} (hE : E ⊆ Ico c d) {x : ℤ}
    (hx : x ∈ anyons E) : c ≤ x ∧ x ≤ d := by
  rcases mem_or_sub_one_mem_of_mem_anyons hx with h | h
  · have := mem_Ico.1 (hE h); omega
  · have := mem_Ico.1 (hE h); omega

theorem flips_subset_Ico {E : Finset ℤ} {c d : ℤ} (hE : E ⊆ Ico c d) : flips E ⊆ Ico c d := by
  intro e he
  rw [mem_Ico]
  rcases mem_flips.1 he with ⟨h1, y, hy, hey, -⟩ | ⟨h1, z, hz, hze, -⟩
  · have := anyons_subset_Icc hE h1
    have := anyons_subset_Icc hE hy
    omega
  · have := anyons_subset_Icc hE h1
    have := anyons_subset_Icc hE hz
    omega

/-- A nonempty error set has a leftmost anyon `a` and a rightmost anyon `b > a`. -/
theorem exists_anyons_lo_hi {E : Finset ℤ} (hne : E.Nonempty) :
    ∃ a ∈ anyons E, ∃ b ∈ anyons E, a < b ∧ ∀ x ∈ anyons E, a ≤ x ∧ x ≤ b := by
  set a := E.min' hne
  set b := E.max' hne + 1
  have haE : a ∈ E := E.min'_mem hne
  have hbE : b - 1 ∈ E := by simpa [b] using E.max'_mem hne
  have hle : ∀ e ∈ E, a ≤ e ∧ e < b := fun e he =>
    ⟨E.min'_le e he, by have := E.le_max' e he; omega⟩
  have ha1 : a - 1 ∉ E := fun h => by have := (hle _ h).1; omega
  have hb : b ∉ E := fun h => by have := (hle _ h).2; omega
  refine ⟨a, by rw [mem_anyons]; simp [haE, ha1], b, by rw [mem_anyons]; simp [hbE, hb],
    (hle a haE).2, fun x hx => ?_⟩
  rcases mem_or_sub_one_mem_of_mem_anyons hx with h | h
  · have := hle x h; omega
  · have := hle _ h; omega

/-- The anyons of two error sets separated by an error-free edge. -/
theorem anyons_union {E₁ E₂ : Finset ℤ} (hsep : ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, e₁ + 1 < e₂) :
    anyons (E₁ ∪ E₂) = anyons E₁ ∪ anyons E₂ := by
  ext x
  simp only [mem_union, mem_anyons]
  by_cases h : x ∈ E₁ ∨ x - 1 ∈ E₁
  · have h3 : x ∉ E₂ := fun h4 => by
      rcases h with h | h
      · have := hsep _ h _ h4; omega
      · have := hsep _ h _ h4; omega
    have h4 : x - 1 ∉ E₂ := fun h5 => by
      rcases h with h | h
      · have := hsep _ h _ h5; omega
      · have := hsep _ h _ h5; omega
    simp [h3, h4]
  · push Not at h
    simp [h.1, h.2]

section Locality

variable {E₁ E₂ : Finset ℤ} {c₁ d₁ c₂ d₂ : ℤ}

/-- The hypotheses of locality: `E₁ ⊆ [c₁, d₁)`, `E₂ ⊆ [c₂, d₂)`, and the gap `c₂ - d₁` is larger
than both widths. -/
structure Separated (E₁ E₂ : Finset ℤ) (c₁ d₁ c₂ d₂ : ℤ) : Prop where
  sub₁ : E₁ ⊆ Ico c₁ d₁
  sub₂ : E₂ ⊆ Ico c₂ d₂
  le₁ : c₁ ≤ d₁
  gap₁ : d₁ - c₁ < c₂ - d₁
  gap₂ : d₂ - c₂ < c₂ - d₁

theorem Separated.sep (h : Separated E₁ E₂ c₁ d₁ c₂ d₂) :
    ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, e₁ + 1 < e₂ := by
  intro e₁ h₁ e₂ h₂
  have := mem_Ico.1 (h.sub₁ h₁)
  have := mem_Ico.1 (h.sub₂ h₂)
  have := h.gap₁
  omega

theorem Separated.moveR₁ (h : Separated E₁ E₂ c₁ d₁ c₂ d₂) {x : ℤ} (hx : x ∈ anyons E₁) :
    MoveR (E₁ ∪ E₂) x ↔ MoveR E₁ x := by
  have hA := anyons_union h.sep
  have hx1 := anyons_subset_Icc h.sub₁ hx
  have g1 := h.gap₁
  constructor
  · rintro ⟨y, hy, hxy, hz⟩
    rw [hA, mem_union] at hy
    have hz' : ∀ z ∈ anyons E₁, z < x → y - x < x - z := fun z hz1 hzx =>
      hz z (by rw [hA]; exact mem_union_left _ hz1) hzx
    rcases hy with hy | hy
    · exact ⟨y, hy, hxy, hz'⟩
    · have hy2 := anyons_subset_Icc h.sub₂ hy
      obtain ⟨a, ha, b, hb, hab, hall⟩ := exists_anyons_lo_hi
        (show E₁.Nonempty from by
          rcases mem_or_sub_one_mem_of_mem_anyons hx with h' | h'
          · exact ⟨_, h'⟩
          · exact ⟨_, h'⟩)
      have ha1 := anyons_subset_Icc h.sub₁ ha
      have hb1 := anyons_subset_Icc h.sub₁ hb
      by_cases hxb : x < b
      · refine ⟨b, hb, hxb, fun z hz1 hzx => ?_⟩
        have := hz' z hz1 hzx
        omega
      · have hxa : a < x := by have := (hall x hx).2; omega
        have := hz' a ha hxa
        omega
  · rintro ⟨y, hy, hxy, hz⟩
    refine ⟨y, by rw [hA]; exact mem_union_left _ hy, hxy, fun z hz1 hzx => ?_⟩
    rw [hA, mem_union] at hz1
    rcases hz1 with hz1 | hz1
    · exact hz z hz1 hzx
    · have := anyons_subset_Icc h.sub₂ hz1
      omega

theorem Separated.moveL₁ (h : Separated E₁ E₂ c₁ d₁ c₂ d₂) {x : ℤ} (hx : x ∈ anyons E₁) :
    MoveL (E₁ ∪ E₂) x ↔ MoveL E₁ x := by
  have hA := anyons_union h.sep
  have hx1 := anyons_subset_Icc h.sub₁ hx
  have g1 := h.gap₁
  constructor
  · rintro ⟨z, hz, hzx, hy⟩
    rw [hA, mem_union] at hz
    rcases hz with hz | hz
    · exact ⟨z, hz, hzx, fun y hy1 hxy => hy y (by rw [hA]; exact mem_union_left _ hy1) hxy⟩
    · have := anyons_subset_Icc h.sub₂ hz
      omega
  · rintro ⟨z, hz, hzx, hy⟩
    refine ⟨z, by rw [hA]; exact mem_union_left _ hz, hzx, fun y hy1 hxy => ?_⟩
    rw [hA, mem_union] at hy1
    rcases hy1 with hy1 | hy1
    · exact hy y hy1 hxy
    · have := anyons_subset_Icc h.sub₂ hy1
      have := anyons_subset_Icc h.sub₁ hz
      omega

theorem Separated.moveR₂ (h : Separated E₁ E₂ c₁ d₁ c₂ d₂) {x : ℤ} (hx : x ∈ anyons E₂) :
    MoveR (E₁ ∪ E₂) x ↔ MoveR E₂ x := by
  have hA := anyons_union h.sep
  have hx2 := anyons_subset_Icc h.sub₂ hx
  have g1 := h.gap₁
  have g2 := h.gap₂
  constructor
  · rintro ⟨y, hy, hxy, hz⟩
    rw [hA, mem_union] at hy
    rcases hy with hy | hy
    · have := anyons_subset_Icc h.sub₁ hy
      omega
    · exact ⟨y, hy, hxy, fun z hz1 hzx => hz z (by rw [hA]; exact mem_union_right _ hz1) hzx⟩
  · rintro ⟨y, hy, hxy, hz⟩
    refine ⟨y, by rw [hA]; exact mem_union_right _ hy, hxy, fun z hz1 hzx => ?_⟩
    rw [hA, mem_union] at hz1
    rcases hz1 with hz1 | hz1
    · have := anyons_subset_Icc h.sub₁ hz1
      have := anyons_subset_Icc h.sub₂ hy
      omega
    · exact hz z hz1 hzx

theorem Separated.moveL₂ (h : Separated E₁ E₂ c₁ d₁ c₂ d₂) {x : ℤ} (hx : x ∈ anyons E₂) :
    MoveL (E₁ ∪ E₂) x ↔ MoveL E₂ x := by
  have hA := anyons_union h.sep
  have hx2 := anyons_subset_Icc h.sub₂ hx
  have g1 := h.gap₁
  have g2 := h.gap₂
  constructor
  · rintro ⟨z, hz, hzx, hy⟩
    rw [hA, mem_union] at hz
    have hy' : ∀ y ∈ anyons E₂, x < y → x - z < y - x := fun y hy1 hxy =>
      hy y (by rw [hA]; exact mem_union_right _ hy1) hxy
    rcases hz with hz | hz
    · have hz1 := anyons_subset_Icc h.sub₁ hz
      obtain ⟨a, ha, b, hb, hab, hall⟩ := exists_anyons_lo_hi
        (show E₂.Nonempty from by
          rcases mem_or_sub_one_mem_of_mem_anyons hx with h' | h'
          · exact ⟨_, h'⟩
          · exact ⟨_, h'⟩)
      have ha2 := anyons_subset_Icc h.sub₂ ha
      have hb2 := anyons_subset_Icc h.sub₂ hb
      by_cases hax : a < x
      · refine ⟨a, ha, hax, fun y hy1 hxy => ?_⟩
        have := hy' y hy1 hxy
        omega
      · have hxb : x < b := by have := (hall x hx).1; omega
        have := hy' b hb hxb
        omega
    · exact ⟨z, hz, hzx, hy'⟩
  · rintro ⟨z, hz, hzx, hy⟩
    refine ⟨z, by rw [hA]; exact mem_union_right _ hz, hzx, fun y hy1 hxy => ?_⟩
    rw [hA, mem_union] at hy1
    rcases hy1 with hy1 | hy1
    · have := anyons_subset_Icc h.sub₁ hy1
      omega
    · exact hy y hy1 hxy

theorem Separated.flips_union (h : Separated E₁ E₂ c₁ d₁ c₂ d₂) :
    flips (E₁ ∪ E₂) = flips E₁ ∪ flips E₂ := by
  have hA := anyons_union h.sep
  ext e
  rw [mem_union, mem_flips, mem_flips, mem_flips, hA]
  constructor
  · rintro (⟨hx, hm⟩ | ⟨hx, hm⟩)
    · rcases mem_union.1 hx with hx | hx
      · exact Or.inl (Or.inl ⟨hx, (h.moveR₁ hx).1 hm⟩)
      · exact Or.inr (Or.inl ⟨hx, (h.moveR₂ hx).1 hm⟩)
    · rcases mem_union.1 hx with hx | hx
      · exact Or.inl (Or.inr ⟨hx, (h.moveL₁ hx).1 hm⟩)
      · exact Or.inr (Or.inr ⟨hx, (h.moveL₂ hx).1 hm⟩)
  · rintro ((⟨hx, hm⟩ | ⟨hx, hm⟩) | (⟨hx, hm⟩ | ⟨hx, hm⟩))
    · exact Or.inl ⟨mem_union_left _ hx, (h.moveR₁ hx).2 hm⟩
    · exact Or.inr ⟨mem_union_left _ hx, (h.moveL₁ hx).2 hm⟩
    · exact Or.inl ⟨mem_union_right _ hx, (h.moveR₂ hx).2 hm⟩
    · exact Or.inr ⟨mem_union_right _ hx, (h.moveL₂ hx).2 hm⟩

/-- **Locality.** Two error sets in `[c₁, d₁)` and `[c₂, d₂)`, separated by a gap larger than both
widths, evolve independently for one step. -/
theorem Separated.step_union (h : Separated E₁ E₂ c₁ d₁ c₂ d₂) :
    step (E₁ ∪ E₂) = step E₁ ∪ step E₂ := by
  have hF := h.flips_union
  have hF₁ := flips_subset_Ico h.sub₁
  have hF₂ := flips_subset_Ico h.sub₂
  have g1 := h.gap₁
  have g0 := h.le₁
  ext e
  simp only [mem_union, mem_step, hF]
  by_cases he : e < d₁
  · have h2 : e ∉ E₂ := fun h' => by have := mem_Ico.1 (h.sub₂ h'); omega
    have h3 : e ∉ flips E₂ := fun h' => by have := mem_Ico.1 (hF₂ h'); omega
    simp [h2, h3]
  · have h2 : e ∉ E₁ := fun h' => by have := mem_Ico.1 (h.sub₁ h'); omega
    have h3 : e ∉ flips E₁ := fun h' => by have := mem_Ico.1 (hF₁ h'); omega
    simp [h2, h3]

/-- The hypotheses persist: after one step the sets lie in `[c₁ + 1, d₁ - 1)` and
`[c₂ + 1, d₂ - 1)`, whose gap is larger by two and widths smaller by two. -/
theorem Separated.next (h : Separated E₁ E₂ c₁ d₁ c₂ d₂) (hw : c₁ + 2 ≤ d₁) :
    Separated (step E₁) (step E₂) (c₁ + 1) (d₁ - 1) (c₂ + 1) (d₂ - 1) where
  sub₁ := step_subset_Ico h.sub₁
  sub₂ := step_subset_Ico h.sub₂
  le₁ := by omega
  gap₁ := by have := h.gap₁; omega
  gap₂ := by have := h.gap₂; omega

theorem iterate_step_empty (t : ℕ) : step^[t] (∅ : Finset ℤ) = ∅ :=
  iterate_step_eq_empty (c := 0) (d := 0) (by simp) (by omega)

/-- **Locality for all times.** Two separated error sets evolve independently forever. -/
theorem Separated.iterate_step_union (h : Separated E₁ E₂ c₁ d₁ c₂ d₂) (t : ℕ) :
    step^[t] (E₁ ∪ E₂) = step^[t] E₁ ∪ step^[t] E₂ := by
  induction t generalizing E₁ E₂ c₁ d₁ c₂ d₂ with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      h.step_union]
    by_cases hw : c₁ + 2 ≤ d₁
    · exact ih (h.next hw)
    · have h0 : step E₁ = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        have := mem_Ico.1 (step_subset_Ico h.sub₁ he)
        omega
      rw [h0, empty_union, iterate_step_empty, empty_union]

end Locality

end LakeInf
