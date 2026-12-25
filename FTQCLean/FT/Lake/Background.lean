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

/-! ### A small set with a wide empty margin evolves alone -/

/-- An error-free stretch `[l, h)` stays error-free on `[l + 1, h - 1)`. -/
theorem step_notMem_of_empty {E : Finset ℤ} {l h : ℤ} (hE : ∀ e, l ≤ e → e < h → e ∉ E)
    {e : ℤ} (h1 : l + 1 ≤ e) (h2 : e < h - 1) : e ∉ step E := by
  have hA : ∀ x, l + 1 ≤ x → x ≤ h - 1 → x ∉ anyons E := fun x hx1 hx2 hx => by
    rcases mem_or_sub_one_mem_of_mem_anyons hx with h' | h'
    · exact hE x (by omega) (by omega) h'
    · exact hE _ (by omega) (by omega) h'
  rw [mem_step]
  have he : e ∉ E := hE e (by omega) (by omega)
  have hf : e ∉ flips E := by
    rw [mem_flips]
    rintro (⟨hx, -⟩ | ⟨hx, -⟩)
    · exact hA e (by omega) (by omega) hx
    · exact hA (e + 1) (by omega) (by omega) hx
  tauto

theorem iterate_step_notMem_of_empty {E : Finset ℤ} {l h : ℤ}
    (hE : ∀ e, l ≤ e → e < h → e ∉ E) (t : ℕ) :
    ∀ e, l + t ≤ e → e < h - t → e ∉ step^[t] E := by
  induction t with
  | zero => simpa using hE
  | succ t ih =>
    intro e h1 h2
    rw [Function.iterate_succ_apply']
    exact step_notMem_of_empty ih (by push_cast at h1; omega) (by push_cast at h2; omega)

section Zone

variable {E S : Finset ℤ} {c d l h : ℤ}

/-- The hypotheses of the zone lemma: `S ⊆ [c, d)`, `E` agrees with `S` on `[l, h)`, and both
margins `c - l`, `h - d` are larger than the width `d - c`. -/
structure Zone (E S : Finset ℤ) (c d l h : ℤ) : Prop where
  sub : S ⊆ Ico c d
  le : c ≤ d
  left : d - c < c - l
  right : d - c < h - d
  agree : ∀ e, l ≤ e → e < h → (e ∈ E ↔ e ∈ S)

theorem Zone.anyons_iff (hz : Zone E S c d l h) {x : ℤ} (h1 : l + 1 ≤ x) (h2 : x ≤ h - 1) :
    x ∈ anyons E ↔ x ∈ anyons S := by
  have h3 := hz.agree x (by omega) (by omega)
  have h4 := hz.agree (x - 1) (by omega) (by omega)
  simp only [mem_anyons, ne_eq, decide_eq_decide, h3, h4]

/-- The anyons of `E` are those of `S` or lie outside `(l, h)`. -/
theorem Zone.anyons_cases (hz : Zone E S c d l h) {x : ℤ} (hx : x ∈ anyons E) :
    x ∈ anyons S ∨ x ≤ l ∨ h ≤ x := by
  by_cases h1 : l + 1 ≤ x
  · by_cases h2 : x ≤ h - 1
    · exact Or.inl ((hz.anyons_iff h1 h2).1 hx)
    · right; right; omega
  · right; left; omega

theorem Zone.toE (hz : Zone E S c d l h) {y : ℤ} (hy : y ∈ anyons S) : y ∈ anyons E := by
  have := anyons_subset_Icc hz.sub hy
  have := hz.left
  have := hz.right
  exact (hz.anyons_iff (by omega) (by omega)).2 hy

theorem Zone.moveR (hz : Zone E S c d l h) {x : ℤ} (hx : x ∈ anyons S) :
    MoveR E x ↔ MoveR S x := by
  have hx1 := anyons_subset_Icc hz.sub hx
  have hl := hz.left
  have hr := hz.right
  have hS : S.Nonempty := by
    rcases mem_or_sub_one_mem_of_mem_anyons hx with h' | h'
    · exact ⟨_, h'⟩
    · exact ⟨_, h'⟩
  obtain ⟨a, ha, b, hb, hab, hall⟩ := exists_anyons_lo_hi hS
  have ha1 := anyons_subset_Icc hz.sub ha
  have hb1 := anyons_subset_Icc hz.sub hb
  constructor
  · rintro ⟨y, hy, hxy, hzz⟩
    have hz' : ∀ z ∈ anyons S, z < x → y - x < x - z := fun z hz1 hzx =>
      hzz z (hz.toE hz1) hzx
    rcases hz.anyons_cases hy with hy | hy | hy
    · exact ⟨y, hy, hxy, hz'⟩
    · omega
    · by_cases hxb : x < b
      · refine ⟨b, hb, hxb, fun z hz1 hzx => ?_⟩
        have := hz' z hz1 hzx
        omega
      · have hxa : a < x := by have := (hall x hx).2; omega
        have := hz' a ha hxa
        omega
  · rintro ⟨y, hy, hxy, hzz⟩
    have hy1 := anyons_subset_Icc hz.sub hy
    refine ⟨y, hz.toE hy, hxy, fun z hz1 hzx => ?_⟩
    rcases hz.anyons_cases hz1 with hz1 | hz1 | hz1
    · exact hzz z hz1 hzx
    · omega
    · omega

theorem Zone.moveL (hz : Zone E S c d l h) {x : ℤ} (hx : x ∈ anyons S) :
    MoveL E x ↔ MoveL S x := by
  have hx1 := anyons_subset_Icc hz.sub hx
  have hl := hz.left
  have hr := hz.right
  have hS : S.Nonempty := by
    rcases mem_or_sub_one_mem_of_mem_anyons hx with h' | h'
    · exact ⟨_, h'⟩
    · exact ⟨_, h'⟩
  obtain ⟨a, ha, b, hb, hab, hall⟩ := exists_anyons_lo_hi hS
  have ha1 := anyons_subset_Icc hz.sub ha
  have hb1 := anyons_subset_Icc hz.sub hb
  constructor
  · rintro ⟨z, hzS, hzx, hy⟩
    have hy' : ∀ y ∈ anyons S, x < y → x - z < y - x := fun y hy1 hxy =>
      hy y (hz.toE hy1) hxy
    rcases hz.anyons_cases hzS with hzS | hzS | hzS
    · exact ⟨z, hzS, hzx, hy'⟩
    · by_cases hax : a < x
      · refine ⟨a, ha, hax, fun y hy1 hxy => ?_⟩
        have := hy' y hy1 hxy
        omega
      · have hxb : x < b := by have := (hall x hx).1; omega
        have := hy' b hb hxb
        omega
    · omega
  · rintro ⟨z, hzS, hzx, hy⟩
    have hz1 := anyons_subset_Icc hz.sub hzS
    refine ⟨z, hz.toE hzS, hzx, fun y hy1 hxy => ?_⟩
    rcases hz.anyons_cases hy1 with hy1 | hy1 | hy1
    · exact hy y hy1 hxy
    · omega
    · omega

/-- On `[l + 1, h - 1)` the flips of `E` are those of `S`. -/
theorem Zone.flips_iff (hz : Zone E S c d l h) {e : ℤ} (h1 : l + 1 ≤ e) (h2 : e < h - 1) :
    e ∈ flips E ↔ e ∈ flips S := by
  rw [mem_flips, mem_flips, hz.anyons_iff h1 (by omega), hz.anyons_iff (x := e + 1) (by omega)
    (by omega)]
  constructor
  · rintro (⟨hx, hm⟩ | ⟨hx, hm⟩)
    · exact Or.inl ⟨hx, (hz.moveR hx).1 hm⟩
    · exact Or.inr ⟨hx, (hz.moveL hx).1 hm⟩
  · rintro (⟨hx, hm⟩ | ⟨hx, hm⟩)
    · exact Or.inl ⟨hx, (hz.moveR hx).2 hm⟩
    · exact Or.inr ⟨hx, (hz.moveL hx).2 hm⟩

/-- One step agrees with the isolated step of `S` on `[l + 1, h - 1)`. -/
theorem Zone.step_iff (hz : Zone E S c d l h) {e : ℤ} (h1 : l + 1 ≤ e) (h2 : e < h - 1) :
    e ∈ step E ↔ e ∈ step S := by
  rw [mem_step, mem_step, hz.agree e (by omega) (by omega), hz.flips_iff h1 h2]

theorem Zone.next (hz : Zone E S c d l h) (hw : c + 2 ≤ d) :
    Zone (step E) (step S) (c + 1) (d - 1) (l + 1) (h - 1) where
  sub := step_subset_Ico hz.sub
  le := by omega
  left := by have := hz.left; omega
  right := by have := hz.right; omega
  agree e h1 h2 := hz.step_iff h1 h2

/-- **Zone lemma.** If `E` agrees with `S ⊆ [c, d)` on `[l, h)` and both margins exceed the width
`d - c`, then `E` keeps agreeing with the isolated evolution of `S` on `[l + t, h - t)`: whatever
lies outside, `S` erodes as if alone, and the outside intrudes by at most one site per step. -/
theorem Zone.iterate (hz : Zone E S c d l h) (t : ℕ) :
    ∀ e, l + t ≤ e → e < h - t → (e ∈ step^[t] E ↔ e ∈ step^[t] S) := by
  induction t generalizing E S c d l h with
  | zero => simpa using hz.agree
  | succ t ih =>
    intro e h1 h2
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases hw : c + 2 ≤ d
    · exact ih (hz.next hw) e (by push_cast at h1 ⊢; omega) (by push_cast at h2 ⊢; omega)
    · have h0 : step S = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e' he'
        have := mem_Ico.1 (step_subset_Ico hz.sub he')
        omega
      have hE : ∀ e', l + 1 ≤ e' → e' < h - 1 → e' ∉ step E := fun e' h1' h2' he' => by
        have := (hz.step_iff h1' h2').1 he'
        rw [h0] at this
        exact absurd this (notMem_empty _)
      rw [h0, iterate_step_empty]
      simp only [notMem_empty, iff_false]
      exact iterate_step_notMem_of_empty hE t e (by push_cast at h1; omega)
        (by push_cast at h2; omega)

end Zone

/-! ### Thickening -/

/-- One step creates errors only next to existing ones. -/
theorem exists_near_of_mem_step {E : Finset ℤ} {e : ℤ} (he : e ∈ step E) :
    ∃ e' ∈ E, e - 1 ≤ e' ∧ e' ≤ e + 1 := by
  by_cases h : e ∈ E
  · exact ⟨e, h, by omega, by omega⟩
  · have hf : e ∈ flips E := by
      rw [mem_step] at he
      tauto
    rcases mem_flips.1 hf with ⟨hx, -⟩ | ⟨hx, -⟩
    · rcases mem_or_sub_one_mem_of_mem_anyons hx with h' | h'
      · exact absurd h' h
      · exact ⟨_, h', by omega, by omega⟩
    · rcases mem_or_sub_one_mem_of_mem_anyons hx with h' | h'
      · exact ⟨_, h', by omega, by omega⟩
      · exact ⟨_, h', by omega, by omega⟩

/-- After `t` steps every error is within distance `t` of an initial error. -/
theorem exists_near_of_mem_iterate {E : Finset ℤ} (t : ℕ) {e : ℤ} (he : e ∈ step^[t] E) :
    ∃ e' ∈ E, e - t ≤ e' ∧ e' ≤ e + t := by
  induction t generalizing e with
  | zero => exact ⟨e, by simpa using he, by simp, by simp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at he
    obtain ⟨e₁, he₁, h1, h2⟩ := exists_near_of_mem_step he
    obtain ⟨e', he', h3, h4⟩ := ih he₁
    exact ⟨e', he', by push_cast; omega, by push_cast; omega⟩

/-! ### Islands at several scales -/

section Islands

variable {ι : Type*} {lev : ι → ℕ} {c d : ι → ℤ}

/-- **Sparse island structure.** Island `i` has level `lev i` and box `[c i, d i)` of width at most
`w (lev i)`; the boxes of the other islands of level at least `lev i` keep a distance `M (lev i)`
from it. Lower islands may lie close. -/
structure Islands (lev : ι → ℕ) (c d : ι → ℤ) (w M : ℕ → ℤ) : Prop where
  lt : ∀ i, c i < d i
  width : ∀ i, d i - c i ≤ w (lev i)
  iso : ∀ i j, i ≠ j → lev i ≤ lev j → ∀ e, c j ≤ e → e < d j →
    e < c i - M (lev i) ∨ d i + M (lev i) ≤ e

/-- The schedule: phase `k` lasts `τ k` steps and the boxes of the surviving islands have grown by
`D k` at its start. -/
structure Schedule (w M D : ℕ → ℤ) (τ : ℕ → ℕ) : Prop where
  D_zero : D 0 = 0
  D_succ : ∀ k, D (k + 1) = D k + τ k
  w_nonneg : ∀ k, 0 ≤ w k
  long : ∀ k, w k + 2 * D k ≤ 2 * τ k
  far : ∀ k, w k + 4 * D k < M k
  far' : ∀ k, 2 * D k + 2 * τ k ≤ M k

theorem Schedule.D_nonneg {w M D : ℕ → ℤ} {τ : ℕ → ℕ} (hs : Schedule w M D τ) (k : ℕ) :
    0 ≤ D k := by
  induction k with
  | zero => rw [hs.D_zero]
  | succ k ih => rw [hs.D_succ]; omega

/-- The invariant at the start of phase `k`: every error lies in the box, grown by `D k`, of an
island of level at least `k`. -/
def Covered (lev : ι → ℕ) (c d : ι → ℤ) (D : ℕ → ℤ) (k : ℕ) (E : Finset ℤ) : Prop :=
  ∀ e ∈ E, ∃ j, k ≤ lev j ∧ c j - D k ≤ e ∧ e < d j + D k

/-- **One phase.** During phase `k` every island of level `k` erodes as if alone and disappears,
and the boxes of the higher islands grow by at most `τ k`. -/
theorem Covered.phase {w M D : ℕ → ℤ} {τ : ℕ → ℕ} (hI : Islands lev c d w M)
    (hs : Schedule w M D τ) {k : ℕ} {E : Finset ℤ} (hE : Covered lev c d D k E) :
    Covered lev c d D (k + 1) (step^[τ k] E) := by
  intro e he
  obtain ⟨e', he', h1, h2⟩ := exists_near_of_mem_iterate (τ k) he
  obtain ⟨j, hj, h3, h4⟩ := hE e' he'
  rcases hj.lt_or_eq with hj | hj
  · exact ⟨j, hj, by rw [hs.D_succ]; omega, by rw [hs.D_succ]; omega⟩
  · exfalso
    have hD := hs.D_nonneg k
    have hw := hI.width j
    have hl := hI.lt j
    have hfar := hs.far k
    have hfar' := hs.far' k
    have hlong := hs.long k
    rw [← hj] at hw
    set S := E.filter fun x => c j - D k ≤ x ∧ x < d j + D k
    have hz : Zone E S (c j - D k) (d j + D k) (c j + D k - M k) (d j - D k + M k) := by
      refine ⟨fun x hx => ?_, by omega, by omega, by omega, fun x hx1 hx2 => ?_⟩
      · rw [mem_filter] at hx
        exact mem_Ico.2 hx.2
      · rw [mem_filter]
        constructor
        · intro hx
          refine ⟨hx, ?_⟩
          obtain ⟨i, hi, hi1, hi2⟩ := hE x hx
          by_cases hij : i = j
          · subst hij; exact ⟨hi1, hi2⟩
          · have hi' : lev j ≤ lev i := by omega
            have hli := hI.lt i
            -- the point of the box of `i` nearest to `x`
            set q := max (c i) (min x (d i - 1)) with hq
            have hq1 : c i ≤ q := le_max_left _ _
            have hq2 : q < d i := by
              rw [hq]; apply max_lt hli; exact lt_of_le_of_lt (min_le_right _ _) (by omega)
            have hq3 : x - D k ≤ q ∧ q ≤ x + D k := by
              rw [hq]; constructor
              · exact le_max_of_le_right (le_min (by omega) (by omega))
              · exact max_le (by omega) ((min_le_left _ _).trans (by omega))
            rcases hI.iso j i (Ne.symm hij) hi' q hq1 hq2 with h | h <;>
              · rw [← hj] at h; omega
        · exact fun hx => hx.1
    have hgone : step^[τ k] S = ∅ :=
      iterate_step_eq_empty (c := c j - D k) (d := d j + D k)
        (fun x hx => mem_Ico.2 (mem_filter.1 hx).2) (by omega)
    have := hz.iterate (τ k) e (by omega) (by omega)
    rw [hgone] at this
    exact notMem_empty e (this.1 he)

/-- After the phases `0, …, k - 1` the error set is covered by the grown boxes of the islands of
level at least `k`. -/
theorem Covered.iterate {w M D : ℕ → ℤ} {τ : ℕ → ℕ} (hI : Islands lev c d w M)
    (hs : Schedule w M D τ) {E : Finset ℤ} (hE : Covered lev c d D 0 E) (k : ℕ) :
    Covered lev c d D k (step^[∑ j ∈ range k, τ j] E) := by
  induction k with
  | zero => simpa using hE
  | succ k ih =>
    rw [sum_range_succ, add_comm (∑ j ∈ range k, τ j) (τ k), Function.iterate_add_apply]
    exact ih.phase hI hs

/-- **Multi-scale clearing.** An error set made of islands of levels `≤ K`, with the separations of
`Islands` and a schedule as in `Schedule`, is cleared after `∑_{k ≤ K} τ k` steps. -/
theorem iterate_eq_empty_of_islands {w M D : ℕ → ℤ} {τ : ℕ → ℕ} (hI : Islands lev c d w M)
    (hs : Schedule w M D τ) {K : ℕ} (hK : ∀ i, lev i ≤ K) {E : Finset ℤ}
    (hE : ∀ e ∈ E, ∃ j, c j ≤ e ∧ e < d j) :
    step^[∑ j ∈ range (K + 1), τ j] E = ∅ := by
  have h0 : Covered lev c d D 0 E := fun e he => by
    obtain ⟨j, h1, h2⟩ := hE e he
    exact ⟨j, Nat.zero_le _, by rw [hs.D_zero]; omega, by rw [hs.D_zero]; omega⟩
  rw [eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨j, hj, -, -⟩ := Covered.iterate hI hs h0 (K + 1) e he
  have := hK j
  omega

/-- **Displacement.** At every time `t` during phase `k`, every error lies within `D k + t` of the
box of an island of level at least `k`. -/
theorem covered_during_phase {w M D : ℕ → ℤ} {τ : ℕ → ℕ} (hI : Islands lev c d w M)
    (hs : Schedule w M D τ) {E : Finset ℤ} (hE : Covered lev c d D 0 E) (k t : ℕ) :
    ∀ e ∈ step^[t] (step^[∑ j ∈ range k, τ j] E), ∃ j, k ≤ lev j ∧
      c j - D k - t ≤ e ∧ e < d j + D k + t := by
  intro e he
  obtain ⟨e', he', h1, h2⟩ := exists_near_of_mem_iterate t he
  obtain ⟨j, hj, h3, h4⟩ := Covered.iterate hI hs hE k e' he'
  exact ⟨j, hj, by omega, by omega⟩

theorem Islands.mono {w M M' : ℕ → ℤ} (hI : Islands lev c d w M') (hM : ∀ k, M k ≤ M' k) :
    Islands lev c d w M where
  lt := hI.lt
  width := hI.width
  iso i j hij hl e h1 h2 := by
    have := hM (lev i)
    rcases hI.iso i j hij hl e h1 h2 with h | h
    · left; omega
    · right; omega

/-! ### An explicit schedule: scale ratio `4` -/

/-- The growth of the boxes: `D (k + 1) = 2 D k + 4^k`. -/
def Dsch : ℕ → ℤ
  | 0 => 0
  | k + 1 => 2 * Dsch k + 4 ^ k

/-- Phase `k` lasts `4^k + D k` steps. -/
def τsch (k : ℕ) : ℕ := (4 ^ k + Dsch k).toNat

theorem Dsch_nonneg (k : ℕ) : 0 ≤ Dsch k := by
  induction k with
  | zero => simp [Dsch]
  | succ k ih => simp only [Dsch]; positivity

theorem two_mul_Dsch_le (k : ℕ) : 2 * Dsch k ≤ 4 ^ k := by
  induction k with
  | zero => simp [Dsch]
  | succ k ih => simp only [Dsch, pow_succ]; omega

theorem τsch_eq (k : ℕ) : (τsch k : ℤ) = 4 ^ k + Dsch k := by
  have := Dsch_nonneg k
  unfold τsch
  rw [Int.toNat_of_nonneg (by positivity)]

theorem schedule4 :
    Schedule (fun k => 2 * 4 ^ k) (fun k => 2 * 4 ^ k + 4 * Dsch k + 1) Dsch τsch where
  D_zero := rfl
  D_succ k := by rw [τsch_eq]; simp only [Dsch]; ring
  w_nonneg k := by positivity
  long k := by rw [τsch_eq]; omega
  far k := by omega
  far' k := by rw [τsch_eq]; omega

theorem sum_τsch_le (K : ℕ) : (∑ k ∈ range (K + 1), (τsch k : ℤ)) ≤ 2 * 4 ^ K := by
  induction K with
  | zero => simp [τsch_eq, Dsch]
  | succ K ih =>
    rw [sum_range_succ, τsch_eq]
    have := two_mul_Dsch_le (K + 1)
    rw [pow_succ] at this ⊢
    omega

/-- **Multi-scale clearing, explicit constants.** Islands of level `k` have boxes of width at most
`2 · 4^k`. Each keeps distance `5 · 4^k` from the boxes of all other islands of level at least `k`.
Then an error set covered by the boxes of islands of level at most `K` is cleared after
`2 · 4^K` steps. -/
theorem iterate_eq_empty_of_islands4 (hI : Islands lev c d (fun k => 2 * 4 ^ k)
    (fun k => 5 * 4 ^ k)) {K : ℕ} (hK : ∀ i, lev i ≤ K) {E : Finset ℤ}
    (hE : ∀ e ∈ E, ∃ j, c j ≤ e ∧ e < d j) {t : ℕ} (ht : 2 * 4 ^ K ≤ t) :
    step^[t] E = ∅ := by
  have hI' : Islands lev c d (fun k => 2 * 4 ^ k) (fun k => 2 * 4 ^ k + 4 * Dsch k + 1) :=
    hI.mono fun k => by
      have := two_mul_Dsch_le k
      have : (1 : ℤ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
      omega
  have h0 := iterate_eq_empty_of_islands hI' schedule4 hK hE
  have hT : ∑ j ∈ range (K + 1), τsch j ≤ t := by
    have := sum_τsch_le K
    have ht' : (2 : ℤ) * 4 ^ K ≤ t := by exact_mod_cast ht
    have h2 : ((∑ j ∈ range (K + 1), τsch j : ℕ) : ℤ) ≤ t := by push_cast; omega
    exact_mod_cast h2
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [add_comm, Function.iterate_add_apply, h0, iterate_step_empty]

/-- **Displacement, explicit constants.** Under the hypotheses of `iterate_eq_empty_of_islands4`,
at every time every error lies within distance `2 · 4^K` of the box of some island. -/
theorem near_box_of_islands4 (hI : Islands lev c d (fun k => 2 * 4 ^ k) (fun k => 5 * 4 ^ k))
    {K : ℕ} (hK : ∀ i, lev i ≤ K) {E : Finset ℤ} (hE : ∀ e ∈ E, ∃ j, c j ≤ e ∧ e < d j)
    (t : ℕ) : ∀ e ∈ step^[t] E, ∃ j, c j - 2 * 4 ^ K ≤ e ∧ e < d j + 2 * 4 ^ K := by
  intro e he
  by_cases ht : 2 * 4 ^ K ≤ t
  · rw [iterate_eq_empty_of_islands4 hI hK hE ht] at he
    exact absurd he (notMem_empty e)
  · obtain ⟨e', he', h1, h2⟩ := exists_near_of_mem_iterate t he
    obtain ⟨j, h3, h4⟩ := hE e' he'
    push Not at ht
    have : (t : ℤ) < 2 * 4 ^ K := by exact_mod_cast ht
    exact ⟨j, by omega, by omega⟩

end Islands

end LakeInf
