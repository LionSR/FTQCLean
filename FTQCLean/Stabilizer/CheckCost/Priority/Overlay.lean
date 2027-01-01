/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Priority.Region
import FTQCLean.Stabilizer.CheckCost.DistanceFour.TaggedTriples

/-!
# Sharing check rows across two levels of protection

A new overlay construction. Keep the two tag rows of a tagged
distance-three matrix, and overlay its remaining rows with a pure
matrix on the designated region. The cost is two plus the
*maximum* of the two row counts.

The tags force any invisible error to have zero or at least two
sites outside the region. In the latter case, a two-site error
would be entirely outside, where the separating columns suffice.
-/

open Function Finset

namespace Symp.Checks.Overlay

variable {ι κ α β : Type*} {r t : ℕ} {g : α → Symp ι F2} {x y : κ → β → F2}

open Classical in
/-- Assign rows to a larger bank, filling unused positions with zero. -/
noncomputable def place (e : α ↪ Fin r) (g : α → Symp ι F2) (i : Fin r) :=
  if h : ∃ a, e a = i then g h.choose else 0

theorem placed (e : α ↪ Fin r) (g : α → Symp ι F2) (a : α) :
    place e g (e a) = g a := by
  unfold place
  split
  · rename_i h
    exact congrArg g (e.injective h.choose_spec)
  · exact False.elim (by rename_i h; exact h ⟨a, rfl⟩)

/-- The two extra rows see only the ordinary sites. -/
noncomputable def rows (e : α ↪ Fin r) (f : β ↪ Fin r) (g : α → Symp ι F2)
    (x y : κ → β → F2) : Bool ⊕ Fin r → Symp (ι ⊕ κ) F2 :=
  Sum.elim (fun b => sumElim 0 (tagged x y (.inl b)))
    (fun i => sumElim (place e g i) (place f (fun j => tagged x y (.inr j)) i))

variable [Fintype ι] [Fintype κ] {e : α ↪ Fin r} {f : β ↪ Fin r}

theorem commute (hg : ∀ j k, form (g j) (g k) = 0)
    (hh : ∀ j k, form (tagged x y j) (tagged x y k) = 0) (e : α ↪ Fin r) (f : β ↪ Fin r) :
    ∀ i j, form (rows e f g x y i) (rows e f g x y j) = 0 := by
  rintro (i | i) (j | j) <;>
    simp only [rows, Sum.elim_inl, Sum.elim_inr, form_sumElim, place] <;>
    (try split_ifs) <;> simp [hg, hh]


private theorem no_single {v : Symp κ F2} (hw : weight v ≤ 1)
    (ht : ∀ b, form (tagged x y (.inl b)) v = 0) : v = 0 := by
  classical
  rcases eq_zero_or_letter hw with h | ⟨p, rfl⟩
  · exact h
  exfalso
  apply Tagged.tag_ne p.2
  rw [← Tagged.tag_proj x y p, ← readout_letter]
  exact funext ht

theorem zero (ht : 0 < t)
    (h₁ : ∀ v ∈ dual (Submodule.span F2 (Set.range g)), weight v ≤ 2 * t → v = 0)
    (h₂ : Separate (tagged x y)) (v : Symp (ι ⊕ κ) F2)
    (hd : v ∈ dual (Submodule.span F2 (Set.range (rows e f g x y))))
    (hw : weight v ≤ 2 ∨ weight v ≤ 2 * t ∧ weight (snd v) ≤ 1) : v = 0 := by
  rw [mem_dual_span, Set.forall_mem_range] at hd
  have he := weight_sumElim (fst v) (snd v)
  rw [sumElim_fst_snd] at he
  have hh (i) : form (place e g i) (fst v) +
      form (place f (fun j => tagged x y (.inr j)) i) (snd v) = 0 := by
    have h := hd (.inr i)
    rw [StabCode.form_eq] at h
    simpa only [rows, Sum.elim_inr, fst_sumElim, snd_sumElim] using h
  have hb (b) : form (tagged x y (.inl b)) (snd v) = 0 := by
    have h := hd (.inl b)
    rw [StabCode.form_eq] at h
    simpa [rows] using h
  have hv : snd v = 0 := by
    by_cases h : weight (snd v) ≤ 1
    · exact no_single h hb
    have ha : fst v = 0 := weight_eq_zero.mp (by omega)
    refine separate_iff.mp h₂ _ ?_ (by omega)
    rw [mem_dual_span, Set.forall_mem_range]
    rintro (b | i)
    · exact hb b
    simpa [ha, placed] using hh (f i)
  have hu : fst v = 0 := by
    refine h₁ _ ?_ (by omega)
    rw [mem_dual_span, Set.forall_mem_range]
    intro i
    simpa [hv, placed] using hh (e i)
  rw [← sumElim_fst_snd v, hv, hu]
  exact weight_eq_zero.mp (by simp [weight_sumElim])

variable [DecidableEq ι] [DecidableEq κ]

theorem priority [Fintype α] [Fintype β] (ht : 0 < t)
    (h₁ : ∀ v ∈ dual (Submodule.span F2 (Set.range g)), weight v ≤ 2 * t → v = 0)
    (h₂ : Separate (tagged x y)) (hg : ∀ j k, form (g j) (g k) = 0)
    (hh : ∀ j k, form (tagged x y j) (tagged x y k) = 0) :
    ∃ S : StabCode (ι ⊕ κ),
      S.rank ≤ 2 + max (Fintype.card α) (Fintype.card β) ∧
      S.Prioritizes (univ.map Embedding.inl) t := by
  let r := max (Fintype.card α) (Fintype.card β)
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := α) (β := Fin r)
    (by rw [Fintype.card_fin]; exact le_max_left _ _)
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α := β) (β := Fin r)
    (by rw [Fintype.card_fin]; exact le_max_right _ _)
  obtain ⟨S, M, hm, he⟩ := exists_generated (commute hg hh e f)
  refine ⟨S, by simpa [r] using hm.rank_le_card, ?_⟩
  intro v hd hw
  rw [hm.hat_eq] at hd
  simp_rw [he] at hd
  suffices v = 0 by rw [this]; exact zero_mem _
  apply zero ht h₁ h₂ v hd
  refine hw.imp_right fun h => ⟨h.1, le_trans ?_ h.2⟩
  rw [weight, ← card_map (f := (Embedding.inr : κ ↪ ι ⊕ κ))]
  apply card_le_card
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
  exact mem_sdiff.mpr ⟨by simpa [snd] using hj, by simp⟩

end Symp.Checks.Overlay
