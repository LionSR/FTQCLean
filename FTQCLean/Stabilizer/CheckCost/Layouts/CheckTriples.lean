/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckColumns

/-!
# Single-error correction with double-error detection

The binary syndrome test for detecting every double without
mistaking it for a correctable single. A pure distance-four
check matrix is exactly a partial spread with no dependence
among letters on three distinct lines. The test also applies
to the noncommuting restriction of a degenerate code.
-/

open Finset

namespace Symp.Checks

variable {ι κ : Type*} {g : κ → Symp ι F2}

/-- No pair of letters on different sites reads like a single letter. -/
def NoTriangle (g : κ → Symp ι F2) : Prop :=
  ∀ p q r, columns g p + columns g q = columns g r → p.1 = q.1

variable [Fintype ι]

omit [Fintype ι] in
theorem letter_sum_ne [Finite ι] [DecidableEq ι] {i j : ι} (h : i ≠ j) (a b : Fin 3)
    (p : ι × Fin 3) : letter (i, a) + letter (j, b) - letter p ≠ 0 := by
  let := Fintype.ofFinite ι
  intro hh
  have hx := support_add_subset (letter p) (-letter (j, b))
  have hy := support_add_subset (letter p) (-letter (i, a))
  rw [← sub_eq_add_neg] at hx hy
  nth_rw 1 [← sub_eq_zero.mp hh] at hx hy
  rw [add_sub_cancel_right] at hx
  rw [add_sub_cancel_left] at hy
  have hi : i = p.1 := by simpa [h] using hx
  have hj : j = p.1 := by simpa [Ne.symm h] using hy
  exact h (hi.trans hj.symm)

section

variable [DecidableEq ι] {v : Symp ι F2}

theorem peel_letter (hv : 0 < weight v) :
    ∃ p, weight (v - letter p) + 1 = weight v := by
  obtain ⟨i, hi⟩ := card_pos.mp hv
  let u := Symp.restrict ({i} : Set ι) v
  have hs : u.support ⊆ {i} := by
    intro j hj
    by_contra hn
    simp [u, mem_support, show j ≠ i by simpa using hn] at hj
  have he : (v - u).support = v.support.erase i := by
    ext j
    by_cases hj : j = i <;> simp [u, mem_support, hj]
  have hn : u ≠ 0 := by
    intro h
    have : i ∈ u.support := by simpa [u, mem_support] using hi
    simp [h] at this
  obtain ⟨p, hp⟩ := (eq_zero_or_letter (v := u) (card_le_card hs |>.trans
    (card_singleton _).le)).resolve_left hn
  refine ⟨p, ?_⟩
  rw [← hp, weight, he, card_erase_add_one hi, weight]

theorem pair_letter {p q : ι × Fin 3} (h : weight (letter p + letter q) = 2) : p.1 ≠ q.1 := by
  intro he
  have h' := support_add_subset (letter p) (letter q)
  rw [support_letter, support_letter, he, union_self] at h'
  have hm := card_le_card h'
  rw [← weight, h, card_singleton] at hm
  omega

theorem two_letters (hv : weight v = 2) :
    ∃ p q, p.1 ≠ q.1 ∧ v = letter p + letter q := by
  obtain ⟨p, hp⟩ := peel_letter (v := v) (by omega)
  obtain ⟨q, hq⟩ := (eq_zero_or_letter (v := v - letter p) (by omega)).resolve_left
    fun h => by rw [h, weight_zero] at hp; omega
  have he := (sub_eq_iff_eq_add'.mp hq)
  exact ⟨p, q, pair_letter (he ▸ hv), he⟩

theorem three_letters (hv : weight v = 3) :
    ∃ p q r, p.1 ≠ q.1 ∧ v = letter p + letter q + letter r := by
  obtain ⟨r, hr⟩ := peel_letter (v := v) (by omega)
  obtain ⟨p, q, hp, hq⟩ := two_letters (v := v - letter r) (by omega)
  exact ⟨p, q, r, hp, sub_eq_iff_eq_add.mp hq⟩

end

/-- Necessary and sufficient syndrome test with an explicit
condition for single versus double collisions. -/
theorem noTriangle_iff :
    Separate g ∧ NoTriangle g ↔
      ∀ v ∈ dual (Submodule.span F2 (Set.range g)), weight v < 4 → v = 0 := by
  classical
  constructor
  · rintro ⟨hs, ht⟩ v hv hw
    rcases lt_or_ge (weight v) 3 with hl | hl
    · exact separate_iff.mp hs v hv hl
    obtain ⟨p, q, r, hn, rfl⟩ := three_letters (v := v) (by omega)
    rw [mem_dual_iff, map_add, map_add, readout_letter, readout_letter,
      readout_letter, F2.vec_add_eq_zero_iff] at hv
    exact (hn (ht _ _ _ hv)).elim
  intro h
  refine ⟨separate_iff.mpr fun v hv hw => h v hv (by omega), ?_⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ r he
  by_contra hn
  change i ≠ j at hn
  apply letter_sum_ne hn a b r
  apply h
  · rw [mem_dual_iff, map_sub, map_add, readout_letter, readout_letter,
      readout_letter, he, sub_self]
  rw [sub_eq_add_neg]
  refine (weight_add_le _ _).trans_lt ?_
  rw [weight_neg, weight_letter]
  have := weight_add_le (letter (i, a)) (letter (j, b))
  rw [weight_letter, weight_letter] at this
  omega

end Symp.Checks
