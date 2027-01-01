/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckTriples
import FTQCLean.Stabilizer.CheckCost.PairLayer.PairTrade

/-!
# A Sidon criterion for two-error correction

New characterization in the binary syndrome representation. Require
unique decomposition of a sum of two columns on distinct sites, even
when the competing pair lies on one site. Each single column is already
the sum of its two siblings, so this excludes all triangles as well.
No commutation hypothesis is needed for this part.
-/

namespace Symp.Checks

variable {ι κ : Type*} {g : κ → Symp ι F2}

/-- Sidon law for sums across two sites. The other summand is
then unique by cancellation and injectivity. -/
def PairUnique (g : κ → Symp ι F2) : Prop :=
  ∀ p q r s, p.1 ≠ q.1 → columns g p + columns g q = columns g r + columns g s →
    p = r ∨ p = s

theorem PairUnique.noTriangle (hu : PairUnique g) : NoTriangle g := by
  rintro p q ⟨k, a⟩ he
  by_contra hn
  have ha : a + 1 + 2 = a := by clear he; fin_cases a <;> rfl
  rw [← ha, ← column_cycle] at he
  have hp := hu p q _ _ hn he
  rw [add_comm] at he
  have hq := hu q p _ _ (Ne.symm hn) he
  exact hn (by rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rfl)

variable [Fintype ι]

theorem PairUnique.pure (hu : PairUnique g) (hs : Separate g) :
    ∀ v ∈ dual (Submodule.span F2 (Set.range g)), weight v < 5 → v = 0 := by
  classical
  intro v hv hw
  rcases lt_or_ge (weight v) 4 with hl | hl
  · exact noTriangle_iff.mp ⟨hs, hu.noTriangle⟩ v hv hl
  obtain ⟨s, hs'⟩ := peel_letter (v := v) (by omega)
  obtain ⟨p, q, r, hn, he⟩ := three_letters (v := v - letter s) (by omega)
  have ht : v = letter p + letter q + (letter r + letter s) := by
    rw [sub_eq_iff_eq_add.mp he, add_assoc]
  rw [mem_dual_iff, ht, map_add, map_add, map_add, readout_letter,
    readout_letter, readout_letter, readout_letter, F2.vec_add_eq_zero_iff] at hv
  rw [ht, F2.vec_add_eq_zero_iff]
  rcases hu p q r s hn hv with rfl | rfl
  · rw [hs.2 (add_left_cancel hv)]
  rw [add_comm (columns g r)] at hv
  rw [hs.2 (add_left_cancel hv), add_comm]

section

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem project (i : ι) (p : ι × Fin 3) :
    restrict ({i} : Set ι) (letter p) = if p.1 = i then letter p else 0 := by
  by_cases h : p.1 = i
  · rw [ite_eq_left h, restrict_eq_self_iff]
    intro j hj
    simp [letter, h, show j ≠ i from hj]
  rw [ite_eq_right h]
  funext k
  rcases k with j | j <;> by_cases hj : j = i <;> simp [hj, letter, Ne.symm h]

omit [Fintype ι] in
private theorem letter_pair [Finite ι] {p q r s : ι × Fin 3} (hn : p.1 ≠ q.1)
    (he : letter p + letter q = letter r + letter s) : p = r ∨ p = s := by
  let := Fintype.ofFinite ι
  have ht := congrArg (restrict ({p.1} : Set ι)) he
  simp only [map_add, project, ↓reduceIte, Ne.symm hn, add_zero] at ht
  by_cases hr : r.1 = p.1 <;> by_cases hs : s.1 = p.1 <;>
    simp only [hr, hs, ↓reduceIte, zero_add, add_zero] at ht
  · rw [← he] at ht
    have hz := add_left_cancel ((add_zero (letter p)).trans ht)
    have := weight_letter q
    simp [← hz] at this
  · exact .inl (letter_injective ht)
  · exact .inr (letter_injective ht)
  have := weight_letter p
  simp [ht] at this

end

/-- Necessary and sufficient check-matrix test for pure distance five. -/
theorem pairUnique_iff :
    Separate g ∧ PairUnique g ↔
      ∀ v ∈ dual (Submodule.span F2 (Set.range g)), weight v < 5 → v = 0 := by
  classical
  refine ⟨fun h => h.2.pure h.1, fun h => ⟨separate_iff.mpr
    (fun v hv hw => h v hv (by omega)), ?_⟩⟩
  intro p q r s hn he
  apply letter_pair hn
  apply sub_eq_zero.mp
  apply h
  · rw [mem_dual_iff, map_sub, map_add, map_add, readout_letter, readout_letter,
      readout_letter, readout_letter, he, sub_self]
  rw [sub_eq_add_neg]
  apply (weight_add_le _ _).trans_lt
  have hp := weight_add_le (letter p) (letter q)
  have hr := weight_add_le (letter r) (letter s)
  simp only [weight_letter] at hp hr
  rw [weight_neg]
  omega

/-- A commuting family meeting the Sidon criterion yields a
qubit stabilizer, including the choice of Pauli phases. -/
theorem PairUnique.code [Fintype κ] (hu : PairUnique g) (hs : Separate g)
    (ho : ∀ j k, form (g j) (g k) = 0) :
    ∃ S : StabCode ι, S.rank ≤ Fintype.card κ ∧ S.DistGE 5 := by
  obtain ⟨S, M, hm, he⟩ := exists_generated ho
  refine ⟨S, hm.rank_le_card, ?_⟩
  rw [StabCode.distGE_iff_symp, hm.hat_eq]
  simp_rw [he]
  intro v hv hw
  rw [hu.pure hs v hv hw]
  exact zero_mem _

end Symp.Checks
