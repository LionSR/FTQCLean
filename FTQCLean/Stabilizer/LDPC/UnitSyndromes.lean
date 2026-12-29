/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.WeightedChecks

/-!
# Selecting disjoint local errors with unit syndromes

At any degree-two site of full local rank, one can flip a single check by
applying a Pauli letter of the other check. Select one such site per distinct
flipped row. This selects at least a 1/w fraction of the degree-two sites, even
when there is no bound on the other column degrees.
-/

open Finset

namespace CheckWeight

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {w l T : ℕ}

theorem Full.unit [Fintype κ] {g : κ → Symp ι F2} {i : ι} (h : Full g i)
    (hd : degree g i = 2) :
    ∃ (j : κ) (a : Letter), a ≠ 0 ∧ column g i a j = 1 ∧
      ∀ k, k ≠ j → column g i a k = 0 := by
  classical
  obtain ⟨a, _, ha, _, _, hf, _⟩ := h.two_letters
  have he := column_weight_add_frequency g ha i
  have hne := (full_iff g i).1 h a ha
  obtain ⟨j, c, hc⟩ :=
    (eq_zero_or_exists_eq_single_of_hammingNorm_le_one
      (show hammingNorm (column g i a) ≤ 1 by omega)).resolve_left hne
  have h₁ : c = 1 := F2.eq_one_of_ne_zero fun hz => hne (by simp [hc, hz])
  exact ⟨j, a, ha, by simp [hc, h₁], fun k hk => by simp [hc, Pi.single_eq_of_ne hk]⟩

namespace WeightedChecks

/-- A family of local errors with distinct sites and distinct unit syndromes. -/
structure Units (C : WeightedChecks ι w l) where
  J : Finset C.Row
  site : J → ι
  axis : J → Letter
  inj : Function.Injective site
  active : ∀ j, site j ∈ C.active
  nonzero : ∀ j, axis j ≠ 0
  hit : ∀ j, column C.g (site j) (axis j) j.val = 1
  miss : ∀ j k, k ≠ j.val → column C.g (site j) (axis j) k = 0

variable (C : WeightedChecks ι w l)

theorem exists_units (h : ∀ i ∈ C.low T, Full C.g i) :
    ∃ U : C.Units, (C.pairs T).card ≤ w * U.J.card := by
  classical
  have hx (i : C.pairs T) := (h i.val (mem_filter.1 i.property).1).unit
    (mem_filter.1 i.property).2
  choose row a ha hit miss using hx
  let J := univ.image row
  have hj (k : J) : ∃ i, row i = k.val := by
    obtain ⟨i, _, he⟩ := mem_image.1 k.property
    exact ⟨i, he⟩
  choose u hu using hj
  have hi : Function.Injective (fun k => (u k).val) := by
    intro b c he
    exact Subtype.ext ((hu b).symm.trans
      ((congrArg row (Subtype.ext he : u b = u c)).trans (hu c)))
  let U : C.Units :=
    { J := J
      site := fun k => (u k).val
      axis := fun k => a (u k)
      inj := hi
      active := fun k => (mem_filter.1 (mem_filter.1 (u k).property).1).1
      nonzero := fun k => ha (u k)
      hit := fun k => by rw [← hu k]; exact hit _
      miss := fun j k hk => miss _ _ (by rwa [hu]) }
  have hs : C.pairs T ⊆ J.biUnion (fun j => Symp.support (C.g j)) := by
    intro i hi'
    let s : C.pairs T := ⟨i, hi'⟩
    refine mem_biUnion.2 ⟨row s, mem_image_of_mem _ (mem_univ s), ?_⟩
    have he : column C.g i (a s) (row s) ≠ 0 := (hit s).trans_ne one_ne_zero
    exact (letter_ne_iff _ _).1 ((column_ne _ (ha s) _ _).1 he).1
  refine ⟨U, (card_le_card hs).trans (card_biUnion_le.trans ?_)⟩
  calc
    _ ≤ ∑ _j ∈ J, w := sum_le_sum fun j _ => C.weight j
    _ = w * J.card := by rw [sum_const, smul_eq_mul, mul_comm]

namespace Units

variable {C} (U : C.Units)

/-- The set of selected physical sites. -/
def D : Finset ι := univ.image U.site

theorem card_D : U.D.card = U.J.card := by
  rw [D, card_image_of_injective _ U.inj, card_univ, Fintype.card_coe]

theorem subset : U.D ⊆ C.active := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := mem_image.1 hi
  exact U.active j

/-- Error flipping exactly the chosen row. -/
def e (j : U.J) : Symp ι F2 := atSite (U.site j) (U.axis j)

theorem support_e (j : U.J) : Symp.support (U.e j) = {U.site j} :=
  support_atSite (U.nonzero j) _

theorem form_e (j k : U.J) : Symp.form (U.e j) (U.e k) = 0 := by
  by_cases h : j = k
  · simp [h]
  by_contra hn
  have he := ((form_atSite_ne (U.nonzero k) _ _).1 hn).1
  exact he (letter_atSite_of_ne (U.inj.ne (Ne.symm h)) _)

end Units

end WeightedChecks

end CheckWeight
