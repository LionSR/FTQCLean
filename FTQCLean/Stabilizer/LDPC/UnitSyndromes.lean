/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.WeightedChecks

/-!
# Selecting disjoint local errors with unit syndromes

At each eligible site, choose a direction flipping a single check. Keep one
representative site per distinct flipped row. The discarded directions have
the same syndromes as the kept representatives. This permits both ordinary
quantum shortening and elimination of individual coordinates in a classical
subproblem.
-/

open Finset

namespace CheckWeight

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {g : κ → Symp ι F2}

/-- A family of local errors with distinct sites and distinct unit syndromes. -/
structure Units (g : κ → Symp ι F2) where
  J : Finset κ
  site : J → ι
  axis : J → Letter
  inj : Function.Injective site
  nonzero : ∀ j, axis j ≠ 0
  hit : ∀ j, column g (site j) (axis j) j.val = 1
  miss : ∀ j k, k ≠ j.val → column g (site j) (axis j) k = 0

namespace Units

variable (U : Units g)

/-- The set of selected physical sites. -/
def D : Finset ι := univ.image U.site

theorem card_D : U.D.card = U.J.card := by
  rw [D, card_image_of_injective _ U.inj, card_univ, Fintype.card_coe]

theorem mem_D (j : U.J) : U.site j ∈ U.D := mem_image_of_mem _ (mem_univ _)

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

/-- All selected sites are eligible and each eligible syndrome has a representative. -/
theorem select [Fintype κ] {B : Finset ι} {P : ι → Letter → Prop}
    (h : ∀ i ∈ B, ∃ a ∈ units g i, P i a) :
    ∃ U : Units g, U.D ⊆ B ∧ (∀ j, P (U.site j) (U.axis j)) ∧
      ∀ i ∈ B, ∃ a, a ≠ 0 ∧ P i a ∧ ∃ j, column g i a = syndrome g (U.e j) := by
  classical
  choose a ha hp using fun i : B => h i i.property
  choose row hit miss using fun i => unit_row (ha i)
  let J := univ.image row
  have hj (k : J) : ∃ i, row i = k.val := by
    obtain ⟨i, _, he⟩ := mem_image.1 k.property
    exact ⟨i, he⟩
  choose u hu using hj
  have hi : Function.Injective (fun k => (u k).val) := by
    intro b c he
    exact Subtype.ext ((hu b).symm.trans
      ((congrArg row (Subtype.ext he : u b = u c)).trans (hu c)))
  let U : Units g :=
    { J := J
      site := fun k => (u k).val
      axis := fun k => a (u k)
      inj := hi
      nonzero := fun k => ((mem_units g).1 (ha (u k))).1
      hit := fun k => by rw [← hu k]; exact hit _
      miss := fun j k hk => miss _ _ (by rwa [hu]) }
  refine ⟨U, ?_, fun j => hp (u j), ?_⟩
  · intro i hi'
    obtain ⟨j, _, rfl⟩ := mem_image.1 hi'
    exact (u j).property
  intro i hi'
  let s : B := ⟨i, hi'⟩
  let j : J := ⟨row s, mem_image_of_mem _ (mem_univ s)⟩
  refine ⟨a s, ((mem_units g).1 (ha s)).1, hp s, j, ?_⟩
  funext k
  by_cases hk : k = row s
  · rw [hk]
    exact (hit s).trans (U.hit j).symm
  exact (miss s k hk).trans (U.miss j k hk).symm

/-- A set with representatives in at most t rows of weight w has at most wt sites. -/
theorem covered {B : Finset ι} {w : ℕ} (hw : ∀ j, Symp.weight (g j) ≤ w)
    (h : ∀ i ∈ B, ∃ a, a ≠ 0 ∧ ∃ j, column g i a = syndrome g (U.e j)) :
    B.card ≤ w * U.J.card := by
  classical
  have hs : B ⊆ U.J.biUnion (fun j => Symp.support (g j)) := by
    intro i hi
    obtain ⟨a, ha, j, he⟩ := h i hi
    refine mem_biUnion.2 ⟨j.val, j.property, ?_⟩
    have h₁ : column g i a j.val ≠ 0 :=
      ((congrFun he j.val).trans (U.hit j)).trans_ne one_ne_zero
    exact (letter_ne_iff _ _).1 ((column_ne _ ha _ _).1 h₁).1
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _j ∈ U.J, w := sum_le_sum fun j _ => hw j
    _ = w * U.J.card := by rw [sum_const, smul_eq_mul, mul_comm]

end Units

end CheckWeight
