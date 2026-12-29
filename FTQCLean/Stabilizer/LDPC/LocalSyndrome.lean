/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Weight
import FTQCLean.Binary.F2
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Single-qubit syndrome columns of a binary check array

At a qubit with `d` incident rows, the syndrome of a nonidentity Pauli has weight
`d` minus the multiplicity of its letter in those rows. A letter repeated at least
twice thus gives a short syndrome when `d = 4`. If at most one letter is repeated,
there is a syndrome of weight at most two even at arbitrarily large degree.
-/

open Finset Module Submodule

namespace CheckWeight

abbrev Letter := F2 × F2

variable {ι κ : Type*}

/-- The two binary components of a Pauli at a site. -/
def letter (i : ι) : Symp ι F2 →ₗ[F2] Letter :=
  (LinearMap.proj (Sum.inl i)).prod (LinearMap.proj (Sum.inr i))

theorem letter_ext {v w : Symp ι F2} (h : ∀ i, letter i v = letter i w) : v = w :=
  Symp.ext_xz (funext fun i => congrArg Prod.fst (h i))
    (funext fun i => congrArg Prod.snd (h i))

theorem letter_ne_iff [Fintype ι] (i : ι) (v : Symp ι F2) :
    letter i v ≠ 0 ↔ i ∈ Symp.support v := by
  rw [← not_iff_not, not_not, Symp.notMem_support]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

variable [DecidableEq ι]

/-- An error at a single site. -/
def atSite (i : ι) (a : Letter) : Symp ι F2 :=
  Symp.mk (Pi.single i a.1) (Pi.single i a.2)

@[simp] theorem letter_atSite (i : ι) (a : Letter) : letter i (atSite i a) = a := by
  change ((Pi.single i a.1 : ι → F2) i, (Pi.single i a.2 : ι → F2) i) = a
  simp

theorem letter_atSite_of_ne {i j : ι} (h : i ≠ j) (a : Letter) :
    letter i (atSite j a) = 0 := by
  change ((Pi.single j a.1 : ι → F2) i, (Pi.single j a.2 : ι → F2) i) = 0
  simp [Pi.single_eq_of_ne h]

theorem atSite_add (i : ι) (a b : Letter) : atSite i (a + b) = atSite i a + atSite i b := by
  simp [atSite, Pi.single_add]

theorem sum_atSite [Fintype ι] (v : Symp ι F2) :
    ∑ i, atSite i (letter i v) = v := by
  apply letter_ext
  intro i
  rw [map_sum, sum_eq_single_of_mem i (mem_univ i) (fun j _ hj =>
    letter_atSite_of_ne hj.symm _), letter_atSite]

variable [Fintype ι]

/-- The two-dimensional binary symplectic form vanishes on a nonzero vector's line. -/
theorem form_atSite_ne {a : Letter} (ha : a ≠ 0) (v : Symp ι F2) (i : ι) :
    Symp.form v (atSite i a) ≠ 0 ↔ letter i v ≠ 0 ∧ letter i v ≠ a := by
  have ht : ∀ a b : Letter, a ≠ 0 → (b.2 * a.1 - b.1 * a.2 ≠ 0 ↔ b ≠ 0 ∧ b ≠ a) := by
    decide
  rw [Symp.form_apply, atSite, Symp.x_mk, Symp.z_mk, dotProduct_single, dotProduct_single]
  exact ht a (letter i v) ha

variable (g : κ → Symp ι F2)

/-- Binary symplectic syndrome with one coordinate per row. -/
def syndrome : Symp ι F2 →ₗ[F2] (κ → F2) :=
  LinearMap.pi fun j => Symp.form (g j)

omit [DecidableEq ι] in
@[simp] theorem syndrome_apply (v : Symp ι F2) (j : κ) :
    syndrome g v j = Symp.form (g j) v := rfl

omit [DecidableEq ι] in
theorem syndrome_eq_zero {v : Symp ι F2} :
    syndrome g v = 0 ↔ v ∈ Symp.dual (span F2 (Set.range g)) := by
  rw [Symp.mem_dual_span, Set.forall_mem_range]
  exact funext_iff

/-- Syndrome of a Pauli letter at one site. -/
def column (i : ι) (a : Letter) : κ → F2 := syndrome g (atSite i a)

theorem column_ne {a : Letter} (ha : a ≠ 0) (i : ι) (j : κ) :
    column g i a j ≠ 0 ↔ letter i (g j) ≠ 0 ∧ letter i (g j) ≠ a :=
  form_atSite_ne ha _ _

@[simp] theorem column_zero (i : ι) : column g i 0 = 0 := by
  simp [column, atSite]

/-- A site distinguishes all four local Pauli errors by their syndromes. -/
def Full (i : ι) : Prop := Function.Injective (column g i)

theorem full_iff (i : ι) : Full g i ↔ ∀ a, a ≠ 0 → column g i a ≠ 0 := by
  constructor
  · exact fun h a ha he => ha (h (he.trans (column_zero g i).symm))
  intro h a b hab
  by_contra hn
  have hne : a + b ≠ 0 := by
    have he : ∀ c d : Letter, c + d = 0 → c = d := by decide
    exact fun h' => hn (he _ _ h')
  apply h _ hne
  rw [column, atSite_add, map_add]
  exact F2.vec_add_eq_zero_iff.2 hab

variable [Fintype κ]

/-- Number of rows in a specified subset meeting a qubit. -/
def degreeOn (J : Finset κ) (i : ι) : ℕ := (J.filter fun j => letter i (g j) ≠ 0).card

/-- Check incidence degree. -/
def degree (i : ι) : ℕ := degreeOn g univ i

/-- Multiplicity of a specified letter at a site. -/
def frequency (i : ι) (a : Letter) : ℕ := (univ.filter fun j => letter i (g j) = a).card

omit [DecidableEq ι] [Fintype κ] in
theorem sum_degreeOn_le {w : ℕ} (hw : ∀ j, Symp.weight (g j) ≤ w) (J : Finset κ) :
    ∑ i, degreeOn g J i ≤ w * J.card := by
  classical
  simp only [degreeOn, card_filter, letter_ne_iff]
  rw [sum_comm]
  calc
    _ = ∑ j ∈ J, Symp.weight (g j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [← card_filter, filter_mem_eq_inter, univ_inter, Symp.weight]
    _ ≤ ∑ _j ∈ J, w := sum_le_sum fun j _ => hw j
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

theorem column_weight_add_frequency {a : Letter} (ha : a ≠ 0) (i : ι) :
    hammingNorm (column g i a) + frequency g i a = degree g i := by
  let J := univ.filter fun j => letter i (g j) ≠ 0
  have he : (univ.filter fun j => column g i a j ≠ 0) =
      J.filter fun j => ¬ letter i (g j) = a := by
    ext j
    simp [J, column_ne g ha]
  have hf : (univ.filter fun j => letter i (g j) = a) = J.filter fun j => letter i (g j) = a := by
    ext j
    simp only [mem_filter, mem_univ, true_and, J]
    exact ⟨fun h => ⟨h.symm ▸ ha, h⟩, And.right⟩
  rw [hammingNorm, frequency, he, hf, add_comm, card_filter_add_card_filter_not]
  rfl

omit [DecidableEq ι] [Fintype ι] in
theorem frequency_pos {i : ι} {a : Letter} :
    0 < frequency g i a ↔ ∃ j, letter i (g j) = a := by
  simp [frequency, card_pos, Finset.Nonempty]

/-- The three nonzero binary Pauli labels. -/
def axes : Finset Letter := univ.erase 0

@[simp] theorem mem_axes {a : Letter} : a ∈ axes ↔ a ≠ 0 := by simp [axes]
@[simp] theorem card_axes : axes.card = 3 := by decide

omit [DecidableEq ι] [Fintype ι] in
theorem sum_frequency (i : ι) : ∑ a ∈ axes, frequency g i a = degree g i := by
  unfold frequency degree degreeOn
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_ite_eq, mem_axes]

variable {g} {i : ι}

theorem Full.exists_letter_ne (h : Full g i) {a : Letter} (ha : a ≠ 0) :
    ∃ b, b ≠ 0 ∧ b ≠ a ∧ 0 < frequency g i b := by
  have hh := (full_iff g i).1 h a ha
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hh
  obtain ⟨hb, hba⟩ := (column_ne g ha i j).1 hj
  exact ⟨letter i (g j), hb, hba, (frequency_pos g).2 ⟨j, rfl⟩⟩

theorem Full.two_letters (h : Full g i) :
    ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ 0 < frequency g i a ∧ 0 < frequency g i b := by
  obtain ⟨a, ha, _, hfa⟩ := h.exists_letter_ne (show ((1, 0) : Letter) ≠ 0 by decide)
  obtain ⟨b, hb, hba, hfb⟩ := h.exists_letter_ne ha
  exact ⟨a, b, ha, hb, hba.symm, hfa, hfb⟩

theorem Full.two_le (h : Full g i) : 2 ≤ degree g i := by
  obtain ⟨a, b, ha, _, _, hfa, _⟩ := h.two_letters
  have hw := hammingNorm_pos_iff.2 ((full_iff g i).1 h a ha)
  have := column_weight_add_frequency g ha i
  omega

omit [DecidableEq ι] [Fintype ι] in
theorem exists_repeated (hd : 4 ≤ degree g i) :
    ∃ a, a ≠ 0 ∧ 2 ≤ frequency g i a := by
  by_contra! hn
  have hh : ∑ a ∈ axes, frequency g i a ≤ ∑ _a ∈ axes, 1 :=
    sum_le_sum fun a ha => Nat.le_of_lt_succ (hn _ (mem_axes.1 ha))
  simp only [sum_frequency, sum_const, card_axes, smul_eq_mul, mul_one] at hh
  omega

/-- If only one letter is repeated, its syndrome has weight at most two. -/
theorem column_weight_le_two {a : Letter} (ha : a ≠ 0)
    (h : ∀ b : Letter, b ≠ 0 → b ≠ a → frequency g i b ≤ 1) :
    hammingNorm (column g i a) ≤ 2 := by
  have hh : ∑ b ∈ axes.erase a, frequency g i b ≤ ∑ _b ∈ axes.erase a, 1 := by
    refine sum_le_sum fun b hb => ?_
    exact h b (mem_axes.1 (mem_erase.1 hb).2) (mem_erase.1 hb).1
  have he := sum_erase_add _ (frequency g i) (mem_axes.2 ha)
  rw [sum_frequency] at he
  rw [sum_const, card_erase_of_mem (mem_axes.2 ha), card_axes, smul_eq_mul, mul_one] at hh
  have := column_weight_add_frequency g ha i
  omega

end CheckWeight
