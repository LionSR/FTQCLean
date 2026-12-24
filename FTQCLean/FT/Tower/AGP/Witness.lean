/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Malignant

/-!
# Malignant sets of locations with rejected ancillas

An extended rectangle uses for each of its at most eight ancillas one of three attempts. If the
attempt `t` is used, the attempts before `t` were rejected, and each of them has a fault in one of
the 50 locations which act on the verifier. This file attaches to every incorrect rectangle a set
of faulty locations from a fixed family (`AGP.fam`) and bounds the enumerator of the family by

`(1 + 50 q + (50 q)²)⁸ (N q² + C(575, 3) q³) + 8 (50 q)³`,

where `N` is the number of malignant pairs. This is the count of the paper, with
`(1 - 50 q)⁻⁸` for the first factor, which there accounts for the ancillas which are discarded
(Section 8.2, equation (46)); the last term is the price for stopping after three attempts.

## Main statements

* `AGP.exists_mem_fam`: every bad fault pattern contains a member of the family.
* `AGP.sum_fam_le`: the enumerator of the family.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 8.2.
-/

open Finset

namespace AGP

open CSSTower

/-- The ancillas of the rectangle. -/
abbrev Sl : Type := Rg × Bool

/-- **The locations of the rectangle with all attempts.** -/
abbrev XL : Type := (Sl × Fin 3 × AL) ⊕ (Sl × Bool × Fin 7) ⊕ Fin 7

instance : DecidableEq Sl := inferInstanceAs (DecidableEq (Rg × Bool))

set_option synthInstance.maxSize 1000 in
instance : DecidableEq XL :=
  inferInstanceAs (DecidableEq ((Sl × Fin 3 × AL) ⊕ (Sl × Bool × Fin 7) ⊕ Fin 7))

/-- The location of the rectangle when the ancilla `s` uses the attempt `τ s`. -/
def up (τ : Sl → Fin 3) : UL → XL
  | .inl (r, (h, .inl x)) => .inl ((r, h), τ (r, h), x)
  | .inl (r, (h, .inr y)) => .inr (.inl ((r, h), y))
  | .inr i => .inr (.inr i)

theorem up_injective (τ : Sl → Fin 3) : Function.Injective (up τ) := by
  rintro (⟨r, h, x | x⟩ | i) (⟨r', h', x' | x'⟩ | i') he <;> simp_all [up]

/-- Is the attempt accepted? -/
def accF (φ : XL → Fault) (s : Sl) (t : Fin 3) : Prop :=
  Exact (vw s.2 (clean s.2 fun x => φ (.inl (s, t, x))) 0) 0

instance (φ : XL → Fault) (s : Sl) (t : Fin 3) : Decidable (accF φ s t) :=
  inferInstanceAs (Decidable (Exact _ _))

/-- The attempt which is used: the first accepted one, or the last one. -/
def pickF (φ : XL → Fault) (s : Sl) : Fin 3 :=
  if accF φ s 0 then 0 else if accF φ s 1 then 1 else 2

/-- The faults in the locations which are used. -/
def useF (φ : XL → Fault) : UL → Fault := fun u => φ (up (pickF φ) u)

/-! ### A rejected attempt has a fault before the end of the verification -/

/-- The locations of an attempt which act on the verifier or before it: all but the rests of the
ancilla. -/
abbrev R50 : Type := {x : AL // ∀ i, x ≠ .inr (2, i)}

theorem card_R50 : Fintype.card R50 = 50 := by decide +kernel

theorem exact_vw_rest (h : Bool) (F : AL → Fault) (hF : ∀ x : R50, F x.val = 0) :
    Exact (vw h (clean h F) 0) 0 := by
  have hr : ∀ i k, look tabC (.inr (2, i)) k / 16 = 0 := by decide +kernel
  have h1 : ∀ (i : Fin 7) (a : Fault), Exact (vw h (clean h (Pi.single (.inr (2, i)) a)) 0) 0 := by
    intro i a
    rw [← cl_eq_zero_iff, (cl_att h h (.inr (2, i)) a).2 rfl]
    simp [comb, hr]
  have hs : F = ∑ i : Fin 7, Pi.single (.inr (2, i)) (F (.inr (2, i))) := by
    funext x
    rw [Finset.sum_apply]
    by_cases hx : ∃ i, x = .inr (2, i)
    · obtain ⟨i, rfl⟩ := hx
      rw [sum_eq_single_of_mem i (mem_univ i) fun j _ hj =>
        Pi.single_eq_of_ne (by simpa using hj.symm) _, Pi.single_eq_same]
    · rw [hF ⟨x, fun i hi => hx ⟨i, hi⟩⟩]
      exact (sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun e => hx ⟨i, e⟩) _).symm
  have h2 : ∀ S : Finset (Fin 7),
      Exact (vw h (clean h (∑ i ∈ S, Pi.single (.inr (2, i)) (F (.inr (2, i))))) 0) 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [sum_empty, clean_zero, vw_zero]; exact exact_zero
    | insert i S hi ih =>
      have := (h1 i (F (.inr (2, i)))).add ih
      rw [← vw_add, ← clean_add, add_zero, add_zero] at this
      rwa [sum_insert hi]
  rw [hs]
  exact h2 univ

theorem exists_fault_of_not_accF {φ : XL → Fault} {s : Sl} {t : Fin 3} (h : ¬accF φ s t) :
    ∃ x : R50, φ (.inl (s, t, x.val)) ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (exact_vw_rest _ _ hn)

/-! ### The family -/

/-- The rejected attempts, each with one location. -/
abbrev Rej : Type := (τ : Sl → Fin 3) × (∀ s, Fin (τ s) → R50)

/-- The faulty locations in the rejected attempts. -/
def rejS (j : Rej) : Finset XL :=
  (univ : Finset (Σ s, Fin (j.1 s))).image fun y =>
    .inl (y.1, ⟨y.2, y.2.isLt.trans (j.1 y.1).isLt⟩, (j.2 y.1 y.2).val)

theorem card_rejS (j : Rej) : #(rejS j) = ∑ s, (j.1 s : ℕ) := by
  rw [rejS, card_image_of_injective]
  · simp
  · rintro ⟨s, t⟩ ⟨s', t'⟩ h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨rfl, h2, -⟩ := h
    rw [Fin.ext h2]

/-- The sets for the family `M` of sets of used locations. -/
def famA (M : Finset (Finset UL)) : Finset ((Sl → Fin 3) × Finset XL) :=
  (univ ×ˢ M : Finset (Rej × Finset UL)).image fun y => (y.1.1, rejS y.1 ∪ y.2.image (up y.1.1))

/-- The sets for an ancilla without accepted attempt: one location in each of the attempts. -/
def famC : Finset ((Sl → Fin 3) × Finset XL) :=
  (univ : Finset (Sl × (Fin 3 → R50))).image fun y =>
    (0, univ.image fun t => .inl (y.1, t, (y.2 t).val))

/-- **The family of malignant sets**, from the family `M` of malignant pairs. -/
def fam (M : Finset (Finset UL)) : Finset ((Sl → Fin 3) × Finset XL) :=
  famA {S ∈ M | #S = 2} ∪ famA (powersetCard 3 univ) ∪ famC

theorem mem_famA {M : Finset (Finset UL)} {y : (Sl → Fin 3) × Finset XL} :
    y ∈ famA M ↔ ∃ j : Rej, ∃ S ∈ M, (j.1, rejS j ∪ S.image (up j.1)) = y := by
  simp only [famA, mem_image, mem_product, mem_univ, true_and, Prod.exists]

theorem mem_famC {y : (Sl → Fin 3) × Finset XL} :
    y ∈ famC ↔ ∃ (s : Sl) (g : Fin 3 → R50),
      (0, univ.image fun t => .inl (s, t, (g t).val)) = y := by
  simp only [famC, mem_image, mem_univ, true_and, Prod.exists]

theorem mem_rejS {j : Rej} {x : XL} (h : x ∈ rejS j) : ∃ (s : Sl) (t : Fin (j.1 s)),
    x = .inl (s, ⟨t, t.isLt.trans (j.1 s).isLt⟩, (j.2 s t).val) := by
  obtain ⟨y, -, rfl⟩ := mem_image.mp h
  exact ⟨_, _, rfl⟩

theorem mem_fam {M : Finset (Finset UL)} {y : (Sl → Fin 3) × Finset XL} :
    y ∈ fam M ↔ y ∈ famA {S ∈ M | #S = 2} ∨ y ∈ famA (powersetCard 3 univ) ∨ y ∈ famC := by
  rw [fam, mem_union, mem_union, or_assoc]

-- the members of the family are not to be computed
attribute [irreducible] rejS famA famC fam

/-- **Every bad fault pattern contains a member of the family.** Here `B` is the property to be
incorrect, and `M` contains the pairs which can make a rectangle incorrect. -/
theorem exists_mem_fam {M : Finset (Finset UL)} {B : (UL → Fault) → Prop}
    (hM : ∀ f, Acc f → B f → #{u | f u ≠ 0} ≤ 2 → ({u | f u ≠ 0} : Finset UL) ∈ M ∧
      #{u | f u ≠ 0} = 2) {φ : XL → Fault} (hB : B (useF φ)) :
    ∃ y ∈ fam M, ∀ x ∈ y.2, φ x ≠ 0 ∧ (y.1 = pickF φ ∨ ∃ s t a, x = .inl (s, t, a)) := by
  by_cases hacc : ∀ s, accF φ s (pickF φ s)
  · -- all ancillas are accepted
    have hrej : ∀ s, ∀ t : Fin (pickF φ s), ∃ x : R50,
        φ (.inl (s, ⟨t, t.isLt.trans (pickF φ s).isLt⟩, x.val)) ≠ 0 := by
      intro s t
      refine exists_fault_of_not_accF fun h => ?_
      obtain ⟨t, ht⟩ := t
      unfold pickF at ht
      split_ifs at ht with h0 h1
      · simp at ht
      · have : t = 0 := by simpa using ht
        subst this
        exact h0 h
      · have : t = 0 ∨ t = 1 := by
          simp only [Fin.val_two] at ht
          omega
        rcases this with rfl | rfl
        · exact h0 h
        · exact h1 h
    choose g hg using hrej
    have hA : Acc (useF φ) := fun r h => hacc (r, h)
    have key : ∀ N : Finset (Finset UL), ∀ S ∈ N, (∀ u ∈ S, useF φ u ≠ 0) →
        ∃ y ∈ famA N, ∀ x ∈ y.2, φ x ≠ 0 ∧ (y.1 = pickF φ ∨ ∃ s t a, x = .inl (s, t, a)) := by
      intro N S hS h
      refine ⟨(pickF φ, rejS ⟨pickF φ, g⟩ ∪ S.image (up (pickF φ))),
        mem_famA.mpr ⟨⟨pickF φ, g⟩, S, hS, rfl⟩, fun x hx => ⟨?_, .inl rfl⟩⟩
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨s, t, rfl⟩ := mem_rejS hx
        exact hg _ _
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        exact h u hu
    by_cases hc : #{u | useF φ u ≠ 0} ≤ 2
    · obtain ⟨h1, h2⟩ := hM _ hA hB hc
      obtain ⟨y, hy, h⟩ := key {S ∈ M | #S = 2} _ (mem_filter.mpr ⟨h1, h2⟩) fun u hu =>
        (mem_filter.mp hu).2
      exact ⟨y, mem_fam.mpr (.inl hy), h⟩
    · obtain ⟨S, hS, hS3⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (not_le.mp hc))
      obtain ⟨y, hy, h⟩ := key (powersetCard 3 univ) S
        (mem_powersetCard.mpr ⟨subset_univ _, hS3⟩) fun u hu => (mem_filter.mp (hS hu)).2
      exact ⟨y, mem_fam.mpr (.inr (.inl hy)), h⟩
  · -- some ancilla has no accepted attempt
    push Not at hacc
    obtain ⟨s, hs⟩ := hacc
    have h3 : ∀ t, ¬accF φ s t := by
      unfold pickF at hs
      split_ifs at hs with h0 h1
      · exact absurd h0 hs
      · exact absurd h1 hs
      · intro t
        fin_cases t
        · exact h0
        · exact h1
        · exact hs
    choose g hg using fun t => exists_fault_of_not_accF (h3 t)
    refine ⟨(0, univ.image fun t => .inl (s, t, (g t).val)), mem_fam.mpr (.inr (.inr
      (mem_famC.mpr ⟨s, g, rfl⟩))), fun x hx => ?_⟩
    obtain ⟨t, -, rfl⟩ := mem_image.mp hx
    exact ⟨hg t, .inr ⟨s, t, _, rfl⟩⟩

/-! ### The enumerator -/

theorem card_famA {j : Rej} {S : Finset UL} :
    #(rejS j ∪ S.image (up j.1)) = ∑ s, (j.1 s : ℕ) + #S := by
  rw [card_union_of_disjoint, card_rejS, card_image_of_injective _ (up_injective _)]
  rw [Finset.disjoint_left]
  rintro x hx hx'
  obtain ⟨s, t, rfl⟩ := mem_rejS hx
  obtain ⟨u, -, hu⟩ := mem_image.mp hx'
  rcases u with ⟨r, h, x | x⟩ | i <;> simp only [up, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq]
    at hu
  obtain ⟨h1, h2, -⟩ := hu
  have := congrArg Fin.val h2
  rw [h1] at this
  exact absurd t.isLt (by rw [← this]; exact lt_irrefl _)

theorem sum_rej (q : ℝ) :
    ∑ j : Rej, q ^ (∑ s, (j.1 s : ℕ)) = (1 + 50 * q + (50 * q) ^ 2) ^ 8 := by
  have h1 : ∀ τ : Sl → Fin 3, ∑ _g : ∀ s, Fin (τ s) → R50, q ^ (∑ s, (τ s : ℕ)) =
      ∏ s, (50 * q) ^ (τ s : ℕ) := by
    intro τ
    rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul, ← prod_pow_eq_pow_sum, Nat.cast_prod,
      ← prod_mul_distrib]
    refine prod_congr rfl fun s _ => ?_
    rw [Fintype.card_fun, card_R50, Fintype.card_fin, mul_pow]
    norm_num
  rw [Fintype.sum_sigma]
  simp only [h1]
  have h2 := prod_univ_sum (fun _ : Sl => (univ : Finset (Fin 3)))
    fun _ t => (50 * q) ^ (t : ℕ)
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    prod_const]
  congr 1

theorem sum_famA_le {M : Finset (Finset UL)} {k : ℕ} (hk : ∀ S ∈ M, #S = k) {q : ℝ} (hq : 0 ≤ q) :
    ∑ y ∈ famA M, q ^ #y.2 ≤ (1 + 50 * q + (50 * q) ^ 2) ^ 8 * (#M * q ^ k) := by
  rw [famA]
  refine (sum_image_le_of_nonneg fun _ _ => pow_nonneg hq _).trans ?_
  rw [← sum_rej, sum_product, sum_mul]
  refine sum_le_sum fun j _ => ?_
  have h : ∀ S ∈ M, q ^ #(rejS j ∪ S.image (up j.1)) = q ^ (∑ s, (j.1 s : ℕ)) * q ^ k :=
    fun S hS => by rw [card_famA, hk S hS, pow_add]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem sum_famC_le {q : ℝ} (hq : 0 ≤ q) : ∑ y ∈ famC, q ^ #y.2 ≤ 8 * (50 * q) ^ 3 := by
  rw [famC]
  refine (sum_image_le_of_nonneg fun _ _ => pow_nonneg hq _).trans ?_
  have h : ∀ y : Sl × (Fin 3 → R50),
      #((univ : Finset (Fin 3)).image fun t => (.inl (y.1, t, (y.2 t).val) : XL)) = 3 := by
    intro y
    rw [card_image_of_injective _ fun t t' h => by
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.2.1]
    rfl
  rw [sum_congr rfl fun y _ => by rw [h y], sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fun, card_R50, nsmul_eq_mul]
  have : Fintype.card Sl = 8 := rfl
  rw [this, Fintype.card_fin]
  exact le_of_eq (by push_cast; ring)

/-- **The enumerator of the family of malignant sets.** -/
theorem sum_fam_le {M : Finset (Finset UL)} {N : ℕ} (hM : #M ≤ N) {q : ℝ} (hq : 0 ≤ q) :
    ∑ y ∈ fam M, q ^ #y.2 ≤ (1 + 50 * q + (50 * q) ^ 2) ^ 8 *
      (N * q ^ 2 + (Nat.choose 575 3 : ℕ) * q ^ 3) + 8 * (50 * q) ^ 3 := by
  have hp : ∀ y : (Sl → Fin 3) × Finset XL, 0 ≤ q ^ #y.2 := fun _ => pow_nonneg hq _
  have h2 := sum_famA_le (M := {S ∈ M | #S = 2}) (k := 2) (fun S hS => (mem_filter.mp hS).2) hq
  have h3 := sum_famA_le (M := powersetCard 3 univ) (k := 3)
    (fun S hS => (mem_powersetCard.mp hS).2) hq
  rw [card_powersetCard, card_univ, card_UL] at h3
  have hN : (#{S ∈ M | #S = 2} : ℝ) ≤ N := by
    exact_mod_cast (card_filter_le _ _).trans hM
  have hE : 0 ≤ (1 + 50 * q + (50 * q) ^ 2) ^ 8 := by positivity
  calc ∑ y ∈ fam M, q ^ #y.2 ≤ ∑ y ∈ famA {S ∈ M | #S = 2}, q ^ #y.2 +
        ∑ y ∈ famA (powersetCard 3 univ), q ^ #y.2 + ∑ y ∈ famC, q ^ #y.2 := by
        rw [fam]
        have hu : ∀ A B : Finset ((Sl → Fin 3) × Finset XL),
            ∑ y ∈ A ∪ B, q ^ #y.2 ≤ ∑ y ∈ A, q ^ #y.2 + ∑ y ∈ B, q ^ #y.2 := fun A B => by
          rw [← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun y _ => hp y)
        exact (hu _ _).trans (add_le_add_left (hu _ _) _)
    _ ≤ _ := by
      have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN (sq_nonneg q)) hE
      linarith [sum_famC_le hq]

end AGP
