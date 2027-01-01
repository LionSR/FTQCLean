/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckRealization
import FTQCLean.ForMathlib.GroupTheory.UniformFibers
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Direct checks from a product of Latin squares

Label the sites by `u` pairs of symbols from a finite abelian
group of order `b`. Each coordinate contributes exactly three
incidences, indexed by the first symbol, the second symbol and
their sum. Each nonidentity one-site syndrome chooses two of
these three labels in every coordinate, recovering the whole site.

This construction gives a pure distance-three family using
`3ub` measured rows on `b^(2u)` sites when `b` is even and `u ≥ 2`.
No restriction to a prime power is needed.
-/

open Finset Function

namespace Symp.Checks.Latin

abbrev Site (u : ℕ) (X : Type*) := Fin u → X × X

abbrev Bank (u : ℕ) := Fin u × Fin 3

abbrev Row (u : ℕ) (X : Type*) := Bank u × X

variable {u : ℕ} {X : Type*} [AddCommGroup X]

/-- The three address functions in a group Latin square. -/
def address (k : Fin 3) (z : X × X) : X := ![z.1, z.2, z.1 + z.2] k

def label (j : Bank u) : Site u X →+ X where
  toFun w := address j.2 (w j.1)
  map_zero' := by
    rcases j with ⟨i, k⟩
    fin_cases k <;> simp [address]
  map_add' x y := by
    rcases j with ⟨i, k⟩
    fin_cases k <;> simp [address]; abel

/-- Nontrivial Pauli types for the three labels. -/
def xx : Fin 3 → F2 := ![1, 0, 1]

def zz : Fin 3 → F2 := ![0, 1, 1]

def color (k t : Fin 3) := triple (xx k) (zz k) t

theorem color_injective : Injective (fun t k => color k t) := by
  change ∀ t v, (fun k => color k t) = (fun k => color k v) → t = v
  decide +kernel

theorem color_nonzero : ∀ t, ∃ k, color k t = 1 := by decide +kernel

/-- Either pair of visible addresses identifies the input symbols. -/
theorem pair_eq {x y : X × X} (t : Fin 3)
    (h : ∀ k, color k t = 1 → address k x = address k y) : x = y := by
  fin_cases t
  · have h₁ : x.1 = y.1 := h 0 (by decide)
    have h₂ : x.1 + x.2 = y.1 + y.2 := h 2 (by decide)
    rw [h₁] at h₂
    exact Prod.ext h₁ (add_left_cancel h₂)
  · have h₁ : x.2 = y.2 := h 1 (by decide)
    have h₂ : x.1 + x.2 = y.1 + y.2 := h 2 (by decide)
    rw [h₁] at h₂
    exact Prod.ext (add_right_cancel h₂) h₁
  exact Prod.ext (h 0 (by decide)) (h 1 (by decide))

variable [DecidableEq X]

/-- Direct measurement matrix. -/
def checks (j : Row u X) : Symp (Site u X) F2 :=
  mk (fun w => if label j.1 w = j.2 then xx j.1.2 else 0)
    (fun w => if label j.1 w = j.2 then zz j.1.2 else 0)

theorem entry (w : Site u X) (t : Fin 3) (j : Row u X) :
    columns checks (w, t) j = if label j.1 w = j.2 then color j.1.2 t else 0 := by
  fin_cases t <;> by_cases he : label j.1 w = j.2 <;>
    simp [columns, triple, checks, color, he]

theorem separate (hu : 0 < u) : Separate (checks (u := u) (X := X)) := by
  let i₀ := (⟨0, hu⟩ : Fin u)
  constructor
  · rintro ⟨w, t⟩ he
    obtain ⟨k, hk⟩ := color_nonzero t
    have hh := congrFun he ((i₀, k), label (i₀, k) w)
    simp [entry, hk] at hh
  rintro ⟨w, t⟩ ⟨v, a⟩ he
  have coord (i : Fin u) (k : Fin 3) (x : X) :
      (if label (i, k) w = x then color k t else 0) =
      (if label (i, k) v = x then color k a else 0) := by
    simpa only [entry] using congrFun he ((i, k), x)
  have ht : t = a := by
    apply color_injective
    funext k
    have h₁ := coord i₀ k (label (i₀, k) w)
    have h₂ := coord i₀ k (label (i₀, k) v)
    by_cases h : label (i₀, k) v = label (i₀, k) w
    · simpa [h] using h₁
    simp only [h, Ne.symm h, ↓reduceIte] at h₁ h₂
    exact h₁.trans h₂
  subst a
  refine Prod.ext (funext fun i => pair_eq t fun k hk => ?_) rfl
  have hh := coord i k (label (i, k) v)
  by_contra h
  change label (i, k) w ≠ label (i, k) v at h
  simp [h, hk] at hh

variable [Fintype X]

theorem site_card (u : ℕ) (X : Type*) [Fintype X] :
    Fintype.card (Site u X) = Fintype.card X ^ (2 * u) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_mul, sq]

theorem bank_card (u : ℕ) : Fintype.card (Bank u) = 3 * u := by
  simp [Bank, Fintype.card_prod, mul_comm]

theorem row_card (u : ℕ) (X : Type*) [Fintype X] :
    Fintype.card (Row u X) = 3 * u * Fintype.card X := by
  rw [Fintype.card_prod, bank_card]

theorem mem (w : Site u X) (j : Row u X) :
    w ∈ support (checks j) ↔ label j.1 w = j.2 := by
  have hh : ∀ k, xx k ≠ 0 ∨ zz k ≠ 0 := by decide +kernel
  by_cases he : label j.1 w = j.2 <;> simp [mem_support, checks, he, hh]

theorem site_load (w : Site u X) :
    #(univ.filter fun j => w ∈ support (checks j)) = 3 * u := by
  simp only [card_filter, mem, Fintype.sum_prod_type]
  simp [mul_comm]

omit [DecidableEq X] [Fintype X] in
theorem address_onto (k : Fin 3) : Surjective (address (X := X) k) := by
  intro z
  fin_cases k
  · exact ⟨(z, 0), rfl⟩
  · exact ⟨(0, z), rfl⟩
  exact ⟨(z, 0), add_zero _⟩

omit [DecidableEq X] [Fintype X] in
theorem label_onto (i : Bank u) : Surjective (label (X := X) i) := by
  intro z
  obtain ⟨y, hy⟩ := address_onto i.2 z
  exact ⟨fun _ => y, hy⟩

/-- Each check has exactly one `b`th of the sites. -/
theorem row_load (j : Row u X) :
    weight (checks j) * Fintype.card X = Fintype.card X ^ (2 * u) := by
  have hh : support (checks j) = univ.filter fun w => label j.1 w = j.2 := by
    ext w
    simp only [mem, mem_filter, mem_univ, true_and]
  rw [weight, hh, AddMonoidHom.fiber_mul_card_of_surjective (label_onto _), site_card]

omit [DecidableEq X] in
/-- The order of the phase group may be as large as
`b^(2u-2)/2` when the divisibility condition holds. -/
theorem pair_sum_dvd {H : Type*} [AddCommGroup H] [Fintype H]
    (hd : 2 * Fintype.card (X × X × H) ∣ Fintype.card (Site u X))
    (φ : Site u X →+ H) (i j : Bank u) (f : X → X → H → F2) :
    ∑ w, f (label i w) (label j w) (φ w) = 0 := by
  exact ((label i).prod ((label j).prod φ)).sum_comp_eq_zero_of_dvd hd
    (fun p => f p.1 p.2.1 p.2.2) (fun _ => by rw [two_nsmul, F2.add_self])

omit [DecidableEq X] [AddCommGroup X] in
theorem pair_dvd {H : Type*} [Fintype H] (hu : 2 ≤ u)
    (hb : 2 ∣ Fintype.card X) (hh : Fintype.card H ∣ Fintype.card X) :
    2 * Fintype.card (X × X × H) ∣ Fintype.card (Site u X) := by
  let b := Fintype.card X
  rw [site_card, Fintype.card_prod, Fintype.card_prod]
  apply dvd_trans _ (pow_dvd_pow b (by omega : 4 ≤ 2 * u))
  change 2 * (b * (b * Fintype.card H)) ∣ b ^ 4
  rw [show b ^ 4 = b * (b * (b * b)) by ring, mul_left_comm 2, mul_left_comm 2]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul hb hh))

omit [DecidableEq X] in
/-- **Pair cancellation, including a clock shift.** Every function
of two addresses and one additive shift has even fibers. Thus
ordering the data interactions by this shift preserves the signs. -/
theorem pair_sum {H : Type*} [AddCommGroup H] [Fintype H] (hu : 2 ≤ u)
    (hb : 2 ∣ Fintype.card X) (hh : Fintype.card H ∣ Fintype.card X)
    (φ : Site u X →+ H) (i j : Bank u) (f : X → X → H → F2) :
    ∑ w, f (label i w) (label j w) (φ w) = 0 := by
  exact pair_sum_dvd (pair_dvd hu hb hh) φ i j f

theorem orthogonal (hu : 2 ≤ u) (hb : 2 ∣ Fintype.card X) (j k : Row u X) :
    form (checks j) (checks k) = 0 := by
  rw [form_eq_add, dotProduct, dotProduct, ← sum_add_distrib]
  exact pair_sum hu hb dvd_rfl (0 : Site u X →+ X) j.1 k.1 fun a b _ =>
    (if a = j.2 then xx j.1.2 else 0) * (if b = k.2 then zz k.1.2 else 0) +
    (if b = k.2 then xx k.1.2 else 0) * (if a = j.2 then zz j.1.2 else 0)

end Symp.Checks.Latin
