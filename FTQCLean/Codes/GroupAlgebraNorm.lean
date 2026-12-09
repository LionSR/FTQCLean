/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Solving `(1 + g) c' = u` in the group algebra `F₂[G]`

arXiv:2610.10731, Lemma `lem:solve`. Let `G` be a finite group, `g ∈ G` of order `m`, and
`N_g = ∑_{k < m} g^k` in `F₂[G]`. For `u ∈ F₂[G]` the equation `(1 + g) c' = u` has a solution if
and only if `N_g u = 0` (`exists_one_add_single_mul_eq_iff`).

The proof is constructive. Writing every `x ∈ G` as `x = g^{-k} r` with `r` a chosen representative
of the orbit `⟨g⟩ x` and `0 ≤ k < m` (`orbitIndex`), the coefficient of a solution at `x` is
`∑_{j < k} u(g^{-j} r)`; the condition `N_g u = 0` is exactly what makes this consistent around
each orbit. The solutions form a coset of `N_g F₂[G]` (`one_add_single_mul_eq_iff_exists`), since
the kernel of multiplication by `1 + g` is `N_g F₂[G]` (`one_add_single_mul_eq_zero_iff`).
-/

open Finset

namespace GroupAlgebraNorm

variable {G : Type*} [Group G] [Finite G]

/-! ### Orbit representatives and indices for left multiplication by `h` -/

section Orbit

variable (h : G)

/-- A chosen representative of the orbit of `x` under left multiplication by `⟨h⟩`. -/
noncomputable def orbitRep (x : G) : G :=
  (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers h) G) x).out

omit [Finite G] in
theorem orbitRep_mul (x : G) : orbitRep h (h * x) = orbitRep h x := by
  unfold orbitRep
  congr 1
  apply Quotient.sound
  exact MulAction.orbitRel_apply.2 ⟨⟨h, Subgroup.mem_zpowers h⟩, rfl⟩

theorem exists_pow_mul_orbitRep (x : G) :
    ∃ k, k < orderOf h ∧ h ^ k * orbitRep h x = x := by
  have hx : orbitRep h x ∈ MulAction.orbit (Subgroup.zpowers h) x := by
    rw [← MulAction.orbitRel_apply]
    exact Quotient.mk_out (s := MulAction.orbitRel (Subgroup.zpowers h) G) x
  obtain ⟨⟨y, hy⟩, hyx⟩ := hx
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  have hpos : 0 < orderOf h := orderOf_pos h
  refine ⟨((-z) % (orderOf h : ℤ)).toNat, ?_, ?_⟩
  · have h1 := Int.emod_lt_of_pos (-z) (by exact_mod_cast hpos : (0 : ℤ) < orderOf h)
    have h2 := Int.emod_nonneg (-z) (by exact_mod_cast hpos.ne' : (orderOf h : ℤ) ≠ 0)
    omega
  · have h2 := Int.emod_nonneg (-z) (b := (orderOf h : ℤ)) (by exact_mod_cast hpos.ne')
    have : h ^ ((-z) % (orderOf h : ℤ)).toNat = h ^ (-z) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h2, zpow_mod_orderOf]
    rw [this, ← hyx]
    change h ^ (-z) * (h ^ z * x) = x
    rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]

/-- The index `k < m` with `h^k * orbitRep h x = x`. -/
noncomputable def orbitIndex (x : G) : ℕ := by
  classical exact Nat.find (exists_pow_mul_orbitRep h x)

theorem orbitIndex_lt (x : G) : orbitIndex h x < orderOf h := by
  classical
  unfold orbitIndex
  exact (Nat.find_spec (exists_pow_mul_orbitRep h x)).1

theorem pow_orbitIndex_mul (x : G) : h ^ orbitIndex h x * orbitRep h x = x := by
  classical
  unfold orbitIndex
  exact (Nat.find_spec (exists_pow_mul_orbitRep h x)).2

/-- The index is unique below the order of `h`. -/
theorem orbitIndex_eq {x : G} {k : ℕ} (hk : k < orderOf h) (hx : h ^ k * orbitRep h x = x) :
    orbitIndex h x = k := by
  have h1 : h ^ orbitIndex h x * orbitRep h x = h ^ k * orbitRep h x :=
    (pow_orbitIndex_mul h x).trans hx.symm
  have h2 : h ^ orbitIndex h x = h ^ k := mul_right_cancel h1
  rw [pow_inj_mod, Nat.mod_eq_of_lt (orbitIndex_lt h x), Nat.mod_eq_of_lt hk] at h2
  exact h2

/-- Moving one step along the orbit raises the index by one, or wraps it to `0`. -/
theorem orbitIndex_mul (x : G) :
    (orbitIndex h x + 1 < orderOf h → orbitIndex h (h * x) = orbitIndex h x + 1) ∧
      (orbitIndex h x + 1 = orderOf h → orbitIndex h (h * x) = 0) := by
  constructor
  · intro hlt
    refine orbitIndex_eq h hlt ?_
    rw [orbitRep_mul, pow_succ', mul_assoc, pow_orbitIndex_mul]
  · intro heq
    refine orbitIndex_eq h (orderOf_pos h) ?_
    rw [orbitRep_mul, pow_zero, one_mul]
    have := pow_orbitIndex_mul h x
    calc orbitRep h x = h ^ (orbitIndex h x + 1) * orbitRep h x := by
            rw [heq, pow_orderOf_eq_one, one_mul]
      _ = h * x := by rw [pow_succ', mul_assoc, this]

end Orbit

/-! ### The equation `(1 + g) c' = u` -/

/-- The norm element `N_g = ∑_{k < m} g^k` of `F₂[G]` (arXiv:2610.10731, Lemma `lem:solve`). -/
noncomputable def normElt (g : G) : MonoidAlgebra F2 G :=
  ∑ k ∈ range (orderOf g), MonoidAlgebra.single (g ^ k) 1

omit [Finite G] in
theorem coeff_one_add_single_mul (g : G) (c : MonoidAlgebra F2 G) (x : G) :
    ((1 + MonoidAlgebra.single g 1) * c).coeff x = c.coeff x + c.coeff (g⁻¹ * x) := by
  rw [add_mul, one_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.coeff_single_mul_apply, one_mul]

omit [Finite G] in
theorem coeff_normElt_mul (g : G) (u : MonoidAlgebra F2 G) (x : G) :
    (normElt g * u).coeff x = ∑ k ∈ range (orderOf g), u.coeff (g⁻¹ ^ k * x) := by
  rw [normElt, Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_pow]

omit [Finite G] in
private theorem add_self_monoidAlgebra (y : MonoidAlgebra F2 G) : y + y = 0 := by
  apply MonoidAlgebra.coeff_injective
  ext z
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero _

/-- `g N_g = N_g`. -/
theorem single_mul_normElt (g : G) : MonoidAlgebra.single g 1 * normElt g = normElt g := by
  rw [normElt, Finset.mul_sum]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul, ← pow_succ']
  obtain ⟨n, hn⟩ : ∃ n, orderOf g = n + 1 := ⟨orderOf g - 1, by have := orderOf_pos g; omega⟩
  rw [hn, Finset.sum_range_succ, Finset.sum_range_succ' (fun k => MonoidAlgebra.single (g ^ k) 1),
    ← hn, pow_orderOf_eq_one, pow_zero]

/-- `(1 + g) N_g = 0`. -/
theorem one_add_single_mul_normElt (g : G) :
    (1 + MonoidAlgebra.single g 1) * normElt g = 0 := by
  rw [add_mul, one_mul, single_mul_normElt, add_self_monoidAlgebra]

/-- **Solvability of `(1 + g) c' = u`** (arXiv:2610.10731, Lemma `lem:solve`): for `g` of order
`m` and `N_g = ∑_{k < m} g^k`, the equation `(1 + g) c' = u` has a solution in `F₂[G]` if and only
if `N_g u = 0`. -/
theorem exists_one_add_single_mul_eq_iff (g : G) (u : MonoidAlgebra F2 G) :
    (∃ c : MonoidAlgebra F2 G, (1 + MonoidAlgebra.single g 1) * c = u) ↔ normElt g * u = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    have hcomm : normElt g * ((1 + MonoidAlgebra.single g 1) * c) =
        ((1 + MonoidAlgebra.single g 1) * normElt g) * c := by
      rw [← mul_assoc]
      congr 1
      rw [normElt, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_mul, mul_add, one_mul, mul_one, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, ← pow_succ, ← pow_succ', one_mul]
    rw [hcomm, one_add_single_mul_normElt, zero_mul]
  · intro hN
    set h := g⁻¹ with hh
    have hord : orderOf h = orderOf g := orderOf_inv g
    -- the sum of `u` around each orbit vanishes
    have horbit : ∀ r : G, ∑ j ∈ range (orderOf h), u.coeff (h ^ j * r) = 0 := by
      intro r
      have := congrArg (fun y => y.coeff r) hN
      simp only [coeff_normElt_mul, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply] at this
      rw [hord]
      exact this
    let f : G → F2 := fun x =>
      ∑ j ∈ range (orbitIndex h x), u.coeff (h ^ j * orbitRep h x)
    refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f), ?_⟩
    apply MonoidAlgebra.coeff_injective
    ext x
    rw [coeff_one_add_single_mul, MonoidAlgebra.coeff_ofCoeff]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [← hh]
    obtain ⟨hlt, heq⟩ := orbitIndex_mul h x
    have hx := pow_orbitIndex_mul h x
    have hrep := orbitRep_mul h x
    by_cases hk : orbitIndex h x + 1 < orderOf h
    · simp only [f, hlt hk, hrep, Finset.sum_range_succ, hx]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · have hk' : orbitIndex h x + 1 = orderOf h := by
        have := orbitIndex_lt h x; omega
      have hsum := horbit (orbitRep h x)
      rw [← hk', Finset.sum_range_succ, hx] at hsum
      simp only [f, heq hk', Finset.range_zero, Finset.sum_empty, add_zero]
      exact (eq_neg_of_add_eq_zero_left hsum).trans (CharTwo.neg_eq _)

/-! ### The solutions form a coset of `N_g F₂[G]` -/

section Coset

variable (h : G)

omit [Finite G] in
theorem orbitRep_pow_mul (k : ℕ) (x : G) : orbitRep h (h ^ k * x) = orbitRep h x := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih => rw [pow_succ', mul_assoc, orbitRep_mul, ih]

theorem orbitIndex_pow_mul (k : ℕ) (x : G) :
    orbitIndex h (h ^ k * x) = (orbitIndex h x + k) % orderOf h := by
  refine orbitIndex_eq h (Nat.mod_lt _ (orderOf_pos h)) ?_
  rw [orbitRep_pow_mul, pow_mod_orderOf, add_comm, pow_add, mul_assoc, pow_orbitIndex_mul]

/-- Exactly one point of each `⟨h⟩`-orbit has orbit index `0`: along `h^k x`, `k < m`, the index
vanishes at a single `k`. -/
theorem orbitIndex_pow_mul_eq_zero_iff (x : G) {k : ℕ} (hk : k < orderOf h) :
    orbitIndex h (h ^ k * x) = 0 ↔
      k = if orbitIndex h x = 0 then 0 else orderOf h - orbitIndex h x := by
  have hi := orbitIndex_lt h x
  rw [orbitIndex_pow_mul]
  constructor
  · intro h0
    rcases Nat.lt_or_ge (orbitIndex h x + k) (orderOf h) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h0
      split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h0
      split_ifs <;> omega
  · intro hk'
    split_ifs at hk' with h0
    · rw [h0, hk', add_zero, Nat.zero_mod]
    · rw [hk', show orbitIndex h x + (orderOf h - orbitIndex h x) = orderOf h by omega,
        Nat.mod_self]

end Coset

/-- **The kernel of multiplication by `1 + g`** (arXiv:2610.10731, proof of Lemma `lem:solve`):
`(1 + g) y = 0` if and only if `y ∈ N_g F₂[G]`. -/
theorem one_add_single_mul_eq_zero_iff (g : G) (y : MonoidAlgebra F2 G) :
    (1 + MonoidAlgebra.single g 1) * y = 0 ↔ ∃ w, y = normElt g * w := by
  constructor
  · intro hy
    set h := g⁻¹ with hh
    have hord : orderOf h = orderOf g := orderOf_inv g
    have hinv : ∀ x, y.coeff (h * x) = y.coeff x := by
      intro x
      have := congrArg (fun z => z.coeff x) hy
      simp only [coeff_one_add_single_mul, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply] at this
      rw [hh]
      exact ((eq_neg_of_add_eq_zero_left this).trans (CharTwo.neg_eq _)).symm
    have hpow : ∀ k x, y.coeff (h ^ k * x) = y.coeff x := by
      intro k
      induction k with
      | zero => intro x; rw [pow_zero, one_mul]
      | succ k ih => intro x; rw [pow_succ', mul_assoc, hinv, ih]
    classical
    let w : G → F2 := fun z => if orbitIndex h z = 0 then y.coeff z else 0
    refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm w), ?_⟩
    apply MonoidAlgebra.coeff_injective
    ext x
    rw [coeff_normElt_mul, ← hh, ← hord]
    simp only [Finsupp.coe_equivFunOnFinite_symm, w, hpow]
    set k₀ := if orbitIndex h x = 0 then 0 else orderOf h - orbitIndex h x
    have hk₀ : k₀ < orderOf h := by
      have := orbitIndex_lt h x
      have := orderOf_pos h
      simp only [k₀]; split_ifs <;> omega
    rw [Finset.sum_eq_single k₀]
    · simp [(orbitIndex_pow_mul_eq_zero_iff h x hk₀).2 rfl]
    · intro k hk hne
      have : orbitIndex h (h ^ k * x) ≠ 0 := fun h0 =>
        hne ((orbitIndex_pow_mul_eq_zero_iff h x (Finset.mem_range.1 hk)).1 h0)
      simp [this]
    · intro hk; exact absurd (Finset.mem_range.2 hk₀) hk
  · rintro ⟨w, rfl⟩
    rw [← mul_assoc, one_add_single_mul_normElt, zero_mul]

/-- **The solutions of `(1 + g) c' = u` form a coset of `N_g F₂[G]`** (arXiv:2610.10731,
Lemma `lem:solve`, second part): if `c₀` is one solution, `c` is a solution exactly when
`c = c₀ + N_g w` for some `w`. -/
theorem one_add_single_mul_eq_iff_exists (g : G) {c₀ u : MonoidAlgebra F2 G}
    (h₀ : (1 + MonoidAlgebra.single g 1) * c₀ = u) (c : MonoidAlgebra F2 G) :
    (1 + MonoidAlgebra.single g 1) * c = u ↔ ∃ w, c = c₀ + normElt g * w := by
  constructor
  · intro hc
    obtain ⟨w, hw⟩ := (one_add_single_mul_eq_zero_iff g (c - c₀)).1
      (by rw [mul_sub, hc, h₀, sub_self])
    exact ⟨w, by rw [← hw, add_sub_cancel]⟩
  · rintro ⟨w, rfl⟩
    rw [mul_add, h₀, ← mul_assoc, one_add_single_mul_normElt, zero_mul, add_zero]

end GroupAlgebraNorm
