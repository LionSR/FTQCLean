/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Reduction of a finite group modulo the maximal ideal of a local ring

Let `O` be a commutative local ring with maximal ideal `𝔪`, let `ρ : Γ →* A` be a homomorphism
from a group to the multiplicative monoid of an `O`-algebra `A` (for example a matrix
representation), and let `R` be the `O`-span of the image `ρ(Γ)`, a ring that is a finitely
generated `O`-module when `Γ` is finite. The elements `g` with `ρ(g) ≡ 1` modulo `𝔪 R` form a
normal subgroup of `Γ`, the *congruence kernel*. If the prime `p` lies in `𝔪`, `Γ` is finite and
`ρ` is injective, the congruence kernel is a `p`-group.

Proof of the last statement. Let `u` be in the kernel with `u ^ m = 1` and `p ∤ m`, put
`U = ρ(u)` and `s = 1 + U + ⋯ + U ^ (m - 1)`. Then `s (U - 1) = 0` and `s - m ∈ 𝔪 R`, so
`m r (U - 1) = - r (s - m) (U - 1)` lies in `𝔪 R (U - 1)` for all `r ∈ R`. Since `m` is a unit of
`O`, `R (U - 1) = 𝔪 R (U - 1)`, and Nakayama's lemma gives `U = 1`.

The rings `O` used in `FTQCLean.Clifford.Maximal` are valuation rings of `ℂ` in which `2` is not
a unit; this file also constructs them, for every prime number and every field of characteristic
zero.

Source: this is the standard reduction argument of modular representation theory (J.-P. Serre,
*Linear Representations of Finite Groups*, Part III). It is used for the maximality of the
Clifford group, on which Theorem 6.9 of D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (2026 draft), Section 6.5, rests.

## Main definitions

* `congruenceKernel I ρ`: the normal subgroup of the `g` with `ρ g - 1 ∈ I • span O (range ρ)`.

## Main statements

* `isPGroup_congruenceKernel`: over a local ring whose maximal ideal contains `p`, the congruence
  kernel of a faithful representation of a finite group is a `p`-group.
* `ValuationSubring.exists_natCast_mem_maximalIdeal`: a field of characteristic zero has a
  valuation subring whose maximal ideal contains the prime `p`.
* `ValuationSubring.mem_of_pow_mem`: a valuation subring contains every element one of whose
  positive powers it contains.
-/

open IsLocalRing Submodule

section CongruenceKernel

variable {O A Γ : Type*} [CommRing O] [Ring A] [Algebra O A] [Group Γ]

/-- Left multiplication by an element of the image of `ρ` preserves `I • R`, where `R` is the
span of the image. -/
theorem map_mul_mem_smul_span (I : Ideal O) (ρ : Γ →* A) (g : Γ) {x : A}
    (hx : x ∈ I • span O (Set.range ρ)) : ρ g * x ∈ I • span O (Set.range ρ) := by
  have h : (I • span O (Set.range ρ)).map (LinearMap.mulLeft O (ρ g)) ≤
      I • span O (Set.range ρ) := by
    rw [Submodule.map_smul'', Submodule.map_span]
    refine Submodule.smul_mono le_rfl (span_mono ?_)
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨g * h, map_mul ρ g h⟩
  exact h ⟨x, hx, rfl⟩

/-- Right multiplication by an element of the image of `ρ` preserves `I • R`, where `R` is the
span of the image. -/
theorem mul_map_mem_smul_span (I : Ideal O) (ρ : Γ →* A) (g : Γ) {x : A}
    (hx : x ∈ I • span O (Set.range ρ)) : x * ρ g ∈ I • span O (Set.range ρ) := by
  have h : (I • span O (Set.range ρ)).map (LinearMap.mulRight O (ρ g)) ≤
      I • span O (Set.range ρ) := by
    rw [Submodule.map_smul'', Submodule.map_span]
    refine Submodule.smul_mono le_rfl (span_mono ?_)
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h * g, map_mul ρ h g⟩
  exact h ⟨x, hx, rfl⟩

/-- **The congruence kernel** of a representation `ρ` modulo an ideal `I`: the elements `g` with
`ρ(g) ≡ 1` modulo `I R`, where `R` is the `O`-span of the image of `ρ`. -/
def congruenceKernel (I : Ideal O) (ρ : Γ →* A) : Subgroup Γ where
  carrier := {g | ρ g - 1 ∈ I • span O (Set.range ρ)}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    have h1 := add_mem (map_mul_mem_smul_span I ρ g hh) hg
    have h2 : ρ g * (ρ h - 1) + (ρ g - 1) = ρ (g * h) - 1 := by
      rw [map_mul, mul_sub, mul_one, sub_add_sub_cancel]
    rwa [h2] at h1
  inv_mem' {g} hg := by
    have h1 := neg_mem (map_mul_mem_smul_span I ρ g⁻¹ hg)
    have h2 : -(ρ g⁻¹ * (ρ g - 1)) = ρ g⁻¹ - 1 := by
      rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub]
    rwa [h2] at h1

/-- Membership in the congruence kernel. -/
theorem mem_congruenceKernel {I : Ideal O} {ρ : Γ →* A} {g : Γ} :
    g ∈ congruenceKernel I ρ ↔ ρ g - 1 ∈ I • span O (Set.range ρ) := Iff.rfl

/-- The congruence kernel is a normal subgroup. -/
instance normal_congruenceKernel (I : Ideal O) (ρ : Γ →* A) : (congruenceKernel I ρ).Normal where
  conj_mem g hg h := by
    have h1 := mul_map_mem_smul_span I ρ h⁻¹ (map_mul_mem_smul_span I ρ h hg)
    have h2 : ρ h * (ρ g - 1) * ρ h⁻¹ = ρ (h * g * h⁻¹) - 1 := by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
    rwa [h2] at h1

/-- An element of the congruence kernel modulo the maximal ideal whose order divides an integer
`m` that is a unit of `O` acts trivially. -/
theorem map_eq_one_of_mem_congruenceKernel [IsLocalRing O] [Finite Γ] {ρ : Γ →* A} {u : Γ}
    (hu : u ∈ congruenceKernel (maximalIdeal O) ρ) {m : ℕ} (hm : IsUnit (m : O))
    (hum : u ^ m = 1) : ρ u = 1 := by
  set R : Submodule O A := span O (Set.range ρ) with hR
  set N : Submodule O A := R.map (LinearMap.mulRight O (ρ u - 1)) with hN
  set s : A := ∑ j ∈ Finset.range m, ρ u ^ j with hs
  have hs0 : s * (ρ u - 1) = 0 := by
    rw [hs, geom_sum_mul, ← map_pow, hum, map_one, sub_self]
  have hsm : s - (m : A) ∈ maximalIdeal O • R := by
    have h1 : s - (m : A) = ∑ j ∈ Finset.range m, (ρ (u ^ j) - 1) := by
      simp [hs, Finset.sum_sub_distrib]
    rw [h1]
    exact sum_mem fun j _ ↦ pow_mem hu j
  have hle : N ≤ maximalIdeal O • N := by
    conv_lhs => rw [hN, hR, Submodule.map_span]
    rw [span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    have h1 : -(ρ g * (s - (m : A))) * (ρ u - 1) ∈ maximalIdeal O • N := by
      rw [hN, ← Submodule.map_smul'']
      exact ⟨_, neg_mem (map_mul_mem_smul_span _ ρ g hsm), rfl⟩
    have h2 : -(ρ g * (s - (m : A))) * (ρ u - 1) = (m : O) • (ρ g * (ρ u - 1)) := by
      rw [neg_mul, mul_assoc, sub_mul, hs0, zero_sub, mul_neg, neg_neg, Nat.cast_smul_eq_nsmul,
        nsmul_eq_mul, ← mul_assoc, ← mul_assoc, Nat.cast_comm]
    rw [h2] at h1
    exact (Submodule.smul_mem_iff_of_isUnit _ hm).mp h1
  have hfg : N.FG := (fg_span (Set.finite_range ρ)).map _
  have hbot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ hfg hle
    (IsLocalRing.ringJacobson_eq_maximalIdeal O).ge
  have hmem : ρ u - 1 ∈ N := ⟨1, subset_span ⟨1, map_one ρ⟩, one_mul _⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- **The congruence kernel is a `p`-group**: if the maximal ideal of the local ring `O` contains
the prime number `p`, the elements of a finite group that a faithful representation sends to
matrices congruent to `1` modulo the maximal ideal form a `p`-group. -/
theorem isPGroup_congruenceKernel [IsLocalRing O] [Finite Γ] {p : ℕ} (hp : p.Prime)
    (hpO : (p : O) ∈ maximalIdeal O) {ρ : Γ →* A} (hρ : Function.Injective ρ) :
    IsPGroup p (congruenceKernel (maximalIdeal O) ρ) := by
  rintro ⟨g, hg⟩
  obtain ⟨a, m, hpm, ham⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
  refine ⟨a, Subtype.ext ?_⟩
  have hm : IsUnit (m : O) := by
    by_contra h
    have hmO : (m : O) ∈ maximalIdeal O := (mem_maximalIdeal _).mpr h
    have hc := (Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)).map
      (Int.castRingHom O)
    simp only [eq_intCast, Int.cast_natCast] at hc
    obtain ⟨x, y, hxy⟩ := hc
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr
      (hxy ▸ add_mem (Ideal.mul_mem_left _ x hpO) (Ideal.mul_mem_left _ y hmO)))
  refine hρ ((map_eq_one_of_mem_congruenceKernel (pow_mem hg (p ^ a)) hm ?_).trans
    (map_one ρ).symm)
  rw [← pow_mul, ← ham, pow_orderOf_eq_one]

end CongruenceKernel

namespace ValuationSubring

variable {K : Type*} [Field K]

/-- A field of characteristic zero has, for every prime number `p`, a valuation subring in which
`p` is not a unit. -/
theorem exists_natCast_mem_maximalIdeal [CharZero K] {p : ℕ} (hp : p.Prime) :
    ∃ O : ValuationSubring K, (p : O) ∈ maximalIdeal O := by
  set B : Subring K := (Int.castRingHom K).range
  have hI : Ideal.span {(p : B)} ≠ ⊤ := by
    intro h
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton'] at h
    obtain ⟨⟨_, a, rfl⟩, ha⟩ := h
    have h1 : ((a * p : ℤ) : K) = ((1 : ℤ) : K) := by simpa using congrArg Subtype.val ha
    have h2 : IsUnit (p : ℤ) := IsUnit.of_mul_eq_one_right a (Int.cast_injective h1)
    exact hp.one_lt.ne' (by simpa using Int.isUnit_iff_natAbs_eq.mp h2)
  obtain ⟨O, -, hO⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨O, ?_⟩
  have h2 : (p : K) ∈ O.nonunits :=
    hO ⟨(p : B), Ideal.subset_span rfl, by simp⟩
  rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal] at h2
  obtain ⟨h3, h4⟩ := h2
  convert h4

/-- A valuation subring contains every element of the field one of whose positive powers it
contains. -/
theorem mem_of_pow_mem (O : ValuationSubring K) {x : K} {n : ℕ} (hn : n ≠ 0)
    (hx : x ^ n ∈ O) : x ∈ O := by
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rcases eq_or_ne x 0 with rfl | hx0
    · exact O.zero_mem
    · have h1 : x = x ^ (k + 1) * x⁻¹ ^ k := by
        rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
      rw [h1]
      exact O.mul_mem _ _ hx (pow_mem h k)

end ValuationSubring
