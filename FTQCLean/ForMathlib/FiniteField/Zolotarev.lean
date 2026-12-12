/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic

/-!
# Zolotarev's lemma

For an odd prime `p` and a unit `a` of `ℤ/p`, let `σ_a : x ↦ a x` be the permutation of `ℤ/p`.

* `isCycle_generator`: for a generator `g` of `(ℤ/p)ˣ`, `σ_g` is a `(p - 1)`-cycle, so
  `sign σ_g = -1`;
* `zolotarev`: **Zolotarev's lemma** (1872): `sign σ_a = (a / p)`, the Legendre symbol.

Both `a ↦ sign σ_a` and the quadratic character are homomorphisms `(ℤ/p)ˣ → {±1}` that send a
generator to `-1`, so they coincide.
-/

open Equiv Equiv.Perm

namespace Zolotarev

variable {p : ℕ} [hp : Fact p.Prime]

/-- Multiplication by a unit, as a permutation of `ℤ/p`. -/
def σ : (ZMod p)ˣ →* Perm (ZMod p) := MulAction.toPermHom (ZMod p)ˣ (ZMod p)

theorem σ_apply (u : (ZMod p)ˣ) (x : ZMod p) : σ u x = (u : ZMod p) * x := rfl

theorem σ_zpow_apply (u : (ZMod p)ˣ) (i : ℤ) (x : ZMod p) :
    (σ u ^ i) x = ((u ^ i : (ZMod p)ˣ) : ZMod p) * x := by
  rw [← map_zpow]; rfl

variable (hp2 : p ≠ 2)
include hp2

theorem one_lt_card_units : 1 < p - 1 := by
  have := hp.out.two_le
  have : p ≠ 2 := hp2
  omega

theorem generator_ne_one {g : (ZMod p)ˣ} (hg : ∀ x, x ∈ Subgroup.zpowers g) : g ≠ 1 := by
  rintro rfl
  have h := orderOf_eq_card_of_forall_mem_zpowers hg
  rw [orderOf_one, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp.out] at h
  have := one_lt_card_units hp2
  omega

theorem isCycle_generator {g : (ZMod p)ˣ} (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    IsCycle (σ g) := by
  have hg1 := generator_ne_one hp2 hg
  have hg1' : (g : ZMod p) ≠ 1 := fun h => hg1 (Units.ext h)
  refine ⟨1, by rw [σ_apply, mul_one]; exact hg1', fun y hy => ?_⟩
  have hy0 : y ≠ 0 := by rintro rfl; rw [σ_apply, mul_zero] at hy; exact hy rfl
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 y hy0))
  exact ⟨i, by rw [σ_zpow_apply, hi, mul_one]; rfl⟩

theorem sign_generator {g : (ZMod p)ˣ} (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    sign (σ g) = -1 := by
  have hg1 := generator_ne_one hp2 hg
  have hg1' : (g : ZMod p) ≠ 1 := fun h => hg1 (Units.ext h)
  rw [(isCycle_generator hp2 hg).sign]
  have hsupp : (σ g).support = Finset.univ.erase 0 := by
    ext y
    simp only [mem_support, Finset.mem_erase, Finset.mem_univ, and_true, σ_apply]
    constructor
    · rintro h rfl; exact h (mul_zero _)
    · intro hy h
      apply hg1'
      have : ((g : ZMod p) - 1) * y = 0 := by rw [sub_mul, h, one_mul, sub_self]
      rcases mul_eq_zero.mp this with h' | h'
      · exact sub_eq_zero.mp h'
      · exact absurd h' hy
  rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  rw [hk, show 2 * k + 1 - 1 = 2 * k by omega, pow_mul]
  simp

theorem quadraticChar_generator {g : (ZMod p)ˣ} (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    quadraticChar (ZMod p) g = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare]
  rintro ⟨h, hh⟩
  have h0 : h ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hh
    exact g.ne_zero hh
  set hu := Units.mk0 h h0
  have hgu : g = hu * hu := Units.ext (by simp [hu, hh])
  have hord := orderOf_eq_card_of_forall_mem_zpowers hg
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at hord
  have hpow : g ^ ((p - 1) / 2) = 1 := by
    have hodd : Odd p := hp.out.odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hodd
    rw [hgu, ← pow_two, ← pow_mul]
    rw [show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact ZMod.units_pow_card_sub_one_eq_one p hu
  have := one_lt_card_units hp2
  exact pow_ne_one_of_lt_orderOf (by omega) (by omega) hpow

/-- **Zolotarev's lemma**: the sign of `x ↦ a x` on `ℤ/p` is the quadratic character of `a`. -/
theorem zolotarev (u : (ZMod p)ˣ) :
    ((sign (σ u) : ℤˣ) : ℤ) = quadraticChar (ZMod p) u := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have key : (sign.comp σ : (ZMod p)ˣ →* ℤˣ) = (quadraticChar (ZMod p)).toUnitHom := by
    ext u
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hq : (quadraticChar (ZMod p)).toUnitHom g = -1 :=
      Units.ext (by rw [MulChar.coe_toUnitHom, quadraticChar_generator hp2 hg]; rfl)
    rw [map_zpow, map_zpow, MonoidHom.comp_apply, sign_generator hp2 hg, hq]
  have := congrArg (fun f : (ZMod p)ˣ →* ℤˣ => ((f u : ℤˣ) : ℤ)) key
  simpa [MulChar.coe_toUnitHom] using this

/-- **Zolotarev's lemma**, Legendre-symbol form. -/
theorem zolotarev_legendre (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    ((sign (σ (Units.mk0 (a : ZMod p) ha)) : ℤˣ) : ℤ) = legendreSym p a := by
  rw [zolotarev hp2]; rfl

end Zolotarev
