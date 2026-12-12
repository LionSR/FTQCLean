/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Power maps on finite fields

Let `F` be a finite field with `q` elements and `k ≥ 1`. The multiplicative group `Fˣ` is cyclic of
order `q - 1`, so:

* `x ↦ x ^ k` permutes `F` iff `gcd(k, q - 1) = 1` (`PowerMap.bijective_iff`);
* the `k`-th powers in `Fˣ` form a subgroup of order `(q - 1) / gcd(k, q - 1)`;
* every nonzero `k`-th power has exactly `gcd(k, q - 1)` `k`-th roots, and there are exactly
  `gcd(k, q - 1)` solutions of `x ^ k = 1`.

These are the monomial permutation polynomials of a finite field.
-/

open Function

namespace PowerMap

variable {F : Type*} [Field F] [Finite F]

theorem natCard_units : Nat.card Fˣ = Nat.card F - 1 := by
  classical
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]

/-- The `k`-th roots of unity: `gcd(k, q - 1)` of them. -/
theorem natCard_rootsOfUnity (k : ℕ) :
    Nat.card (powMonoidHom k : Fˣ →* Fˣ).ker = (Nat.card F - 1).gcd k := by
  rw [IsCyclic.card_powMonoidHom_ker, natCard_units]

/-- The nonzero `k`-th powers: `(q - 1) / gcd(k, q - 1)` of them. -/
theorem natCard_powers (k : ℕ) :
    Nat.card (powMonoidHom k : Fˣ →* Fˣ).range = (Nat.card F - 1) / (Nat.card F - 1).gcd k := by
  rw [IsCyclic.card_powMonoidHom_range, natCard_units]

/-- On units, `x ↦ x ^ k` is injective iff `gcd(k, q - 1) = 1`. -/
theorem units_injective_iff (k : ℕ) :
    Injective (fun x : Fˣ => x ^ k) ↔ (Nat.card F - 1).Coprime k := by
  have hinj : Injective (fun x : Fˣ => x ^ k) ↔ (powMonoidHom k : Fˣ →* Fˣ).ker = ⊥ :=
    (MonoidHom.ker_eq_bot_iff (powMonoidHom k : Fˣ →* Fˣ)).symm
  rw [hinj, ← Subgroup.card_eq_one, natCard_rootsOfUnity]

/-- **Monomial permutation polynomials.** For `k ≥ 1`, `x ↦ x ^ k` is a bijection of `F` iff
`gcd(k, q - 1) = 1`. -/
theorem bijective_iff {k : ℕ} (hk : k ≠ 0) :
    Bijective (fun x : F => x ^ k) ↔ (Nat.card F - 1).Coprime k := by
  rw [← units_injective_iff, ← Finite.injective_iff_bijective]
  constructor
  · intro h x y hxy
    exact Units.ext (h (by simpa using congrArg Units.val hxy))
  · intro h x y hxy
    simp only at hxy
    by_cases hx : x = 0
    · subst hx
      rw [zero_pow hk, eq_comm, pow_eq_zero_iff hk] at hxy
      exact hxy.symm
    by_cases hy : y = 0
    · subst hy
      rw [zero_pow hk, pow_eq_zero_iff hk] at hxy
      exact absurd hxy hx
    have := @h (Units.mk0 x hx) (Units.mk0 y hy) (Units.ext (by simpa using hxy))
    simpa using congrArg Units.val this

/-- Each nonzero `k`-th power has exactly `gcd(k, q - 1)` `k`-th roots. -/
theorem natCard_fiber (k : ℕ) (a : Fˣ) (ha : a ∈ (powMonoidHom k : Fˣ →* Fˣ).range) :
    Nat.card {x : Fˣ // x ^ k = a} = (Nat.card F - 1).gcd k := by
  obtain ⟨b, rfl⟩ := ha
  rw [← natCard_rootsOfUnity k]
  refine Nat.card_congr ⟨fun x => ⟨x.1 * b⁻¹, ?_⟩, fun y => ⟨y.1 * b, ?_⟩, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, x.2, powMonoidHom_apply, inv_pow,
      mul_inv_cancel]
  · have := y.2
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at this
    rw [mul_pow, this, one_mul, powMonoidHom_apply]
  · intro x
    simp
  · intro y
    simp

/-- In a finite field of odd order, exactly half of the nonzero elements are squares. -/
theorem natCard_squares (hq : Odd (Nat.card F)) :
    2 * Nat.card (powMonoidHom 2 : Fˣ →* Fˣ).range = Nat.card F - 1 := by
  rw [natCard_powers]
  have h1 : 1 ≤ Nat.card F := Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
  have h2 : 2 ∣ Nat.card F - 1 := by
    obtain ⟨r, hr⟩ := hq
    exact ⟨r, by omega⟩
  rw [Nat.gcd_eq_right h2, Nat.mul_div_cancel' h2]

end PowerMap
