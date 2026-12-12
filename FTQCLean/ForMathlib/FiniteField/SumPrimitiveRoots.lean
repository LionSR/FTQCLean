/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.FieldTheory.Finite.Basic

/-!
# The sum of the primitive roots of unity is `μ(n)`

Let `R` be a domain containing a primitive `n`-th root of unity `ζ`.

* `sum_nthRootsFinset`: the `n`-th roots of unity sum to `0` for `n > 1` (and to `1` for `n = 1`);
* `sum_primitiveRoots` (**Gauss**): the primitive `n`-th roots of unity sum to the Möbius
  function `μ(n)`, by Möbius inversion of `∑_{d ∣ n} (sum of primitive d-th roots) = [n = 1]`;
* `sum_primitiveRoots_zmod`: in particular the primitive roots modulo a prime `p` sum to
  `μ(p - 1) (mod p)`;
* `prod_primitiveRoots`: for `n > 2` the primitive `n`-th roots multiply to `1`, since they pair
  off as `{ζ, ζ⁻¹}` with `ζ ≠ ζ⁻¹`.
-/

open Finset Polynomial
open scoped ArithmeticFunction.Moebius

namespace SumPrimitiveRoots

variable {R : Type*} [CommRing R] [IsDomain R]

theorem sum_nthRootsFinset {ζ : R} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    ∑ x ∈ nthRootsFinset n (1 : R), x = if n = 1 then 1 else 0 := by
  classical
  have himg : nthRootsFinset n (1 : R) = (range n).image fun k => ζ ^ k := by
    symm
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨k, -, rfl⟩ := mem_image.mp hx
      rw [mem_nthRootsFinset hn, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, card_image_of_injOn, card_range]
      intro a ha b hb hab
      exact hζ.pow_inj (mem_range.mp ha) (mem_range.mp hb) hab
  rw [himg, sum_image (fun a ha b hb hab => hζ.pow_inj (mem_range.mp ha) (mem_range.mp hb) hab)]
  split_ifs with h1
  · subst h1; simp
  · exact hζ.geom_sum_eq_zero (by omega)

/-- **The primitive `n`-th roots of unity sum to `μ(n)`.** -/
theorem sum_primitiveRoots {ζ : R} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    ∑ x ∈ primitiveRoots n R, x = μ n := by
  classical
  have key := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    (f := fun d => ∑ x ∈ primitiveRoots d R, x) (g := fun d => if d = 1 then (1 : R) else 0)
    {d | d ∣ n} (fun a b hab hb => dvd_trans hab hb)).mp (fun d hd hdn => by
      have hdn' : d ∣ n := hdn
      have hη : IsPrimitiveRoot (ζ ^ (n / d)) d := by
        have := hζ.pow_of_dvd (Nat.div_pos (Nat.le_of_dvd hn hdn') hd).ne'
          (Nat.div_dvd_of_dvd hdn')
        rwa [Nat.div_div_self hdn' hn.ne'] at this
      rw [← sum_nthRootsFinset hη hd, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
        sum_biUnion]
      intro a _ b _ hab
      exact IsPrimitiveRoot.disjoint hab) n hn (dvd_refl n)
  rw [← key, sum_eq_single (n, 1)]
  · simp
  · intro x hx hx1
    obtain ⟨hx, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have : x.2 ≠ 1 := by
      intro h2
      apply hx1
      rw [h2, mul_one] at hx
      exact Prod.ext hx h2
    simp [this]
  · intro h
    exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, hn.ne'⟩) h

/-- **Gauss**: the primitive roots modulo a prime `p` sum to `μ(p - 1)` modulo `p`. -/
theorem sum_primitiveRoots_zmod (p : ℕ) [Fact p.Prime] :
    ∑ x ∈ primitiveRoots (p - 1) (ZMod p), x = μ (p - 1) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hζ : IsPrimitiveRoot (g : ZMod p) (p - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (hord ▸ IsPrimitiveRoot.orderOf g)
  have hp : 0 < p - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  exact sum_primitiveRoots hζ hp

/-- For `n > 2` the primitive `n`-th roots of unity multiply to `1`. -/
theorem prod_primitiveRoots {n : ℕ} (hn : 2 < n) : ∏ x ∈ primitiveRoots n R, x = 1 := by
  have hn0 : 0 < n := by omega
  have hmem : ∀ a ∈ primitiveRoots n R, IsPrimitiveRoot a n := fun a ha =>
    (mem_primitiveRoots hn0).mp ha
  refine prod_involution (fun a _ => a ^ (n - 1)) (fun a ha => ?_) (fun a ha _ => ?_)
    (fun a ha => ?_) (fun a ha => ?_)
  · rw [← pow_succ', Nat.sub_add_cancel (n := n) (m := 1) (by omega), (hmem a ha).pow_eq_one]
  · intro h
    have ha0 : a ≠ 0 := (hmem a ha).ne_zero hn0.ne'
    have h2 : a ^ (n - 2) = 1 := by
      have : a ^ (n - 2) * a = 1 * a := by
        rw [← pow_succ, show n - 2 + 1 = n - 1 by omega, h, one_mul]
      exact mul_right_cancel₀ ha0 this
    exact (hmem a ha).pow_ne_one_of_pos_of_lt (by omega) (by omega) h2
  · rw [mem_primitiveRoots hn0]
    exact (hmem a ha).pow_of_coprime _ (by
      have : (n - 1).Coprime n := by
        rw [Nat.coprime_comm, Nat.coprime_self_sub_right (by omega)]
        exact Nat.coprime_one_right n
      exact this)
  · rw [← pow_mul]
    have : (n - 1) * (n - 1) = n * (n - 2) + 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
      ring
    rw [this, pow_succ, pow_mul, (hmem a ha).pow_eq_one, one_pow, one_mul]

end SumPrimitiveRoots
