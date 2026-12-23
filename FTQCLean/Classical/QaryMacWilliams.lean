/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The MacWilliams identity for linear codes over `𝔽_p`

For a linear code `C` of length `n` over `𝔽_p` (`p` prime) and any `x y : ℂ`
(`LinearCode.Qary.macWilliams`):

`|C| ∑_{v ∈ C^⊥} x^{n - wt v} y^{wt v} = ∑_{u ∈ C} (x + (p - 1) y)^{n - wt u} (x - y)^{wt u}`.

The proof is Poisson summation with the additive character `ψ(a) = ζ^a` of `𝔽_p`, for a primitive
`p`-th root of unity `ζ ∈ ℂ`:

* `x + (p - 1) y` or `x - y` (as `u_i` is `0` or not) equals `∑_a ψ(u_i a) g(a)` with `g(0) = x`
  and `g(a) = y` otherwise, as `∑_a ψ(b a) = 0` for `b ≠ 0` (`LinearCode.Qary.expand`);
* `∑_{u ∈ C} ψ(u · v)` is `|C|` for `v ∈ C^⊥` and `0` otherwise: translation by a codeword `u₀`
  with `u₀ · v ≠ 0` multiplies the sum by `ψ(u₀ · v) ≠ 1` (`LinearCode.Qary.sum_ψ_dotProduct`).

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 5, §2,
  Theorem 13.
-/

open Finset Module

namespace LinearCode.Qary

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The codewords of `C`. -/
noncomputable def words (C : LinearCode (ZMod p) ι) : Finset (ι → ZMod p) :=
  haveI := Classical.decPred (· ∈ C)
  univ.filter (· ∈ C)

theorem mem_words {C : LinearCode (ZMod p) ι} {c : ι → ZMod p} : c ∈ words C ↔ c ∈ C := by
  simp [words]

theorem card_words (C : LinearCode (ZMod p) ι) : #(words C) = p ^ finrank (ZMod p) C := by
  classical
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := C)
  rw [ZMod.card] at h
  rw [← h, Fintype.card_subtype]
  simp [words]

variable {ζ : ℂ}

/-- The additive character `ψ(a) = ζ^a` of `𝔽_p`. -/
noncomputable def ψ (ζ : ℂ) (a : ZMod p) : ℂ := ζ ^ a.val

@[simp] theorem ψ_zero : ψ ζ (0 : ZMod p) = 1 := by simp [ψ]

omit [Fact p.Prime] in
theorem pow_mod_eq (hζ : IsPrimitiveRoot ζ p) (m : ℕ) : ζ ^ (m % p) = ζ ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

theorem ψ_add (hζ : IsPrimitiveRoot ζ p) (a b : ZMod p) : ψ ζ (a + b) = ψ ζ a * ψ ζ b := by
  rw [ψ, ψ, ψ, ZMod.val_add, pow_mod_eq hζ, pow_add]

omit [Fintype ι] [DecidableEq ι] in
theorem ψ_sum (hζ : IsPrimitiveRoot ζ p) (s : Finset ι) (f : ι → ZMod p) :
    ψ ζ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ ζ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ψ_add hζ, ih]

theorem ψ_ne_one (hζ : IsPrimitiveRoot ζ p) {a : ZMod p} (ha : a ≠ 0) : ψ ζ a ≠ 1 :=
  hζ.pow_ne_one_of_pos_of_lt ((ZMod.val_ne_zero a).2 ha) (ZMod.val_lt a)

theorem sum_ψ (hζ : IsPrimitiveRoot ζ p) : ∑ a : ZMod p, ψ ζ a = 0 := by
  have hp := (Fact.out : p.Prime).one_lt
  have : ∑ a : ZMod p, ψ ζ a = ∑ k ∈ range p, ζ ^ k := by
    refine sum_nbij' ZMod.val (fun k => (k : ZMod p)) (fun a _ => ?_) (fun k _ => mem_univ _)
      (fun a _ => ZMod.natCast_zmod_val a) (fun k hk => ?_) (fun a _ => rfl)
    · exact mem_range.2 (ZMod.val_lt a)
    · exact ZMod.val_cast_of_lt (mem_range.1 hk)
  rw [this, hζ.geom_sum_eq_zero hp]

theorem sum_ψ_mul (hζ : IsPrimitiveRoot ζ p) {b : ZMod p} (hb : b ≠ 0) :
    ∑ a : ZMod p, ψ ζ (b * a) = 0 := by
  rw [Fintype.sum_bijective (b * ·) (mulLeft_bijective₀ b hb) _ (ψ ζ) (fun _ => rfl),
    sum_ψ hζ]

open scoped Classical in
/-- **Character sums over a code.** `∑_{u ∈ C} ψ(u · v)` is `|C|` if `v ∈ C^⊥` and `0`
otherwise. -/
theorem sum_ψ_dotProduct (hζ : IsPrimitiveRoot ζ p) (C : LinearCode (ZMod p) ι)
    (v : ι → ZMod p) :
    ∑ u ∈ words C, ψ ζ (u ⬝ᵥ v) = if v ∈ C.dual then (#(words C) : ℂ) else 0 := by
  split_ifs with hv
  · have : ∀ u ∈ words C, ψ ζ (u ⬝ᵥ v) = 1 := fun u hu => by
      rw [mem_dual.1 hv u (mem_words.1 hu), ψ_zero]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
  · obtain ⟨u₀, hu₀, h⟩ : ∃ u₀ ∈ C, u₀ ⬝ᵥ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (mem_dual.2 h)
    set S := ∑ u ∈ words C, ψ ζ (u ⬝ᵥ v) with hSdef
    have hS : S = ∑ u ∈ words C, ψ ζ ((u + u₀) ⬝ᵥ v) := by
      refine sum_nbij' (· - u₀) (· + u₀) (fun u hu => ?_) (fun u hu => ?_)
        (fun u _ => sub_add_cancel u u₀) (fun u _ => add_sub_cancel_right u u₀)
        (fun u _ => ?_)
      · exact mem_words.2 (C.sub_mem (mem_words.1 hu) hu₀)
      · exact mem_words.2 (C.add_mem (mem_words.1 hu) hu₀)
      · rw [sub_add_cancel]
    have hmul : S = ψ ζ (u₀ ⬝ᵥ v) * S := by
      conv_lhs => rw [hS]
      simp only [add_dotProduct, ψ_add hζ]
      rw [← sum_mul, mul_comm]
    have h1 : (1 - ψ ζ (u₀ ⬝ᵥ v)) * S = 0 := by linear_combination hmul
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (sub_eq_zero.1 h2).symm (ψ_ne_one hζ h)
    · exact h2

omit [DecidableEq ι] in
/-- The weight monomial `x^{n - wt v} y^{wt v}` as a product over coordinates. -/
theorem prod_ite_eq {R : Type*} [CommMonoid R] (x y : R) (v : ι → ZMod p) :
    ∏ i, (if v i = 0 then x else y) =
      x ^ (Fintype.card ι - hammingNorm v) * y ^ hammingNorm v := by
  rw [prod_ite, prod_const, prod_const]
  have := card_filter_add_card_filter_not (s := univ) fun i => v i = 0
  rw [card_univ] at this
  have h2 : hammingNorm v = #(univ.filter fun i => ¬ v i = 0) := rfl
  rw [h2]
  congr 2
  omega

/-- **Expansion of the transformed monomial.** -/
theorem expand (hζ : IsPrimitiveRoot ζ p) (x y : ℂ) (u : ι → ZMod p) :
    (x + ((p : ℂ) - 1) * y) ^ (Fintype.card ι - hammingNorm u) * (x - y) ^ hammingNorm u =
      ∑ v, ψ ζ (u ⬝ᵥ v) * ∏ i, (if v i = 0 then x else y) := by
  rw [← prod_ite_eq]
  have h2 : ∀ i, (if u i = 0 then x + ((p : ℂ) - 1) * y else x - y) =
      ∑ a : ZMod p, ψ ζ (u i * a) * (if a = 0 then x else y) := by
    intro i
    have : ∀ a : ZMod p, ψ ζ (u i * a) * (if a = 0 then x else y) =
        ψ ζ (u i * a) * y + (if a = 0 then x - y else 0) := by
      intro a
      split_ifs with h
      · rw [h, mul_zero, ψ_zero]
        ring
      · ring
    rw [sum_congr rfl fun a _ => this a, sum_add_distrib, ← sum_mul, sum_ite_eq' univ (0 : ZMod p),
      ite_eq_left (mem_univ _)]
    split_ifs with hu
    · simp only [hu, zero_mul, ψ_zero, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      ring
    · rw [sum_ψ_mul hζ hu, zero_mul, zero_add]
  rw [prod_congr rfl fun i _ => h2 i, Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_mul_distrib, dotProduct, ψ_sum hζ]

/-- **The MacWilliams identity over `𝔽_p`.** -/
theorem macWilliams (C : LinearCode (ZMod p) ι) (x y : ℂ) :
    (#(words C) : ℂ) * ∑ v ∈ words C.dual,
        x ^ (Fintype.card ι - hammingNorm v) * y ^ hammingNorm v =
      ∑ u ∈ words C, (x + ((p : ℂ) - 1) * y) ^ (Fintype.card ι - hammingNorm u) *
        (x - y) ^ hammingNorm u := by
  have hζ := Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero
  simp only [expand hζ]
  rw [sum_comm]
  classical
  simp only [← sum_mul, sum_ψ_dotProduct hζ, ite_mul, zero_mul]
  rw [mul_sum, ← sum_filter]
  refine sum_congr ?_ fun v _ => by rw [prod_ite_eq]
  ext v
  simp [words]

end LinearCode.Qary
