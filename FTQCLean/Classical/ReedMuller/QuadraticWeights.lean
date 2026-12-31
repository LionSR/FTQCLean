/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedMuller.BentCoveringRadius

/-!
# The weights of the second-order Reed–Muller codes

**Theorem** (`ReedMuller.Quadratic.two_mul_hammingNorm`). Every word `f` of `R(2, m)` has weight
`2^{m-1}` or `2^{m-1} ± 2^{m-1-h}` for some `h` with `2h ≤ m`. More precisely its distances to
all the affine functions take only these values, with one `h` for all of them
(`ReedMuller.Quadratic.two_mul_hammingDist`). The cases `h = 0` are the affine functions
themselves (weights `0` and `2^m`); otherwise the weight is between `2^{m-2}` and `3 · 2^{m-2}`.

**Proof.** The derivative `D_b f(x) = f(x + b) + f(x)` of a word of `R(r + 1, m)` lies in
`R(r, m)` (`ReedMuller.Quadratic.D_mem`), so for `f ∈ R(2, m)` every `D_b f` is affine. Let
`R = {b : D_b f is constant}`, the *radical* of `f` (`ReedMuller.Quadratic.radical`). Substituting
`y = x + b` in the square of the Walsh transform,

`W_f(a)² = ∑_b (-1)^{a · b} ∑_x (-1)^{D_b f(x)} = 2^m ∑_{b ∈ R} (-1)^{a · b + f(b) + f(0)}`,

since the inner sum vanishes when `D_b f` is a nonconstant affine function. On `R` the exponent
`b ↦ a · b + f(b) + f(0)` is additive and `R` is closed under addition, so the last sum is `|R|`
or `0` (`ReedMuller.Quadratic.walsh_sq`). By Parseval, `|R|` times the number of `a` with
`W_f(a) ≠ 0` is `2^m`, so `|R| = 2^s`. A nonzero `W_f(a)` is then an integer with square
`2^{m+s}`, which forces `m + s` to be even (`ReedMuller.Quadratic.even_add`): the classical fact
that a binary quadratic form has even rank `m - s`. So `|W_f(a)| ∈ {0, 2^{m-h}}` with
`m - s = 2h`, and `2 d(f, a · x + b) = 2^m ∓ W_f(a)`.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 15, §2,
  Theorem 5.
* L. E. Dickson, *Linear Groups with an Exposition of the Galois Field Theory* (1901).
-/

open Finset

namespace ReedMuller.Quadratic

open Bent

variable {m : ℕ}

/-! ### Derivatives -/

/-- The derivative `D_b f(x) = f(x + b) + f(x)`. -/
def D (b : Fin m → ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x => f (x + b) + f x

theorem D_add (b : Fin m → ZMod 2) (f g : (Fin m → ZMod 2) → ZMod 2) :
    D b (f + g) = D b f + D b g := by
  funext x
  simp only [D, Pi.add_apply]
  ring

theorem D_smul (b : Fin m → ZMod 2) (t : ZMod 2) (f : (Fin m → ZMod 2) → ZMod 2) :
    D b (t • f) = t • D b f := by
  funext x
  simp only [D, Pi.smul_apply, smul_eq_mul]
  ring

/-- The derivative of a monomial, expanded. -/
theorem D_monomial (b : Fin m → ZMod 2) (S : Finset (Fin m)) :
    D b (reedMullerMonomial S) =
      ∑ T ∈ S.powerset.erase S, (∏ i ∈ S \ T, b i) • reedMullerMonomial T := by
  funext x
  simp only [D, reedMullerMonomial_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [prod_add, ← add_sum_erase _ _ (mem_powerset_self S), sdiff_self, bot_eq_empty,
    prod_empty, mul_one]
  have key : ∀ a : ZMod 2, a + a = 0 := by decide
  rw [add_right_comm, key, zero_add]
  exact sum_congr rfl fun T _ => mul_comm _ _

/-- **Derivatives lower the degree:** `D_b R(r + 1, m) ⊆ R(r, m)`. -/
theorem D_mem {r : ℕ} {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ reedMuller (r + 1) m)
    (b : Fin m → ZMod 2) : D b f ∈ reedMuller r m := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    rw [D_monomial]
    refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _
      (reedMullerMonomial_mem_reedMuller ?_)
    obtain ⟨hTS, hne⟩ := mem_erase.1 hT |>.symm
    have := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.1 hTS) hne)
    simp only [Set.mem_ofPred_eq] at hS
    omega
  | zero =>
    have : D b (0 : (Fin m → ZMod 2) → ZMod 2) = 0 := by
      funext x
      simp [D]
    rw [this]
    exact Submodule.zero_mem _
  | add g h _ _ hg hh =>
    rw [D_add]
    exact Submodule.add_mem _ hg hh
  | smul t g _ hg =>
    rw [D_smul]
    exact Submodule.smul_mem _ t hg

/-! ### The radical -/

/-- The radical of `f`: the directions `b` along which the derivative `D_b f` is constant. -/
noncomputable def radical (f : (Fin m → ZMod 2) → ZMod 2) : Finset (Fin m → ZMod 2) := by
  classical
  exact univ.filter fun b => ∀ x, f (x + b) + f x = f b + f 0

theorem mem_radical {f : (Fin m → ZMod 2) → ZMod 2} {b : Fin m → ZMod 2} :
    b ∈ radical f ↔ ∀ x, f (x + b) + f x = f b + f 0 := by
  classical
  simp [radical]

theorem add_mem_radical {f : (Fin m → ZMod 2) → ZMod 2} {b b' : Fin m → ZMod 2}
    (hb : b ∈ radical f) (hb' : b' ∈ radical f) : b + b' ∈ radical f := by
  rw [mem_radical] at *
  intro x
  have e1 := hb (x + b')
  have e2 := hb' x
  have e3 := hb b'
  have two : (2 : ZMod 2) = 0 := rfl
  rw [show x + (b + b') = x + b' + b by abel, show b + b' = b' + b by abel]
  linear_combination e1 + e2 - e3 - (f (x + b') - f b') * two

/-- The exponent `b ↦ a · b + f(b) + f(0)` is additive on the radical. -/
theorem φ_add {f : (Fin m → ZMod 2) → ZMod 2} {b b' : Fin m → ZMod 2} (a : Fin m → ZMod 2)
    (hb : b ∈ radical f) :
    a ⬝ᵥ (b + b') + f (b + b') + f 0 = (a ⬝ᵥ b + f b + f 0) + (a ⬝ᵥ b' + f b' + f 0) := by
  have h := mem_radical.1 hb b'
  rw [add_comm b' b] at h
  have two : (2 : ZMod 2) = 0 := rfl
  rw [dotProduct_add]
  linear_combination h - f b' * two

/-- **Character sums over the radical** are `|R|` or `0`. -/
theorem sum_radical (f : (Fin m → ZMod 2) → ZMod 2) (a : Fin m → ZMod 2) :
    ∑ b ∈ radical f, F2.sign ℤ (a ⬝ᵥ b + f b + f 0) = #(radical f) ∨
      ∑ b ∈ radical f, F2.sign ℤ (a ⬝ᵥ b + f b + f 0) = 0 := by
  by_cases h : ∀ b ∈ radical f, a ⬝ᵥ b + f b + f 0 = 0
  · left
    rw [sum_congr rfl fun b hb => by rw [h b hb, F2.sign_zero], sum_const, nsmul_eq_mul, mul_one]
  · right
    push Not at h
    obtain ⟨b₀, hb₀, h1⟩ := h
    have h1 := F2.eq_one_of_ne_zero h1
    set T := ∑ b ∈ radical f, F2.sign ℤ (a ⬝ᵥ b + f b + f 0)
    have hT : T = ∑ b ∈ radical f, F2.sign ℤ (a ⬝ᵥ (b + b₀) + f (b + b₀) + f 0) := by
      refine sum_nbij' (· + b₀) (· + b₀) (fun b hb => add_mem_radical hb hb₀)
        (fun b hb => add_mem_radical hb hb₀) (fun b _ => F2.vec_add_add_cancel b b₀)
        (fun b _ => F2.vec_add_add_cancel b b₀) (fun b _ => ?_)
      rw [F2.vec_add_add_cancel]
    have hneg : T = -T := by
      conv_lhs => rw [hT]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun b hb => ?_
      rw [add_comm b b₀, φ_add a hb₀, h1, add_comm, F2.sign_add, F2.sign_one]
      ring
    omega

/-- The inner sum `∑_x (-1)^{D_b f(x)}`. -/
theorem sum_χ_D {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ reedMuller 2 m)
    (b : Fin m → ZMod 2) :
    ∑ x, F2.sign ℤ (f (x + b) + f x) =
      if b ∈ radical f then 2 ^ m * F2.sign ℤ (f b + f 0) else 0 := by
  split_ifs with hb
  · rw [sum_congr rfl fun x _ => by rw [mem_radical.1 hb x], sum_const, card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · obtain ⟨a', c, hac⟩ := mem_reedMuller_one_iff.1 (D_mem (r := 1) hf b)
    have hD : ∀ x, f (x + b) + f x = a' ⬝ᵥ x + c := fun x => congrFun hac x
    have ha' : a' ≠ 0 := by
      rintro rfl
      refine hb (mem_radical.2 fun x => ?_)
      have h0 := hD 0
      rw [zero_add] at h0
      rw [hD, h0]
      simp
    rw [sum_congr rfl fun x _ => by rw [hD, F2.sign_add, dotProduct_comm], ← sum_mul,
      sum_χ_dotProduct]
    simp [ha']

/-- **The squared Walsh transform of a quadratic function.** -/
theorem walsh_sq_eq {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ reedMuller 2 m)
    (a : Fin m → ZMod 2) :
    walsh f a ^ 2 = 2 ^ m * ∑ b ∈ radical f, F2.sign ℤ (a ⬝ᵥ b + f b + f 0) := by
  have h1 : walsh f a ^ 2 = ∑ b, F2.sign ℤ (a ⬝ᵥ b) * ∑ x, F2.sign ℤ (f (x + b) + f x) := by
    rw [walsh, sq, sum_mul_sum]
    rw [show (∑ b, F2.sign ℤ (a ⬝ᵥ b) * ∑ x, F2.sign ℤ (f (x + b) + f x)) =
        ∑ x, ∑ b, F2.sign ℤ (a ⬝ᵥ b) * F2.sign ℤ (f (x + b) + f x) by
          simp_rw [mul_sum]
          rw [sum_comm]]
    refine sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addLeft x) (fun b => F2.sign ℤ (f x + a ⬝ᵥ x) *
      F2.sign ℤ (f (x + b) + a ⬝ᵥ (x + b))) 
      (fun y => F2.sign ℤ (f x + a ⬝ᵥ x) * F2.sign ℤ (f y + a ⬝ᵥ y))
      fun b => rfl]
    refine sum_congr rfl fun b _ => ?_
    rw [← F2.sign_add, ← F2.sign_add]
    congr 1
    have two : (2 : ZMod 2) = 0 := rfl
    rw [dotProduct_add]
    linear_combination (a ⬝ᵥ x) * two
  rw [h1]
  simp_rw [sum_χ_D hf, mul_ite, mul_zero]
  rw [sum_ite_mem, univ_inter, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [F2.sign_add]
  ring

/-- **The squared Walsh transform takes two values:** `2^m |R|` and `0`. -/
theorem walsh_sq {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ reedMuller 2 m)
    (a : Fin m → ZMod 2) :
    walsh f a ^ 2 = 2 ^ m * #(radical f) ∨ walsh f a ^ 2 = 0 := by
  rw [walsh_sq_eq hf]
  rcases sum_radical f a with h | h
  · left
    rw [h]
  · right
    rw [h, mul_zero]

/-! ### Even rank -/

/-- An odd power of `2` is not a square. -/
theorem sq_ne_two_pow_odd (k : ℕ) (x : ℤ) : x ^ 2 ≠ 2 ^ (2 * k + 1) := by
  induction k generalizing x with
  | zero =>
    intro h
    rcases Int.even_or_odd x with ⟨y, rfl⟩ | hx
    · have h' : (4 : ℤ) * y ^ 2 = 2 := by
        rw [show 2 * 0 + 1 = 1 from rfl, pow_one] at h
        linear_combination h
      have : Even (1 : ℤ) := ⟨y ^ 2, by linarith⟩
      exact Int.not_even_one this
    · have := hx.pow (n := 2)
      rw [h] at this
      exact (Int.not_odd_iff_even.2 even_two) this
  | succ k ih =>
    intro h
    rcases Int.even_or_odd x with ⟨y, rfl⟩ | hx
    · refine ih y ?_
      have : (4 : ℤ) * y ^ 2 = 4 * 2 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add] at h
        linear_combination h
      linarith
    · have := hx.pow (n := 2)
      rw [h] at this
      exact (Int.not_odd_iff_even.2 ((Int.even_pow' (by omega)).2 even_two)) this

/-- **The radical has `2^s` elements, with `m - s` even.** -/
theorem card_radical {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ reedMuller 2 m) :
    ∃ s, s ≤ m ∧ Even (m + s) ∧ #(radical f) = 2 ^ s := by
  classical
  set N := #(radical f)
  set A := univ.filter fun a : Fin m → ZMod 2 => walsh f a ≠ 0
  have hpars := sum_walsh_sq f
  have hsum : ∑ a, walsh f a ^ 2 = #A * (2 ^ m * N) := by
    rw [← sum_filter_add_sum_filter_not univ fun a => walsh f a ≠ 0]
    have h0 : ∑ a ∈ univ.filter (fun a => ¬ walsh f a ≠ 0), walsh f a ^ 2 = 0 :=
      sum_eq_zero fun a ha => by
        simp only [mem_filter, mem_univ, true_and, not_not] at ha
        rw [ha]
        ring
    rw [h0, add_zero, sum_congr rfl fun a ha => ?_, sum_const, nsmul_eq_mul]
    rcases walsh_sq hf a with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) (mem_filter.1 ha).2
  have hAN : #A * N = 2 ^ m := by
    have : ((#A * N : ℕ) : ℤ) * 2 ^ m = (2 ^ m : ℕ) * 2 ^ m := by
      push_cast
      linear_combination hpars.symm.trans hsum |>.symm
    exact_mod_cast mul_right_cancel₀ (pow_ne_zero m (two_ne_zero : (2 : ℤ) ≠ 0)) this
  obtain ⟨s, hs, hN⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hAN)
  refine ⟨s, hs, ?_, hN⟩
  obtain ⟨a₀, ha₀⟩ : A.Nonempty := by
    rw [← card_pos]
    by_contra h
    simp only [not_lt, nonpos_iff_eq_zero] at h
    rw [h, zero_mul] at hAN
    exact absurd hAN.symm (pow_ne_zero _ two_ne_zero)
  have hN' : #(radical f) = 2 ^ s := hN
  have hW := walsh_sq hf a₀
  rcases hW with hW | hW
  · rw [hN'] at hW
    push_cast at hW
    rw [← pow_add] at hW
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨k, hk⟩ := hodd
    rw [hk] at hW
    exact sq_ne_two_pow_odd k _ hW
  · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hW) (mem_filter.1 ha₀).2

/-! ### The weights -/

/-- **Distances from a quadratic function to the affine functions.** For `f ∈ R(2, m)` there is
`h` with `2h ≤ m` such that `2 d(f, a · x + b) - 2^m ∈ {0, 2^{m-h}, -2^{m-h}}` for all `a, b`. -/
theorem two_mul_hammingDist {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ reedMuller 2 m) :
    ∃ h, 2 * h ≤ m ∧ ∀ (a : Fin m → ZMod 2) (b : ZMod 2),
      2 * (hammingDist f (fun x => a ⬝ᵥ x + b) : ℤ) = 2 ^ m ∨
      2 * (hammingDist f (fun x => a ⬝ᵥ x + b) : ℤ) = 2 ^ m + 2 ^ (m - h) ∨
      2 * (hammingDist f (fun x => a ⬝ᵥ x + b) : ℤ) = 2 ^ m - 2 ^ (m - h) := by
  obtain ⟨s, hs, ⟨k, hk⟩, hN⟩ := card_radical hf
  refine ⟨m - k, by omega, fun a b => ?_⟩
  have hmk : m - (m - k) = k := by omega
  rw [hmk, Bent.two_mul_hammingDist]
  have hW : walsh f a = 0 ∨ walsh f a = 2 ^ k ∨ walsh f a = -2 ^ k := by
    rcases walsh_sq hf a with h | h
    · right
      rw [hN] at h
      push_cast at h
      rw [← pow_add, hk, ← two_mul, pow_mul'] at h
      exact sq_eq_sq_iff_eq_or_eq_neg.1 h
    · left
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> rcases hW with hW | hW | hW <;>
    simp [hW]

/-- **The weights of `R(2, m)`:** `2^{m-1}` and `2^{m-1} ± 2^{m-1-h}` with `2h ≤ m`. -/
theorem two_mul_hammingNorm {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ reedMuller 2 m) :
    ∃ h, 2 * h ≤ m ∧ (2 * hammingNorm f = 2 ^ m ∨ 2 * hammingNorm f = 2 ^ m + 2 ^ (m - h) ∨
      2 * hammingNorm f + 2 ^ (m - h) = 2 ^ m) := by
  obtain ⟨h, hh, hd⟩ := two_mul_hammingDist hf
  refine ⟨h, hh, ?_⟩
  have e : (fun x : Fin m → ZMod 2 => (0 : Fin m → ZMod 2) ⬝ᵥ x + 0) = 0 := by
    funext x
    simp
  have := hd 0 0
  rw [e, hammingDist_zero_right] at this
  zify
  omega

end ReedMuller.Quadratic
