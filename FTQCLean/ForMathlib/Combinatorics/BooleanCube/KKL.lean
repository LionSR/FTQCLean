/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.Bonami
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field

/-!
# The Kahn–Kalai–Linial theorem

For a Boolean function `f : {0,1}ⁿ → {±1}`, the *influence* of coordinate `i` is the probability
that flipping `xᵢ` changes `f(x)`.

**Theorem** (`KKL.exists_inf_ge`; Kahn, Kalai and Linial 1988). Some coordinate has influence
at least `Var[f] · log n / (16 n)`.

For a balanced function this is a `log n` factor above the trivial bound `1/n` coming from the
Poincaré inequality `Var f ≤ ∑ᵢ Infᵢ f` (`KKL.var_le_totalInf`). This is the basis of the theory
of sharp thresholds and of the impossibility of collective coin flipping with a small coalition.

## Proof (via Bonami's lemma)

We set up Fourier analysis on the cube with the Walsh characters of
`FTQCLean.ForMathlib.Combinatorics.BooleanCube.Bonami`: inversion, Parseval, and the Laplacian
`Lᵢf(x) = (f(x) - f(x ⊕ eᵢ))/2 = ∑_{S ∋ i} f̂(S) χ_S(x)`. Then
`Infᵢ f = 𝔼[(Lᵢf)²] = ∑_{S ∋ i} f̂(S)²`.

* **Low-degree influence** (`KKL.lowInf_sq_le`, from `Level.weight_sq_le`). For Boolean `f`, `Lᵢf`
  takes values in `{-1, 0, 1}` and `Infᵢ = P(Lᵢf ≠ 0)`. Let `g` be the degree-`≤ d` truncation of
  `Lᵢf`. Then `𝔼 g² = 𝔼[g Lᵢf]`. Two applications of Cauchy–Schwarz on the support of `Lᵢf`,
  together with Bonami's lemma `𝔼 g⁴ ≤ 9^d (𝔼 g²)²`, give `(𝔼 g²)² ≤ 9^d Infᵢ³`. That is, `∑_{S ∋
  i, |S| ≤ d} f̂(S)² ≤ 3^d Infᵢ^{3/2}`.
* **Splitting the spectrum** (`KKL.var_le`). If every influence is at most `δ`, then for each
  `d`, `Var f ≤ 3^d √δ · I[f] + I[f]/(d+1)`. The high levels cost `I[f]/(d+1)`.
* **Total influence** (`KKL.totalInf_ge`). Choosing `d ≈ log(1/δ)/(4 log 3)` gives
  `I[f] ≥ Var f · log(1/δ) / 8`.
* Finally compare with `I[f] ≤ n max_i Infᵢ`.

## References

* J. Kahn, G. Kalai and N. Linial, *The influence of variables on Boolean functions*,
  FOCS (1988).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §9.6.
-/

open Finset Real Bonami

namespace KKL

variable {n : ℕ}

/-- The all-`false` point (the empty set). -/
def zero : Fin n → Bool := fun _ => false

theorem χ_comm (y x : Fin n → Bool) : χ y x = χ x y := by
  simp only [χ, Bool.and_comm]

theorem χ_mul (y z x : Fin n → Bool) : χ y x * χ z x = χ (fun i => xor (y i) (z i)) x := by
  simp only [χ, ← prod_mul_distrib]
  have key : ∀ a b c : Bool, ((if (a && c) = true then (-1 : ℝ) else 1) *
      if (b && c) = true then -1 else 1) = if ((xor a b) && c) = true then -1 else 1 := by
    intro a b c; cases a <;> cases b <;> cases c <;> norm_num
  exact prod_congr rfl fun i _ => key _ _ _

theorem cons_eq_zero_iff (a : Bool) (y : Fin n → Bool) :
    (Fin.cons a y : Fin (n + 1) → Bool) = zero ↔ a = false ∧ y = zero := by
  have : (zero : Fin (n + 1) → Bool) = Fin.cons false zero := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [this]
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, funext fun i => by simpa using congrFun h i.succ⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Orthogonality**: `∑ₓ χ_y(x) = 2ⁿ [y = 0]`. -/
theorem sum_χ : ∀ {n : ℕ} (y : Fin n → Bool), ∑ x, χ y x = if y = zero then 2 ^ n else 0
  | 0, y => by
    have hy : y = zero := funext fun i => i.elim0
    simp [hy, χ]
  | n + 1, y => by
    rw [Bonami.sum_cons, ← Fin.cons_self_tail y]
    simp only [χ_cons, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul,
      cons_eq_zero_iff]
    cases y 0
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, true_and, ← two_mul, ← mul_sum,
        sum_χ (Fin.tail y)]
      split_ifs <;> ring
    · simp

theorem sum_χ_mul (y z : Fin n → Bool) : ∑ x, χ y x * χ z x = if y = z then 2 ^ n else 0 := by
  simp only [χ_mul, sum_χ]
  have : ((fun i => xor (y i) (z i)) = zero) ↔ y = z := by
    constructor
    · intro h
      funext i
      have := congrFun h i
      revert this
      cases y i <;> cases z i <;> simp [zero]
    · rintro rfl
      funext i
      simp [zero]
  simp only [this]

/-- The Fourier coefficient `f̂(y) = 𝔼ₓ f(x) χ_y(x)`. -/
noncomputable def fhat (f : (Fin n → Bool) → ℝ) (y : Fin n → Bool) : ℝ :=
  (∑ x, f x * χ y x) / 2 ^ n

/-- Coefficients of an explicit expansion. -/
theorem fhat_expand (c : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    fhat (fun x => ∑ z, c z * χ z x) y = c y := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [fhat, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, sum_χ_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte]
  field_simp

/-- **Fourier inversion**. -/
theorem inversion (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    ∑ y, fhat f y * χ y x = f x := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [fhat, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum]
  have : ∀ x', ∑ y, χ y x' * χ y x = if x' = x then 2 ^ n else 0 := fun x' => by
    simp only [χ_comm _ x', χ_comm _ x]
    exact sum_χ_mul x' x
  simp only [this, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  field_simp

/-- **Parseval's identity**. -/
theorem parseval (f g : (Fin n → Bool) → ℝ) :
    ∑ x, f x * g x = 2 ^ n * ∑ y, fhat f y * fhat g y := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  calc ∑ x, f x * g x = ∑ x, f x * ∑ y, fhat g y * χ y x := by simp only [inversion]
    _ = ∑ y, fhat g y * ∑ x, f x * χ y x := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    _ = ∑ y, fhat g y * (2 ^ n * fhat f y) :=
        sum_congr rfl fun y _ => by
          rw [show fhat f y = (∑ x, f x * χ y x) / 2 ^ n from rfl, mul_div_cancel₀ _ h2]
    _ = 2 ^ n * ∑ y, fhat f y * fhat g y := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring

/-- Flip the `i`-th coordinate. -/
def flip (i : Fin n) (x : Fin n → Bool) : Fin n → Bool := Function.update x i (!x i)

theorem flip_flip (i : Fin n) (x : Fin n → Bool) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, Function.update_of_ne h]

theorem sum_flip {M : Type*} [AddCommMonoid M] (i : Fin n) (F : (Fin n → Bool) → M) :
    ∑ x, F (flip i x) = ∑ x, F x :=
  Equiv.sum_comp (Function.Involutive.toPerm (flip i) (flip_flip i)) F

theorem χ_flip (i : Fin n) (y x : Fin n → Bool) :
    χ y (flip i x) = (if y i then -1 else 1) * χ y x := by
  simp only [χ]
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i (f := fun j =>
    if (y j && x j) = true then (-1 : ℝ) else 1)]
  have hrest : ∏ j ∈ {i}ᶜ, (if (y j && flip i x j) = true then (-1 : ℝ) else 1) =
      ∏ j ∈ {i}ᶜ, (if (y j && x j) = true then (-1 : ℝ) else 1) :=
    prod_congr rfl fun j hj => by
      rw [Finset.mem_compl, Finset.mem_singleton] at hj
      simp [flip, Function.update_of_ne hj]
  rw [hrest, ← mul_assoc]
  congr 1
  simp only [flip, Function.update_self]
  cases y i <;> cases x i <;> norm_num

/-- The Laplacian in direction `i`: `Lᵢf(x) = (f(x) - f(x ⊕ eᵢ))/2`. -/
noncomputable def lap (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (f x - f (flip i x)) / 2

/-- `Lᵢ` keeps exactly the Fourier coefficients of the sets containing `i`. -/
theorem fhat_lap (i : Fin n) (f : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    fhat (lap i f) y = if y i then fhat f y else 0 := by
  have hflip : ∑ x, f (flip i x) * χ y x = (if y i then -1 else 1) * ∑ x, f x * χ y x := by
    rw [← sum_flip i (fun x => f (flip i x) * χ y x)]
    simp only [flip_flip, χ_flip, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  simp only [fhat, lap, sub_div, sub_mul, sum_sub_distrib, div_mul_eq_mul_div, ← sum_div,
    hflip]
  split_ifs <;> ring

/-- The influence of coordinate `i`: `𝔼[(Lᵢf)²]`. For `±1`-valued `f` this is the probability
that flipping `xᵢ` changes `f(x)`. -/
noncomputable def inf (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ := (∑ x, lap i f x ^ 2) / 2 ^ n

theorem sum_sq_eq (f : (Fin n → Bool) → ℝ) : ∑ x, f x ^ 2 = 2 ^ n * ∑ y, fhat f y ^ 2 := by
  have := parseval f f
  simp only [← sq] at this
  exact this

theorem inf_eq (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    inf i f = ∑ y, if y i then fhat f y ^ 2 else 0 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [inf, sum_sq_eq, mul_div_cancel_left₀ _ h2]
  exact sum_congr rfl fun y _ => by rw [fhat_lap]; split_ifs <;> simp

/-- The total influence `I[f] = ∑ᵢ Infᵢ f`. -/
noncomputable def totalInf (f : (Fin n → Bool) → ℝ) : ℝ := ∑ i, inf i f

theorem totalInf_eq (f : (Fin n → Bool) → ℝ) :
    totalInf f = ∑ y, (wt y : ℝ) * fhat f y ^ 2 := by
  simp only [totalInf, inf_eq]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [wt, Fintype.trueSet, card_filter, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

/-- The variance `Var f = ∑_{S ≠ ∅} f̂(S)² = 𝔼 f² - (𝔼 f)²`. -/
noncomputable def var (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ y, if y = zero then 0 else fhat f y ^ 2

theorem wt_eq_zero_iff (y : Fin n → Bool) : wt y = 0 ↔ y = zero := by
  rw [wt, card_eq_zero, Fintype.trueSet, filter_eq_empty_iff]
  constructor
  · intro h; funext i; simpa [zero] using h (mem_univ i)
  · rintro rfl i _; simp [zero]

/-- **The Poincaré inequality** on the cube: `Var f ≤ I[f]`. -/
theorem var_le_totalInf (f : (Fin n → Bool) → ℝ) : var f ≤ totalInf f := by
  rw [var, totalInf_eq]
  refine sum_le_sum fun y _ => ?_
  split_ifs with h
  · positivity
  · have : 1 ≤ wt y := Nat.one_le_iff_ne_zero.2 fun h0 => h ((wt_eq_zero_iff y).1 h0)
    have : (1 : ℝ) ≤ wt y := by exact_mod_cast this
    nlinarith [sq_nonneg (fhat f y)]

/-- `f` takes values `±1`. -/
def IsBool (f : (Fin n → Bool) → ℝ) : Prop := ∀ x, f x = 1 ∨ f x = -1

theorem sum_fhat_sq {f : (Fin n → Bool) → ℝ} (hf : IsBool f) : ∑ y, fhat f y ^ 2 = 1 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h := sum_sq_eq f
  have : ∑ x, f x ^ 2 = 2 ^ n := by
    rw [sum_congr rfl fun x _ => show f x ^ 2 = 1 by rcases hf x with h | h <;> rw [h] <;> norm_num]
    simp
  rw [this] at h
  field_simp at h
  linarith

theorem var_le_one {f : (Fin n → Bool) → ℝ} (hf : IsBool f) : var f ≤ 1 := by
  rw [← sum_fhat_sq hf, var]
  exact sum_le_sum fun y _ => by split_ifs <;> simp [sq_nonneg]

theorem lap_cases {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (i : Fin n) (x : Fin n → Bool) :
    lap i f x = 0 ∨ lap i f x = 1 ∨ lap i f x = -1 := by
  unfold lap
  rcases hf x with h1 | h1 <;> rcases hf (flip i x) with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- The degree-`≤ d` truncation of `h`. -/
noncomputable def trunc (d : ℕ) (h : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ y, (if wt y ≤ d then fhat h y else 0) * χ y x

theorem isDeg_trunc (d : ℕ) (h : (Fin n → Bool) → ℝ) : IsDeg d (trunc d h) :=
  ⟨fun y => if wt y ≤ d then fhat h y else 0, fun y hy => by simp [not_le.2 hy],
    fun _ => rfl⟩

theorem fhat_trunc (d : ℕ) (h : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    fhat (trunc d h) y = if wt y ≤ d then fhat h y else 0 :=
  fhat_expand _ y

end KKL

namespace Level

open KKL

variable {n : ℕ}

/-- The Fourier weight up to degree `d`. -/
noncomputable def weight (d : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ y, if wt y ≤ d then fhat f y ^ 2 else 0

theorem weight_nonneg (d : ℕ) (f : (Fin n → Bool) → ℝ) : 0 ≤ weight d f :=
  sum_nonneg fun y _ => by split_ifs <;> simp [sq_nonneg]

/-- **Low-degree weight of a `{0, ±1}`-valued function**: `W^{≤d}[f]² ≤ 9^d 𝔼[f²]³`. -/
theorem weight_sq_le {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1 ∨ f x = -1)
    (d : ℕ) : weight d f ^ 2 ≤ 9 ^ d * expect (fun x => f x ^ 2) ^ 3 := by
  set L := f
  set g := trunc d L
  set N : ℝ := 2 ^ n
  have hN : 0 < N := by positivity
  set W := weight d f
  set I := expect (fun x => f x ^ 2)
  have hfg : ∀ y, fhat g y = if wt y ≤ d then fhat f y else 0 := fun y => by
    simp only [g, fhat_trunc, L]
  have hS : ∑ x, g x ^ 2 = N * W := by
    rw [sum_sq_eq]
    congr 1
    exact sum_congr rfl fun y _ => by rw [hfg]; split_ifs <;> simp
  have hgL : ∑ x, g x * L x = N * W := by
    rw [parseval]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [hfg]
    by_cases h2 : wt y ≤ d <;> simp [h2, sq, L]
  have hV : ∑ x, L x ^ 2 = N * I := by
    simp only [I, Bonami.expect, L]
    rw [mul_div_cancel₀ _ hN.ne']
  have hL4 : ∀ x, L x ^ 4 = L x ^ 2 := fun x => by
    rcases hf x with h | h | h <;> simp only [L, h] <;> norm_num
  have hLabs : ∀ x, |L x| = L x ^ 2 := fun x => by
    rcases hf x with h | h | h <;> simp [L, h]
  have h1 : N * W ≤ ∑ x, |g x| * L x ^ 2 := by
    rw [← hgL]
    refine sum_le_sum fun x _ => ?_
    rw [← hLabs, ← abs_mul]
    exact le_abs_self _
  have h2 : (∑ x, |g x| * L x ^ 2) ^ 2 ≤ (∑ x, g x ^ 2 * L x ^ 2) * ∑ x, L x ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun x => |g x| * L x) L
    simp only [mul_pow, sq_abs] at this
    calc (∑ x, |g x| * L x ^ 2) ^ 2 = (∑ x, |g x| * L x * L x) ^ 2 := by
          congr 1; exact sum_congr rfl fun x _ => by ring
      _ ≤ _ := this
  have h3 : (∑ x, g x ^ 2 * L x ^ 2) ^ 2 ≤ (∑ x, g x ^ 4) * ∑ x, L x ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun x => g x ^ 2) (fun x => L x ^ 2)
    simp only [← pow_mul, Nat.reduceMul] at this
    calc (∑ x, g x ^ 2 * L x ^ 2) ^ 2 ≤ (∑ x, g x ^ 4) * ∑ x, L x ^ 4 := this
      _ = _ := by simp only [hL4]
  have h4 := bonami_sum (isDeg_trunc d L)
  rw [hS] at h4
  change N * ∑ x, g x ^ 4 ≤ 9 ^ d * (N * W) ^ 2 at h4
  rw [hV] at h2 h3
  have hW0 : 0 ≤ W := weight_nonneg d f
  have hI0 : 0 ≤ I := div_nonneg (sum_nonneg fun x _ => sq_nonneg _) hN.le
  have hU0 : 0 ≤ ∑ x, g x ^ 2 * L x ^ 2 := sum_nonneg fun x _ => by positivity
  have h5 : (N * W) ^ 4 ≤ (∑ x, g x ^ 4) * (N * I) ^ 3 := by
    have hS2 : (N * W) ^ 2 ≤ (∑ x, g x ^ 2 * L x ^ 2) * (N * I) :=
      (pow_le_pow_left₀ (by positivity) h1 2).trans h2
    calc (N * W) ^ 4 = ((N * W) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ x, g x ^ 2 * L x ^ 2) * (N * I)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hS2 2
      _ = (∑ x, g x ^ 2 * L x ^ 2) ^ 2 * (N * I) ^ 2 := by ring
      _ ≤ ((∑ x, g x ^ 4) * (N * I)) * (N * I) ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  have h6 : N * (N * W) ^ 4 ≤ 9 ^ d * (N * W) ^ 2 * (N * I) ^ 3 := by
    calc N * (N * W) ^ 4 ≤ N * ((∑ x, g x ^ 4) * (N * I) ^ 3) :=
          mul_le_mul_of_nonneg_left h5 hN.le
      _ = (N * ∑ x, g x ^ 4) * (N * I) ^ 3 := by ring
      _ ≤ (9 ^ d * (N * W) ^ 2) * (N * I) ^ 3 :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  rcases hW0.eq_or_lt with hW | hW
  · rw [← hW, sq, zero_mul]; positivity
  · have hpos : 0 < N ^ 5 * W ^ 2 := by positivity
    have : N ^ 5 * W ^ 2 * W ^ 2 ≤ N ^ 5 * W ^ 2 * (9 ^ d * I ^ 3) := by
      have := h6
      ring_nf at this ⊢
      linarith
    exact le_of_mul_le_mul_left this hpos

end Level

namespace KKL

variable {n : ℕ}

/-- The low-degree part of the influence: `∑_{S ∋ i, |S| ≤ d} f̂(S)²`. -/
noncomputable def lowInf (i : Fin n) (d : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ y, if y i = true ∧ wt y ≤ d then fhat f y ^ 2 else 0

theorem lowInf_nonneg (i : Fin n) (d : ℕ) (f : (Fin n → Bool) → ℝ) : 0 ≤ lowInf i d f :=
  sum_nonneg fun y _ => by split_ifs <;> simp [sq_nonneg]

theorem inf_nonneg (i : Fin n) (f : (Fin n → Bool) → ℝ) : 0 ≤ inf i f :=
  div_nonneg (sum_nonneg fun x _ => sq_nonneg _) (by positivity)

/-- **Low-degree influences are small** (via Bonami's lemma): for `±1`-valued `f`,
`(∑_{S ∋ i, |S| ≤ d} f̂(S)²)² ≤ 9^d Infᵢ(f)³`. -/
theorem lowInf_sq_le {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (i : Fin n) (d : ℕ) :
    lowInf i d f ^ 2 ≤ 9 ^ d * inf i f ^ 3 := by
  have h := Level.weight_sq_le (lap_cases hf i) d
  have hW : Level.weight d (lap i f) = lowInf i d f := sum_congr rfl fun y _ => by
    rw [fhat_lap]
    by_cases h1 : y i = true <;> by_cases h2 : wt y ≤ d <;> simp [h1, h2]
  rwa [hW] at h

theorem lowInf_le {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (i : Fin n) (d : ℕ) {δ : ℝ}
    (hδ : inf i f ≤ δ) : lowInf i d f ≤ 3 ^ d * √δ * inf i f := by
  have hI0 := inf_nonneg i f
  have hδ0 : 0 ≤ δ := hI0.trans hδ
  have h := lowInf_sq_le hf i d
  have hsq : lowInf i d f ^ 2 ≤ (3 ^ d * √δ * inf i f) ^ 2 := by
    calc lowInf i d f ^ 2 ≤ 9 ^ d * inf i f ^ 3 := h
      _ ≤ 9 ^ d * (δ * inf i f ^ 2) := by
          have : inf i f ^ 3 ≤ δ * inf i f ^ 2 := by
            rw [pow_succ', mul_comm (inf i f)]
            nlinarith [sq_nonneg (inf i f)]
          gcongr
      _ = (3 ^ d * √δ * inf i f) ^ 2 := by
          have h9 : (9 : ℝ) ^ d = (3 ^ d) ^ 2 := by
            rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
          rw [h9, mul_pow, mul_pow, sq_sqrt hδ0]
          ring
  exact (pow_le_pow_iff_left₀ (lowInf_nonneg i d f) (by positivity) two_ne_zero).1 hsq

/-- **Splitting the spectrum**: if every influence is at most `δ`, then for every level `d`,
`Var f ≤ 3^d √δ I[f] + I[f]/(d+1)`. -/
theorem var_le {f : (Fin n → Bool) → ℝ} (hf : IsBool f) {δ : ℝ} (hδ : ∀ i, inf i f ≤ δ)
    (d : ℕ) : var f ≤ 3 ^ d * √δ * totalInf f + totalInf f / (d + 1) := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hterm : ∀ y : Fin n → Bool, (if y = zero then 0 else fhat f y ^ 2) ≤
      (if wt y ≤ d then (wt y : ℝ) * fhat f y ^ 2 else 0) + (wt y : ℝ) * fhat f y ^ 2 / (d + 1) :=
    fun y => by
      have hf2 := sq_nonneg (fhat f y)
      have hw0 : (0 : ℝ) ≤ wt y := Nat.cast_nonneg _
      by_cases h0 : y = zero <;> by_cases h1 : wt y ≤ d <;>
        simp only [h0, h1, ↓reduceIte, zero_add]
      · positivity
      · positivity
      · have : (1 : ℝ) ≤ wt y := by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => h0 ((wt_eq_zero_iff y).1 h)
        have : 0 ≤ (wt y : ℝ) * fhat f y ^ 2 / (d + 1) := by positivity
        nlinarith
      · have : (d : ℝ) + 1 ≤ wt y := by exact_mod_cast not_le.1 h1
        rw [le_div_iff₀ hd]
        nlinarith
  have hlow : ∑ y, (if wt y ≤ d then (wt y : ℝ) * fhat f y ^ 2 else 0) = ∑ i, lowInf i d f := by
    simp only [lowInf]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with h
    · have hw : (wt y : ℝ) = ∑ i, if y i = true then 1 else 0 := by
        rw [wt, Fintype.trueSet, card_filter, Nat.cast_sum]; simp
      rw [hw, sum_mul]
      exact sum_congr rfl fun i _ => by by_cases hi : y i = true <;> simp [hi, h]
    · exact (sum_eq_zero fun i _ => by simp [h]).symm
  calc var f ≤ ∑ y, ((if wt y ≤ d then (wt y : ℝ) * fhat f y ^ 2 else 0) +
        (wt y : ℝ) * fhat f y ^ 2 / (d + 1)) := sum_le_sum fun y _ => hterm y
    _ = ∑ i, lowInf i d f + totalInf f / (d + 1) := by
        rw [sum_add_distrib, hlow, totalInf_eq, sum_div]
    _ ≤ ∑ i, 3 ^ d * √δ * inf i f + totalInf f / (d + 1) := by
        gcongr with i
        exact lowInf_le hf i d (hδ i)
    _ = 3 ^ d * √δ * totalInf f + totalInf f / (d + 1) := by
        rw [← mul_sum]; rfl

theorem totalInf_nonneg (f : (Fin n → Bool) → ℝ) : 0 ≤ totalInf f :=
  sum_nonneg fun i _ => inf_nonneg i f

theorem var_nonneg (f : (Fin n → Bool) → ℝ) : 0 ≤ var f :=
  sum_nonneg fun y _ => by split_ifs <;> simp [sq_nonneg]

theorem log_three_le : log 3 ≤ 5 / 4 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 4 by norm_num)
  linarith

/-- The level choice of KKL: for `δ ∈ (0, 1)` with `L = log(1/δ)`, some level `d` has
`3^d √δ ≤ 3/L` and `1/(d+1) ≤ 5/L`. -/
theorem exists_level {δ : ℝ} (hδ0 : 0 < δ) (hL : 0 < log (1 / δ)) :
    ∃ d : ℕ, 3 ^ d * √δ ≤ 3 / log (1 / δ) ∧ 1 / ((d : ℝ) + 1) ≤ 5 / log (1 / δ) := by
  set L := log (1 / δ)
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  set d := ⌊L / (4 * log 3)⌋₊
  have hd : (d : ℝ) ≤ L / (4 * log 3) := Nat.floor_le (by positivity)
  have hd1 : L / (4 * log 3) < d + 1 := Nat.lt_floor_add_one _
  have hδL : δ = exp (-L) := by
    rw [show -L = log δ by simp [L], exp_log hδ0]
  have h9 : (9 : ℝ) ^ d ≤ exp (L / 2) := by
    rw [← exp_log (show (0 : ℝ) < 9 ^ d by positivity), log_pow]
    refine exp_le_exp.2 ?_
    have : log (9 : ℝ) = 2 * log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; norm_num
    rw [this]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * log 3)).1 hd
    nlinarith
  have hexp : L ^ 2 / 8 ≤ exp (L / 2) := by
    have := quadratic_le_exp_of_nonneg (show 0 ≤ L / 2 by positivity)
    nlinarith
  refine ⟨d, ?_, ?_⟩
  · have hsq : (3 ^ d * √δ) ^ 2 ≤ (3 / L) ^ 2 := by
      rw [mul_pow, sq_sqrt hδ0.le, ← pow_mul, mul_comm d 2, pow_mul, div_pow]
      norm_num
      calc (9 : ℝ) ^ d * δ ≤ exp (L / 2) * exp (-L) := by
            rw [hδL]; exact mul_le_mul_of_nonneg_right h9 (exp_pos _).le
        _ = 1 / exp (L / 2) := by
            rw [eq_div_iff (exp_pos _).ne', mul_assoc, ← exp_add, ← exp_add]
            rw [show L / 2 + (-L + L / 2) = 0 by ring, exp_zero]
        _ ≤ 1 / (L ^ 2 / 8) := one_div_le_one_div_of_le (by positivity) hexp
        _ ≤ 9 / L ^ 2 := by rw [one_div_div]; gcongr; norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  · rw [div_le_div_iff₀ (by positivity) hL]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * log 3)).1 hd1
    nlinarith [log_three_le]

/-- **KKL, total influence form**: if every influence of a `±1`-valued `f` is at most
`δ ∈ (0, 1]`, then `Var f · log(1/δ) ≤ 8 I[f]`. -/
theorem totalInf_ge {f : (Fin n → Bool) → ℝ} (hf : IsBool f) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hδ : ∀ i, inf i f ≤ δ) : var f * log (1 / δ) ≤ 8 * totalInf f := by
  set L := log (1 / δ)
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hI := totalInf_nonneg f
  rcases hL0.eq_or_lt with hL | hL
  · rw [← hL, mul_zero]; positivity
  obtain ⟨d, hA, hB⟩ := exists_level hδ0 hL
  have hv := var_le hf hδ d
  have : var f ≤ 8 / L * totalInf f := by
    calc var f ≤ 3 ^ d * √δ * totalInf f + totalInf f / (d + 1) := hv
      _ = 3 ^ d * √δ * totalInf f + 1 / ((d : ℝ) + 1) * totalInf f := by ring
      _ ≤ 3 / L * totalInf f + 5 / L * totalInf f := by gcongr
      _ = 8 / L * totalInf f := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hL] at this
  linarith

/-- **The Kahn–Kalai–Linial theorem**: every `±1`-valued function on `{0,1}ⁿ` has a coordinate
with influence at least `Var f · log n / (16 n)`. -/
theorem exists_inf_ge {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (hn : 0 < n) :
    ∃ i, var f * log n ≤ 16 * n * inf i f := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => inf i f) univ_nonempty
  refine ⟨i, ?_⟩
  set δ := inf i f
  have hδ : ∀ j, inf j f ≤ δ := fun j => hi j (mem_univ j)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  have hv0 := var_nonneg f
  have hv1 := var_le_one hf
  have hIle : totalInf f ≤ n * δ := by
    calc totalInf f ≤ ∑ _j : Fin n, δ := sum_le_sum fun j _ => hδ j
      _ = n * δ := by simp
  rcases (inf_nonneg i f).eq_or_lt with h0 | h0
  · -- all influences vanish, so does the variance
    have hδ0 : δ = 0 := h0.symm
    have : var f ≤ 0 := (var_le_totalInf f).trans (hIle.trans (by rw [hδ0, mul_zero]))
    have : var f = 0 := le_antisymm this hv0
    rw [this, zero_mul, hδ0, mul_zero]
  by_cases hbig : 1 / √n ≤ δ
  · have hs : 0 < √(n : ℝ) := sqrt_pos.2 hn'
    have h1 : var f * log n ≤ 2 * √n := by
      calc var f * log n ≤ 1 * log n := mul_le_mul_of_nonneg_right hv1 hlogn
        _ ≤ 2 * √n := by
          have h := log_le_rpow_div hn'.le (show (0 : ℝ) < 1 / 2 by norm_num)
          rw [← sqrt_eq_rpow, div_div_eq_mul_div, div_one] at h
          linarith
    have h2 : 2 * √(n : ℝ) ≤ 16 * n * δ := by
      have : 16 * n * (1 / √(n : ℝ)) = 16 * √n := by
        field_simp
        rw [sq_sqrt hn'.le]
      have h3 : 16 * n * (1 / √(n : ℝ)) ≤ 16 * n * δ :=
        mul_le_mul_of_nonneg_left hbig (by positivity)
      linarith
    linarith
  · push Not at hbig
    have hδ1 : δ ≤ 1 := by
      have : 1 / √(n : ℝ) ≤ 1 := by
        rw [div_le_one (sqrt_pos.2 hn')]
        exact one_le_sqrt.2 (by exact_mod_cast hn)
      linarith
    have hk := totalInf_ge hf h0 hδ1 hδ
    have hlog : log n / 2 ≤ log (1 / δ) := by
      rw [← log_sqrt hn'.le]
      refine log_le_log (sqrt_pos.2 hn') ?_
      rw [lt_div_iff₀ (sqrt_pos.2 hn')] at hbig
      rw [le_div_iff₀ h0]
      linarith [mul_comm δ (√(n : ℝ))]
    have : var f * (log n / 2) ≤ var f * log (1 / δ) := mul_le_mul_of_nonneg_left hlog hv0
    nlinarith

end KKL
