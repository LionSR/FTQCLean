/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.MonotoneInfluence

/-!
# Arrow's theorem via Fourier analysis (Kalai)

There are three candidates `a, b, c` and `n` voters. Each voter ranks the candidates. The ranking
is recorded as three bits `(xᵢ, yᵢ, zᵢ)` = (`a` over `b`?, `b` over `c`?, `c` over `a`?), which
are *not all equal* for a transitive ranking. Society decides each pairwise contest with the
same rule `f : {0,1}ⁿ → {±1}`. A *Condorcet paradox* occurs when `f(x) = f(y) = f(z)`: then the
social preference is cyclic.

**Theorem** (`Arrow.paradox_eq`; Kalai 2002). If every voter independently picks a uniformly
random ranking, the probability of a paradox is
`1/4 + 3/4 ∑_S (-1/3)^{|S|} f̂(S)²`.

**Corollary** (`Arrow.arrow`, **Arrow's impossibility theorem** in this setting). If the
paradox never occurs, then `f` is a dictator or an anti-dictator: `f = ±χ_{{i}}` for some voter
`i`. With unanimity (`f(1, …, 1) = 1`) it is the dictatorship of voter `i`
(`Arrow.arrow_unanimous`).

**Proof.** For `±1` values, `1[a = b = c] = (1 + ab + bc + ca)/4`. The law of the profiles is
invariant under cyclic shifts of `(x, y, z)`, so the three pairwise correlations agree. In each
coordinate `(xᵢ, yᵢ)` the bits are unbiased with correlation `-1/3`. Expanding `f(x) f(y)` in
Walsh characters gives `𝔼 f(x) f(y) = ∑_S (-1/3)^{|S|} f̂(S)²`.

If the paradox probability is `0`, then `∑_S ((-1/3)^{|S|} + 1/3) f̂(S)² = 0`. Every term is
nonnegative and vanishes only at `|S| = 1`, so `f` is a combination of the characters `χ_{{i}}`.
Flipping `xᵢ` changes `f` by `2 f̂({i}) χ_{{i}}(x) ∈ {0, ±2}`, so every nonzero `f̂({i})` is
`±1`. Parseval then leaves exactly one.

## References

* G. Kalai, *A Fourier-theoretic perspective on the Condorcet paradox and Arrow's theorem*,
  Adv. in Appl. Math. 29 (2002).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §2.5.
-/

open Finset Real Bonami KKL

namespace Arrow

variable {n : ℕ}

/-- The law of one voter's three bits: uniform over the six transitive rankings. -/
noncomputable def w (a b c : Bool) : ℝ := if a = b ∧ b = c then 0 else 1 / 6

/-- The law of a profile. -/
noncomputable def W (x y z : Fin n → Bool) : ℝ := ∏ i, w (x i) (y i) (z i)

theorem w_cyc (a b c : Bool) : w a b c = w c a b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem W_cyc (x y z : Fin n → Bool) : W x y z = W z x y :=
  prod_congr rfl fun _ _ => w_cyc _ _ _

/-- The probability of a Condorcet paradox. -/
noncomputable def paradox (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, W x y z * (if f x = f y ∧ f y = f z then 1 else 0)

/-- The noise stability at correlation `-1/3`. -/
noncomputable def stab (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S, (-1 / 3 : ℝ) ^ wt S * fhat f S ^ 2

/-- Products of coordinatewise functions of pairs factor. -/
theorem sum_pair_prod (g : Fin n → Bool → Bool → ℝ) :
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∏ i, g i (x i) (y i) = ∏ i, ∑ a, ∑ b, g i a b := by
  classical
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum (fun i b => g i (x i) b)]

/-- Summing out the third bit: `(xᵢ, yᵢ)` has law `ρ`. -/
noncomputable def ρ (a b : Bool) : ℝ := if a = b then 1 / 6 else 1 / 3

theorem sum_W_z (x y : Fin n → Bool) : ∑ z, W x y z = ∏ i, ρ (x i) (y i) := by
  classical
  simp only [W]
  rw [← Fintype.prod_sum (fun i c => w (x i) (y i) c)]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> norm_num [w, ρ]

/-- The correlation kernel: `∑_{x,y} ρ(x,y) χ_S(x) χ_T(y) = [S = T] (-1/3)^{|S|}`. -/
theorem kernel (S T : Fin n → Bool) :
    ∑ x, ∑ y, (∏ i, ρ (x i) (y i)) * (χ S x * χ T y) =
      if S = T then (-1 / 3 : ℝ) ^ wt S else 0 := by
  classical
  have : ∀ x y : Fin n → Bool, (∏ i, ρ (x i) (y i)) * (χ S x * χ T y) =
      ∏ i, (ρ (x i) (y i) * ((if S i && x i then -1 else 1) * if T i && y i then -1 else 1)) :=
    fun x y => by simp only [χ, prod_mul_distrib]
  simp only [this]
  rw [sum_pair_prod (fun i a b => ρ a b * ((if S i && a then (-1 : ℝ) else 1) *
    if T i && b then -1 else 1))]
  have hk : ∀ i, ∑ a, ∑ b, ρ a b * ((if S i && a then (-1 : ℝ) else 1) *
      if T i && b then -1 else 1) =
      if S i = T i then (if S i then -1 / 3 else 1) else 0 := fun i => by
    cases S i <;> cases T i <;> norm_num [ρ]
  simp only [hk]
  split_ifs with hST
  · subst hST
    simp only [↓reduceIte]
    rw [prod_ite, prod_const, prod_const_one, mul_one, wt]
  · obtain ⟨i, hi⟩ : ∃ i, S i ≠ T i := by
      by_contra h; push Not at h; exact hST (funext h)
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- **The pairwise correlation**: `𝔼 f(x) f(y) = ∑_S (-1/3)^{|S|} f̂(S)²`. -/
theorem corr_eq (f : (Fin n → Bool) → ℝ) :
    ∑ x, ∑ y, ∑ z, W x y z * (f x * f y) = stab f := by
  have h1 : ∀ x y, ∑ z, W x y z * (f x * f y) = (∏ i, ρ (x i) (y i)) * (f x * f y) :=
    fun x y => by rw [← sum_mul, sum_W_z]
  simp only [h1]
  have hexp : ∀ x y, f x * f y = ∑ S, ∑ T, fhat f S * fhat f T * (χ S x * χ T y) :=
    fun x y => by
      conv_lhs => rw [← inversion f x, ← inversion f y]
      rw [sum_mul_sum]
      exact sum_congr rfl fun S _ => sum_congr rfl fun T _ => by ring
  simp only [hexp, mul_sum]
  have swap : ∀ G : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → ℝ,
      ∑ x, ∑ y, ∑ S, ∑ T, G x y S T = ∑ S, ∑ T, ∑ x, ∑ y, G x y S T := fun G => by
    calc _ = ∑ x, ∑ S, ∑ y, ∑ T, G x y S T := sum_congr rfl fun x _ => sum_comm
      _ = ∑ x, ∑ S, ∑ T, ∑ y, G x y S T :=
          sum_congr rfl fun x _ => sum_congr rfl fun S _ => sum_comm
      _ = ∑ S, ∑ x, ∑ T, ∑ y, G x y S T := sum_comm
      _ = _ := sum_congr rfl fun S _ => sum_comm
  rw [swap]
  calc ∑ S, ∑ T, ∑ x, ∑ y, (∏ i, ρ (x i) (y i)) * (fhat f S * fhat f T * (χ S x * χ T y))
      = ∑ S, ∑ T, fhat f S * fhat f T *
          ∑ x, ∑ y, (∏ i, ρ (x i) (y i)) * (χ S x * χ T y) := by
        simp only [mul_sum]
        exact sum_congr rfl fun S _ => sum_congr rfl fun T _ => sum_congr rfl fun x _ =>
          sum_congr rfl fun y _ => by ring
      _ = stab f := by
        simp only [kernel, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, stab]
        exact sum_congr rfl fun S _ => by ring

theorem sum_W : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z, W x y z = 1 := by
  simp only [sum_W_z, sum_pair_prod]
  exact prod_eq_one fun i _ => by norm_num [ρ]

/-- **Kalai's formula** for the probability of a Condorcet paradox. -/
theorem paradox_eq {f : (Fin n → Bool) → ℝ} (hf : IsBool f) :
    paradox f = 1 / 4 + 3 / 4 * stab f := by
  have hind : ∀ x y z, (if f x = f y ∧ f y = f z then (1 : ℝ) else 0) =
      (1 + f x * f y + f y * f z + f z * f x) / 4 := fun x y z => by
    rcases hf x with hx | hx <;> rcases hf y with hy | hy <;> rcases hf z with hz | hz <;>
      simp [hx, hy, hz] <;> norm_num
  -- the three pairwise correlations agree by cyclic symmetry
  have hyz : ∑ x, ∑ y, ∑ z, W x y z * (f y * f z) = stab f := by
    rw [← corr_eq f]
    calc ∑ x, ∑ y, ∑ z, W x y z * (f y * f z) = ∑ y, ∑ z, ∑ x, W x y z * (f y * f z) := by
          rw [sum_comm]; exact sum_congr rfl fun y _ => sum_comm
      _ = _ := sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun x _ => by
          rw [W_cyc y z x]
  have hzx : ∑ x, ∑ y, ∑ z, W x y z * (f z * f x) = stab f := by
    rw [← corr_eq f]
    calc ∑ x, ∑ y, ∑ z, W x y z * (f z * f x) = ∑ x, ∑ z, ∑ y, W x y z * (f z * f x) :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ z, ∑ x, ∑ y, W x y z * (f z * f x) := sum_comm
      _ = _ := sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
          rw [W_cyc x y z]
  simp only [paradox, hind, mul_div_assoc', ← sum_div, mul_add, sum_add_distrib, mul_one]
  rw [sum_W, corr_eq, hyz, hzx]
  ring


/-- A set of size one is a singleton. -/
theorem eq_single_of_wt {S : Fin n → Bool} (hS : wt S = 1) : ∃ i, S = single i := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hS
  refine ⟨a, funext fun j => ?_⟩
  have := congrArg (j ∈ ·) ha
  simp only [mem_filter, mem_univ, true_and, mem_singleton, eq_iff_iff] at this
  simp only [single]
  by_cases hj : j = a
  · subst hj
    simpa using this.mpr rfl
  · simpa [hj] using mt this.mp hj

/-- `(-1/3)^k ≥ -1/3`, with equality only at `k = 1`. -/
theorem pow_third (k : ℕ) (hk : k ≠ 1) : -1 / 3 < (-1 / 3 : ℝ) ^ k := by
  rcases k with _ | _ | k
  · norm_num
  · exact absurd rfl hk
  · have h1 : |(-1 / 3 : ℝ) ^ (k + 2)| ≤ 1 / 9 := by
      rw [abs_pow, show |(-1 / 3 : ℝ)| = 1 / 3 by norm_num, pow_add]
      have : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have := neg_abs_le ((-1 / 3 : ℝ) ^ (k + 2))
    linarith

theorem pow_third_ge (k : ℕ) : -1 / 3 ≤ (-1 / 3 : ℝ) ^ k := by
  by_cases hk : k = 1
  · simp [hk]
  · have := pow_third k hk
    linarith

/-- **Arrow's theorem** (Kalai's proof): a rule that never produces a Condorcet paradox is a
dictator or an anti-dictator. -/
theorem arrow {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (h : paradox f = 0) :
    ∃ i, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ x, f x = c * χ (single i) x := by
  have hstab : stab f = -1 / 3 := by
    have := paradox_eq hf
    linarith
  have hsum : ∑ S, ((-1 / 3 : ℝ) ^ wt S + 1 / 3) * fhat f S ^ 2 = 0 := by
    have : ∑ S, ((-1 / 3 : ℝ) ^ wt S + 1 / 3) * fhat f S ^ 2 =
        stab f + 1 / 3 * ∑ S, fhat f S ^ 2 := by
      simp only [stab, add_mul, sum_add_distrib, mul_sum]
    rw [this, hstab, sum_fhat_sq hf]
    norm_num
  have hzero : ∀ S, wt S ≠ 1 → fhat f S = 0 := by
    intro S hS
    have hnn : ∀ T ∈ (univ : Finset (Fin n → Bool)),
        0 ≤ ((-1 / 3 : ℝ) ^ wt T + 1 / 3) * fhat f T ^ 2 := fun T _ => by
      have := pow_third_ge (wt T)
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have h0 := (sum_eq_zero_iff_of_nonneg hnn).mp hsum S (mem_univ _)
    have hpos : 0 < (-1 / 3 : ℝ) ^ wt S + 1 / 3 := by
      have := pow_third (wt S) hS
      linarith
    have : fhat f S ^ 2 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hpos.ne'
      · exact h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- the value of `Lᵢ f` at the origin is `f̂({i})`
  have hlap : ∀ i, lap i f zero = fhat f (single i) := by
    intro i
    rw [← inversion (lap i f) zero, sum_eq_single (single i)]
    · simp [fhat_lap, single, χ, zero]
    · intro S _ hS
      rw [fhat_lap]
      split_ifs with hi
      · by_cases hw : wt S = 1
        · obtain ⟨j, rfl⟩ := eq_single_of_wt hw
          have : i = j := by simpa [single] using hi
          exact absurd (by rw [this]) hS
        · rw [hzero S hw, zero_mul]
      · rw [zero_mul]
    · simp
  -- some coefficient is nonzero, and it lives on a singleton
  obtain ⟨S, hS⟩ : ∃ S, fhat f S ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have := sum_fhat_sq hf
    simp [hall] at this
  obtain ⟨i, rfl⟩ := eq_single_of_wt (by_contra fun hw => hS (hzero S hw))
  have hc : fhat f (single i) = 1 ∨ fhat f (single i) = -1 := by
    rcases lap_cases hf i zero with h | h | h <;> rw [hlap] at h
    · exact absurd h hS
    · exact Or.inl h
    · exact Or.inr h
  have hsq : fhat f (single i) ^ 2 = 1 := by rcases hc with h | h <;> rw [h] <;> norm_num
  have hrest : ∀ T ≠ single i, fhat f T = 0 := by
    have h1 := sum_fhat_sq hf
    rw [← add_sum_erase _ _ (mem_univ (single i)), hsq, add_eq_left] at h1
    intro T hT
    have := (sum_eq_zero_iff_of_nonneg fun T _ => sq_nonneg (fhat f T)).mp h1 T
      (mem_erase.mpr ⟨hT, mem_univ _⟩)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  refine ⟨i, fhat f (single i), hc, fun x => ?_⟩
  rw [← inversion f x, sum_eq_single (single i)]
  · intro T _ hT
    rw [hrest T hT, zero_mul]
  · simp

/-- **Arrow's theorem** with unanimity: if society agrees with unanimous voters and never
produces a Condorcet paradox, then some voter `i` is a dictator. -/
theorem arrow_unanimous {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (h : paradox f = 0)
    (hu : f (fun _ => true) = 1) : ∃ i, ∀ x, f x = if x i then 1 else -1 := by
  obtain ⟨i, c, hc, hfx⟩ := arrow hf h
  have : c = -1 := by
    have := hfx (fun _ => true)
    rw [hu, χ_single] at this
    simp only [↓reduceIte] at this
    linarith
  refine ⟨i, fun x => ?_⟩
  rw [hfx, χ_single, this]
  split_ifs <;> norm_num

end Arrow
