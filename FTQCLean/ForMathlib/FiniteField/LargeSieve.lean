/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.PolyaVinogradov

/-!
# The large sieve inequality

For points `x_r` (`r ∈ P`) that are `δ`-separated modulo `1` and any coefficients `a_n`,

`∑_r |∑_{n < N} a_n e(n x_r)|² ≤ (N + H_R / δ) ∑_{n < N} |a_n|²`, with `R = #P`, `H_R ≤ 1 + log R`.

This is the large sieve with a logarithmic loss (in the spirit of Rényi and Roth; Selberg and
Montgomery–Vaughan later removed the logarithm). Applied to the Farey fractions `a/q`,
`q ≤ Q`, which are `1/Q²`-separated, it gives
`∑_{q ≤ Q} ∑_{(a, q) = 1} |∑_{n < N} a_n e(an/q)|² ≤ (N + Q²(1 + 2 log Q)) ∑ |a_n|²`.

## Proof

* **Duality.** With `c_r = conj S(x_r)`, `T = ∑_r |S(x_r)|² = ∑_n a_n ∑_r c_r e(n x_r)`, so by
  Cauchy–Schwarz `T² ≤ (∑ |a_n|²) · ∑_n |∑_r c_r e(n x_r)|²`, and it suffices to bound the dual
  sum by `(N + H_R/δ) ∑ |c_r|² = (N + H_R/δ) T`.
* **Dual sum.** Expanding the square, `∑_n |∑_r c_r e(n x_r)|² = ∑_{r, s} c_r conj c_s G(x_r - x_s)`
  with `G(θ) = ∑_{n < N} e(nθ)`. The diagonal gives `N ∑ |c_r|²`; off the diagonal
  `|G(θ)| ≤ 1/(2‖θ‖)` (geometric sum and `|e(θ) - 1| = 2|sin πθ| ≥ 4‖θ‖`), and
  `|c_r c_s| ≤ (|c_r|² + |c_s|²)/2` reduces everything to the row sums `∑_{s ≠ r} 1/‖x_r - x_s‖`.
* **Row sums.** Lifting `x_s - x_r` to `(-1/2, 1/2]`, the positive and the negative lifts form
  `δ`-separated families of reals at distance `≥ δ` from `0`; by a packing argument the `k`-th
  smallest is `≥ kδ`, so each half contributes at most `H_R / δ`.

## Main results

* `LargeSieve.card_le_of_separated`: packing of `δ`-separated reals in an interval.
* `LargeSieve.dual_le`: the dual inequality.
* `LargeSieve.large_sieve`: the large sieve inequality.
* `LargeSieve.farey_separated`, `LargeSieve.large_sieve_farey`: the Farey-fraction version.
-/

open Finset Complex ComplexConjugate

namespace LargeSieve

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)

/-- Distance from `x` to the nearest integer. -/
noncomputable def cdist (x : ℝ) : ℝ := |x - round x|

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, e, e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_nsmul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, e_add, ih, pow_succ]

lemma e_neg (x : ℝ) : e (-x) = conj (e x) := by
  rw [e, e, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma cdist_nonneg (x : ℝ) : 0 ≤ cdist x := abs_nonneg _

lemma cdist_le_half (x : ℝ) : cdist x ≤ 1 / 2 := abs_sub_round x

lemma cdist_le (x : ℝ) (z : ℤ) : cdist x ≤ |x - z| := round_le x z

lemma cdist_neg (x : ℝ) : cdist (-x) = cdist x := by
  apply le_antisymm
  · have := cdist_le (-x) (-round x)
    rw [Int.cast_neg, ← neg_sub', abs_neg] at this
    simpa [cdist, abs_sub_comm] using this
  · have := cdist_le x (-round (-x))
    rw [Int.cast_neg, sub_neg_eq_add] at this
    have e2 : x + (round (-x) : ℝ) = -(-x - round (-x)) := by ring
    rw [e2, abs_neg] at this
    exact this

lemma cdist_sub_comm (x y : ℝ) : cdist (x - y) = cdist (y - x) := by
  rw [← cdist_neg, neg_sub]

/-- `‖e(x) - 1‖ = 2 |sin(π x)| ≥ 4 ‖x‖`. -/
lemma four_cdist_le (x : ℝ) : 4 * cdist x ≤ ‖e x - 1‖ := by
  have h := PolyaVinogradov.norm_exp_sub_one_sq (2 * Real.pi * x)
  have h2 : ‖e x - 1‖ = |2 * Real.sin (Real.pi * x)| := by
    rw [← Real.sqrt_sq (norm_nonneg _), e, h, Real.sqrt_sq_eq_abs,
      mul_assoc, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  rw [h2]
  set ε := x - round x with hε
  have hx : Real.pi * x = Real.pi * ε + (round x : ℤ) * Real.pi := by rw [hε]; ring
  rw [hx, Real.sin_add_int_mul_pi]
  simp only [abs_mul, abs_two, abs_neg_one_zpow, one_mul]
  have hε2 : |ε| ≤ 1 / 2 := abs_sub_round x
  have key : 2 * |ε| ≤ |Real.sin (Real.pi * ε)| := by
    have h0 : 0 ≤ Real.pi * |ε| := by positivity
    have h1 : Real.pi * |ε| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hs := Real.mul_le_sin h0 h1
    have : 2 / Real.pi * (Real.pi * |ε|) = 2 * |ε| := by field_simp
    rw [this] at hs
    rcases le_total 0 ε with hpos | hneg
    · rw [abs_of_nonneg hpos] at hs ⊢
      exact hs.trans (le_abs_self _)
    · rw [abs_of_nonpos hneg] at hs ⊢
      simp only [mul_neg, Real.sin_neg] at hs
      linarith [neg_le_abs (Real.sin (Real.pi * ε))]
  unfold cdist
  rw [← hε]
  linarith

/-- `‖∑_{n < N} e(nθ)‖ ≤ 1 / (2‖θ‖)` when `θ ∉ ℤ`. -/
lemma norm_geom_le {θ : ℝ} (hθ : 0 < cdist θ) (N : ℕ) :
    ‖∑ n ∈ range N, e (n * θ)‖ ≤ 1 / (2 * cdist θ) := by
  have h4 := four_cdist_le θ
  have hne : e θ ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at h4; linarith
  have hg := PolyaVinogradov.geom_bound hne (norm_e θ) 0 N
  simp only [zero_add] at hg
  rw [← Nat.Ico_zero_eq_range]
  simp only [e_nsmul]
  refine hg.trans ?_
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

/-- **Packing on the line**: a `δ`-separated finite family of reals in `[c, c + L]` has at most
`L/δ + 1` members. -/
lemma card_le_of_separated {ι : Type*} (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (c : ℝ) (S : Finset ι) :
    ∀ L : ℝ, 0 ≤ L → (∀ i ∈ S, c ≤ y i ∧ y i ≤ c + L) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |y i - y j|) → (#S : ℝ) ≤ L / δ + 1 := by
  classical
  induction S using Finset.induction_on_max_value y with
  | empty => intro L hL _ _; simp only [card_empty, Nat.cast_zero]; positivity
  | insert a s has hmax ih =>
    intro L hL hin hsep
    rw [card_insert_of_notMem has, Nat.cast_succ]
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [card_empty, Nat.cast_zero, zero_add]
      have : 0 ≤ L / δ := by positivity
      linarith
    have hlt : ∀ i ∈ s, y i ≤ y a - δ := by
      intro i hi
      have h1 := hmax i hi
      have h2 := hsep i (mem_insert_of_mem hi) a (mem_insert_self a s)
        (fun h => has (h ▸ hi))
      rw [abs_of_nonpos (by linarith)] at h2
      linarith
    have hya := (hin a (mem_insert_self a s)).2
    have hyx := (hin x (mem_insert_of_mem hx)).1
    have hxa := hlt x hx
    have := ih (L - δ) (by linarith) (fun i hi => ⟨(hin i (mem_insert_of_mem hi)).1,
        by linarith [hlt i hi]⟩)
      (fun i hi j hj hij => hsep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
    have e1 : (L - δ) / δ + 1 = L / δ := by rw [sub_div, div_self hδ.ne']; ring
    linarith

/-- A `δ`-separated family of reals `≥ δ`: `∑ 1/yᵢ ≤ H_{#S} / δ`. -/
lemma sum_inv_le_harmonic {ι : Type*} (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset ι) (hpos : ∀ i ∈ S, δ ≤ y i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |y i - y j|) :
    ∑ i ∈ S, 1 / y i ≤ (harmonic #S : ℝ) / δ := by
  classical
  induction S using Finset.induction_on_max_value y with
  | empty => simp
  | insert a s has hmax ih =>
    rw [sum_insert has, card_insert_of_notMem has, harmonic_succ]
    have ih' := ih (fun i hi => hpos i (mem_insert_of_mem hi))
      (fun i hi j hj hij => hsep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
    -- the largest value is at least `(#s + 1) δ`
    have hbig : ((#s : ℝ) + 1) * δ ≤ y a := by
      let z : Option ι → ℝ := fun o => o.elim 0 y
      have hc := card_le_of_separated z hδ 0 (insertNone (insert a s)) (y a)
        (by linarith [hpos a (mem_insert_self a s)])
        (by
          intro o ho
          rcases o with _ | i
          · simp only [Option.elim, z]; constructor <;> linarith [hpos a (mem_insert_self a s)]
          · rw [mem_insertNone] at ho
            simp only [Option.elim, z, zero_add]
            have hi : i ∈ insert a s := by simpa using ho
            refine ⟨by linarith [hpos i hi], ?_⟩
            rcases mem_insert.mp hi with rfl | hi
            · exact le_rfl
            · exact hmax i hi)
        (by
          intro o ho o' ho' hne
          rcases o with _ | i <;> rcases o' with _ | j
          · exact absurd rfl hne
          · have hj : j ∈ insert a s := by simpa using ho'
            simp only [Option.elim, z, zero_sub, abs_neg]
            rw [abs_of_pos (by linarith [hpos j hj])]
            exact hpos j hj
          · have hi : i ∈ insert a s := by simpa using ho
            simp only [Option.elim, z, sub_zero]
            rw [abs_of_pos (by linarith [hpos i hi])]
            exact hpos i hi
          · have hi : i ∈ insert a s := by simpa using ho
            have hj : j ∈ insert a s := by simpa using ho'
            exact hsep i hi j hj (fun h => hne (h ▸ rfl)))
      rw [card_insertNone, card_insert_of_notMem has] at hc
      push_cast at hc
      have : ((#s : ℝ) + 1 + 1) - 1 ≤ y a / δ := by linarith
      rw [le_div_iff₀ hδ] at this
      linarith
    have hya : 0 < y a := by linarith [hpos a (mem_insert_self a s)]
    have h1 : 1 / y a ≤ 1 / (((#s : ℝ) + 1) * δ) :=
      one_div_le_one_div_of_le (by positivity) hbig
    push_cast
    have e1 : 1 / (((#s : ℝ) + 1) * δ) = ((#s : ℝ) + 1)⁻¹ / δ := by
      rw [div_eq_mul_inv, one_mul, mul_inv, div_eq_mul_inv]
    rw [add_div]
    linarith

lemma harmonic_mono : Monotone harmonic := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [harmonic_succ]
  have : (0 : ℚ) ≤ (↑(n + 1))⁻¹ := by positivity
  linarith

section Spaced

variable {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (P : Finset ι) {δ : ℝ}

/-- The points `x r` (`r ∈ P`) are `δ`-separated modulo `1`. -/
def Separated (x : ι → ℝ) (P : Finset ι) (δ : ℝ) : Prop :=
  ∀ r ∈ P, ∀ s ∈ P, r ≠ s → δ ≤ cdist (x r - x s)

variable {x P}

/-- For `δ`-separated points, `∑_{s ≠ r} 1 / ‖x_r - x_s‖ ≤ 2 H_{#P} / δ`. -/
lemma sum_inv_cdist_le (hδ : 0 < δ) (hx : Separated x P δ) {r : ι} (hr : r ∈ P) :
    ∑ s ∈ P.erase r, 1 / cdist (x r - x s) ≤ 2 * (harmonic #P : ℝ) / δ := by
  set d : ι → ℝ := fun s => (x s - x r) - round (x s - x r) with hd
  have hcd : ∀ s, cdist (x r - x s) = |d s| := fun s => by
    rw [cdist_sub_comm]; rfl
  have hdsep : ∀ s ∈ P.erase r, ∀ s' ∈ P.erase r, s ≠ s' → δ ≤ |d s - d s'| := by
    intro s hs s' hs' hne
    have h1 := hx s (mem_of_mem_erase hs) s' (mem_of_mem_erase hs') hne
    have h2 := cdist_le (x s - x s') (round (x s - x r) - round (x s' - x r))
    have e1 : d s - d s' = x s - x s' - ((round (x s - x r) - round (x s' - x r) : ℤ) : ℝ) := by
      simp only [hd]; push_cast; ring
    rw [e1]; linarith
  have hdbig : ∀ s ∈ P.erase r, δ ≤ |d s| := by
    intro s hs
    rw [← hcd]
    exact hx r hr s (mem_of_mem_erase hs) (ne_of_mem_erase hs).symm
  have hsplit : ∑ s ∈ P.erase r, 1 / cdist (x r - x s) =
      ∑ s ∈ P.erase r with 0 < d s, 1 / d s + ∑ s ∈ P.erase r with ¬ 0 < d s, 1 / (-d s) := by
    rw [← sum_filter_add_sum_filter_not (P.erase r) (fun s => 0 < d s)]
    congr 1
    · refine sum_congr rfl fun s hs => ?_
      rw [hcd, abs_of_pos (mem_filter.mp hs).2]
    · refine sum_congr rfl fun s hs => ?_
      rw [hcd, abs_of_nonpos (not_lt.mp (mem_filter.mp hs).2)]
  rw [hsplit]
  have hP1 : ∑ s ∈ P.erase r with 0 < d s, 1 / d s ≤ (harmonic #P : ℝ) / δ := by
    refine (sum_inv_le_harmonic d hδ _ (fun s hs => ?_) (fun s hs s' hs' hne =>
      hdsep s (mem_filter.mp hs).1 s' (mem_filter.mp hs').1 hne)).trans ?_
    · have := hdbig s (mem_filter.mp hs).1
      rwa [abs_of_pos (mem_filter.mp hs).2] at this
    · gcongr
      exact_mod_cast harmonic_mono ((card_filter_le _ _).trans (card_erase_le))
  have hP2 : ∑ s ∈ P.erase r with ¬ 0 < d s, 1 / (-d s) ≤ (harmonic #P : ℝ) / δ := by
    refine (sum_inv_le_harmonic (fun s => -d s) hδ _ (fun s hs => ?_) (fun s hs s' hs' hne =>
      ?_)).trans ?_
    · have := hdbig s (mem_filter.mp hs).1
      rwa [abs_of_nonpos (not_lt.mp (mem_filter.mp hs).2)] at this
    · have := hdsep s (mem_filter.mp hs).1 s' (mem_filter.mp hs').1 hne
      rw [show -d s - -d s' = -(d s - d s') by ring, abs_neg]; exact this
    · gcongr
      exact_mod_cast harmonic_mono ((card_filter_le _ _).trans (card_erase_le))
  have h2 : 2 * (harmonic #P : ℝ) / δ = (harmonic #P : ℝ) / δ + (harmonic #P : ℝ) / δ := by ring
  linarith

omit [DecidableEq ι] in
/-- The dual large sieve inequality. -/
theorem dual_le (hδ : 0 < δ) (hx : Separated x P δ) (c : ι → ℂ) (N : ℕ) :
    ∑ n ∈ range N, ‖∑ r ∈ P, c r * e (n * x r)‖ ^ 2 ≤
      (N + (harmonic #P : ℝ) / δ) * ∑ r ∈ P, ‖c r‖ ^ 2 := by
  classical
  set G : ℝ → ℂ := fun θ => ∑ n ∈ range N, e (n * θ) with hG
  set W : ι → ι → ℝ := fun r s => if r = s then (N : ℝ) else 1 / (2 * cdist (x r - x s))
    with hW
  have hexp : ((∑ n ∈ range N, ‖∑ r ∈ P, c r * e (n * x r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ P, ∑ s ∈ P, c r * conj (c s) * G (x r - x s) := by
    push_cast
    calc ∑ n ∈ range N, ((‖∑ r ∈ P, c r * e (n * x r)‖ : ℂ)) ^ 2
        = ∑ n ∈ range N, ∑ r ∈ P, ∑ s ∈ P, c r * conj (c s) * e (n * (x r - x s)) := by
          refine sum_congr rfl fun n _ => ?_
          rw [← Complex.mul_conj', map_sum, sum_mul_sum]
          refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
          rw [map_mul, ← e_neg, mul_sub, sub_eq_add_neg, e_add, ← neg_mul]
          ring
      _ = ∑ r ∈ P, ∑ s ∈ P, ∑ n ∈ range N, c r * conj (c s) * e (n * (x r - x s)) := by
          rw [sum_comm]
          exact sum_congr rfl fun r _ => sum_comm
      _ = _ := by simp only [hG, mul_sum]
  have hWb : ∀ r ∈ P, ∀ s ∈ P, ‖G (x r - x s)‖ ≤ W r s := by
    intro r hr s hs
    simp only [hW]
    split_ifs with h
    · subst h
      simp only [hG, sub_self, mul_zero, e_zero, sum_const, card_range, nsmul_eq_mul, mul_one,
        Complex.norm_natCast]
      exact le_rfl
    · exact norm_geom_le (hδ.trans_le (hx r hr s hs h)) N
  have hWsymm : ∀ r s, W r s = W s r := by
    intro r s
    simp only [hW]
    by_cases h : r = s
    · subst h; rfl
    · simp only [h, Ne.symm h, ↓reduceIte, cdist_sub_comm]
  have hrow : ∀ r ∈ P, ∑ s ∈ P, W r s ≤ N + (harmonic #P : ℝ) / δ := by
    intro r hr
    rw [← add_sum_erase P _ hr]
    simp only [hW, ↓reduceIte]
    have h1 := sum_inv_cdist_le hδ hx hr
    have e1 : ∑ s ∈ P.erase r, (if r = s then (N : ℝ) else 1 / (2 * cdist (x r - x s))) =
        (1 / 2) * ∑ s ∈ P.erase r, 1 / cdist (x r - x s) := by
      rw [mul_sum]
      refine sum_congr rfl fun s hs => ?_
      simp only [(ne_of_mem_erase hs).symm, ↓reduceIte, one_div_mul_one_div]
    rw [e1]
    have h2 : 2 * (harmonic #P : ℝ) / δ = (harmonic #P : ℝ) / δ + (harmonic #P : ℝ) / δ := by ring
    linarith
  have hW0 : ∀ r ∈ P, ∀ s ∈ P, 0 ≤ W r s := fun r hr s hs => (norm_nonneg _).trans (hWb r hr s hs)
  set A := ∑ n ∈ range N, ‖∑ r ∈ P, c r * e (n * x r)‖ ^ 2
  have hA : A ≤ ‖∑ r ∈ P, ∑ s ∈ P, c r * conj (c s) * G (x r - x s)‖ := by
    rw [← hexp, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  refine hA.trans ?_
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun r _ => norm_sum_le _ _).trans ?_
  calc ∑ r ∈ P, ∑ s ∈ P, ‖c r * conj (c s) * G (x r - x s)‖
      ≤ ∑ r ∈ P, ∑ s ∈ P, (‖c r‖ ^ 2 + ‖c s‖ ^ 2) / 2 * W r s := by
        refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have h1 : ‖c r‖ * ‖c s‖ ≤ (‖c r‖ ^ 2 + ‖c s‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖c r‖ - ‖c s‖)]
        exact mul_le_mul h1 (hWb r hr s hs) (norm_nonneg _) (by positivity)
    _ = ∑ r ∈ P, ‖c r‖ ^ 2 * ∑ s ∈ P, W r s := by
        have hsw : ∑ r ∈ P, ∑ s ∈ P, ‖c s‖ ^ 2 * W r s = ∑ r ∈ P, ∑ s ∈ P, ‖c r‖ ^ 2 * W r s := by
          rw [sum_comm]
          refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
          rw [hWsymm]
        have : ∑ r ∈ P, ∑ s ∈ P, (‖c r‖ ^ 2 + ‖c s‖ ^ 2) / 2 * W r s =
            (∑ r ∈ P, ∑ s ∈ P, ‖c r‖ ^ 2 * W r s + ∑ r ∈ P, ∑ s ∈ P, ‖c s‖ ^ 2 * W r s) / 2 := by
          rw [← sum_add_distrib, sum_div]
          refine sum_congr rfl fun r _ => ?_
          rw [← sum_add_distrib, sum_div]
          refine sum_congr rfl fun s _ => ?_
          ring
        rw [this, hsw]
        simp only [mul_sum]
        ring
    _ ≤ ∑ r ∈ P, ‖c r‖ ^ 2 * (N + (harmonic #P : ℝ) / δ) :=
        sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hrow r hr) (by positivity)
    _ = (N + (harmonic #P : ℝ) / δ) * ∑ r ∈ P, ‖c r‖ ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun r _ => mul_comm _ _

omit [DecidableEq ι] in
/-- **Large sieve inequality** (with a logarithmic loss): for `δ`-separated points
`x_r` (mod 1) and any coefficients `a_n`,
`∑_r |∑_{n < N} a_n e(n x_r)|² ≤ (N + H_R / δ) ∑_n |a_n|²`, where `R = #P` and `H_R ≤ 1 + log R`. -/
theorem large_sieve (hδ : 0 < δ) (hx : Separated x P δ) (a : ℕ → ℂ) (N : ℕ) :
    ∑ r ∈ P, ‖∑ n ∈ range N, a n * e (n * x r)‖ ^ 2 ≤
      (N + (harmonic #P : ℝ) / δ) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  classical
  set Sx : ι → ℂ := fun r => ∑ n ∈ range N, a n * e (n * x r) with hSx
  set T := ∑ r ∈ P, ‖Sx r‖ ^ 2 with hT
  set Δ := (N : ℝ) + (harmonic #P : ℝ) / δ
  set A := ∑ n ∈ range N, ‖a n‖ ^ 2
  set B : ℕ → ℂ := fun n => ∑ r ∈ P, conj (Sx r) * e (n * x r) with hB
  have hTc : (T : ℂ) = ∑ n ∈ range N, a n * B n := by
    rw [hT]
    push_cast
    calc ∑ r ∈ P, ((‖Sx r‖ : ℂ)) ^ 2 = ∑ r ∈ P, conj (Sx r) * Sx r := by
          refine sum_congr rfl fun r _ => ?_
          rw [mul_comm, Complex.mul_conj']
      _ = ∑ r ∈ P, ∑ n ∈ range N, a n * (conj (Sx r) * e (n * x r)) := by
          refine sum_congr rfl fun r _ => ?_
          rw [hSx, mul_sum]
          refine sum_congr rfl fun n _ => ?_
          ring
      _ = _ := by rw [sum_comm]; simp only [hB, mul_sum]
  have hT0 : 0 ≤ T := by positivity
  have hdual := dual_le hδ hx (fun r => conj (Sx r)) N
  simp only [Complex.norm_conj] at hdual
  have hCS : T ^ 2 ≤ A * ∑ n ∈ range N, ‖B n‖ ^ 2 := by
    have h1 : T ≤ ∑ n ∈ range N, ‖a n‖ * ‖B n‖ := by
      have : T = ‖(T : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT0]
      rw [this, hTc]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      exact sum_congr rfl fun n _ => norm_mul _ _
    have h2 := sum_mul_sq_le_sq_mul_sq (range N) (fun n => ‖a n‖) (fun n => ‖B n‖)
    calc T ^ 2 ≤ (∑ n ∈ range N, ‖a n‖ * ‖B n‖) ^ 2 := pow_le_pow_left₀ hT0 h1 2
      _ ≤ _ := h2
  have hBle : ∑ n ∈ range N, ‖B n‖ ^ 2 ≤ Δ * T := hdual
  have hA0 : 0 ≤ A := by positivity
  have key : T ^ 2 ≤ (A * Δ) * T := by
    calc T ^ 2 ≤ A * ∑ n ∈ range N, ‖B n‖ ^ 2 := hCS
      _ ≤ A * (Δ * T) := mul_le_mul_of_nonneg_left hBle hA0
      _ = (A * Δ) * T := by ring
  rcases hT0.eq_or_lt with h | h
  · rw [← h]
    have hH : (0 : ℝ) ≤ harmonic #P := by
      have := harmonic_mono (Nat.zero_le #P)
      rw [harmonic_zero] at this
      exact_mod_cast this
    have : 0 ≤ Δ := by positivity
    positivity
  · have := le_of_mul_le_mul_right (by nlinarith : T * T ≤ (A * Δ) * T) h
    linarith

end Spaced

/-! ### Farey fractions -/

/-- The fractions `a/q` with `1 ≤ q ≤ Q`, `0 ≤ a < q`, `gcd(a, q) = 1`, as pairs `(a, q)`. -/
def farey (Q : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ range Q ×ˢ Icc 1 Q | p.1 < p.2 ∧ Nat.Coprime p.1 p.2}

/-- The real number `a/q`. -/
noncomputable def fval (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) / p.2

lemma card_farey_le (Q : ℕ) : #(farey Q) ≤ Q ^ 2 := by
  calc #(farey Q) ≤ #(range Q ×ˢ Icc 1 Q) := card_filter_le _ _
    _ = Q ^ 2 := by rw [card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel]; ring

/-- Distinct Farey fractions of order `Q` are `1/Q²`-separated modulo `1`. -/
lemma farey_separated (Q : ℕ) : Separated fval (farey Q) (1 / (Q : ℝ) ^ 2) := by
  rintro ⟨a, q⟩ hr ⟨b, q'⟩ hs hne
  simp only [farey, mem_filter, mem_product, mem_range, mem_Icc] at hr hs
  obtain ⟨⟨_, hq1, hqQ⟩, hlt, hcop⟩ := hr
  obtain ⟨⟨_, hq1', hqQ'⟩, hlt', hcop'⟩ := hs
  have hq : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  simp only [fval]
  set k := round ((a : ℝ) / q - b / q')
  have hcd : cdist ((a : ℝ) / q - b / q') =
      |(a : ℝ) * q' - b * q - k * (q * q')| / ((q : ℝ) * q') := by
    have e1 : (a : ℝ) / q - b / q' - k = ((a : ℝ) * q' - b * q - k * (q * q')) / (q * q') := by
      field_simp
    unfold cdist
    rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * q')]
  have hnz : (a : ℤ) * q' - b * q - k * (q * q') ≠ 0 := by
    intro h0
    have hk : (k : ℝ) * (q * q') = a * q' - b * q := by
      have := congrArg (Int.cast : ℤ → ℝ) h0
      push_cast at this
      linarith
    have hab1 : (a : ℝ) * q' < q * q' := by
      have : (a : ℝ) < q := by exact_mod_cast hlt
      nlinarith
    have hab2 : (b : ℝ) * q < q' * q := by
      have : (b : ℝ) < q' := by exact_mod_cast hlt'
      nlinarith
    have hk0 : k = 0 := by
      have h3 : (k : ℝ) < 1 := by
        by_contra hc; push Not at hc; nlinarith [mul_pos hq hq', Nat.cast_nonneg (α := ℝ) b]
      have h4 : (-1 : ℝ) < k := by
        by_contra hc; push Not at hc; nlinarith [mul_pos hq hq', Nat.cast_nonneg (α := ℝ) a]
      have : (k : ℤ) < 1 := by exact_mod_cast h3
      have : (-1 : ℤ) < k := by exact_mod_cast h4
      omega
    rw [hk0, zero_mul, sub_zero] at h0
    have hab : a * q' = b * q := by
      have : ((a * q' : ℕ) : ℤ) = ((b * q : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have hqq : q = q' := by
      have h1 : q ∣ a * q' := ⟨b, by rw [hab, mul_comm]⟩
      have h2 : q' ∣ b * q := ⟨a, by rw [← hab, mul_comm]⟩
      have h1' := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left h1
      have h2' := (Nat.Coprime.symm hcop').dvd_of_dvd_mul_left h2
      exact Nat.dvd_antisymm h1' h2'
    have hab' : a = b := by
      rw [hqq] at hab
      exact Nat.eq_of_mul_eq_mul_right (by omega) hab
    exact hne (Prod.ext hab' hqq)
  rw [hcd, le_div_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ |(((a : ℤ) * q' - b * q - k * (q * q') : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hnz
  push_cast at h1
  have hqqQ : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    nlinarith
  have hQ : (0 : ℝ) < Q := by
    have : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    linarith
  calc 1 / (Q : ℝ) ^ 2 * (q * q') ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact hqqQ
    _ ≤ _ := h1

/-- **Large sieve for Farey fractions**:
`∑_{q ≤ Q} ∑_{a mod q, (a, q) = 1} |∑_{n < N} a_n e(an/q)|² ≤ (N + Q² (1 + 2 log Q)) ∑_n |a_n|²`. -/
theorem large_sieve_farey (Q : ℕ) (hQ : 1 ≤ Q) (a : ℕ → ℂ) (N : ℕ) :
    ∑ r ∈ farey Q, ‖∑ n ∈ range N, a n * e (n * fval r)‖ ^ 2 ≤
      (N + (Q : ℝ) ^ 2 * (1 + 2 * Real.log Q)) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h := large_sieve (by positivity) (farey_separated Q) a N
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [one_div, div_inv_eq_mul]
  have hH : (harmonic #(farey Q) : ℝ) ≤ 1 + 2 * Real.log Q := by
    have h1 := harmonic_le_one_add_log #(farey Q)
    have h2 : (#(farey Q) : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast card_farey_le Q
    rcases Nat.eq_zero_or_pos #(farey Q) with h0 | h0
    · rw [h0, harmonic_zero, Rat.cast_zero]
      have : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
      linarith
    · have h3 : Real.log #(farey Q) ≤ Real.log ((Q : ℝ) ^ 2) :=
        Real.log_le_log (by exact_mod_cast h0) h2
      rw [Real.log_pow] at h3
      push_cast at h3
      linarith
  nlinarith [sq_nonneg (Q : ℝ)]

end LargeSieve
