/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.VanDerCorput
import FTQCLean.ForMathlib.FiniteField.PolyaVinogradov
import Mathlib.Data.Int.CardIntervalMod

/-!
# Weyl's inequality for incomplete quadratic Gauss sums

For an odd prime `p`, `a ≢ 0 (mod p)` and `N ≥ 0`,
`|∑_{n < N} e(a n² / p)|² ≤ 2 (2N/p + 1) (N + p (1 + log p))`.

The proof is Weyl differencing: van der Corput's inequality with window `H = N`
reduces the square to autocorrelations `c(h) = ∑ₙ z(n + h) conj z(n)`, which are
incomplete *linear* sums `ψ(a h²) ∑ₙ ψ(2ahn)`, bounded by `min(N, 2 / |ψ(2ah) - 1|)`.
Summing over `|h| < N` by residue classes and using `∑_{x ≠ 0} 2/|ψ(x) - 1| ≤ p (1 + log p)`
gives the bound.

## Main results

* `WeylQuadratic.norm_sum_Ico_le`: `‖∑_{A ≤ n < B} ψ(bn)‖ ≤ 2 / ‖ψ b - 1‖`.
* `WeylQuadratic.card_modEq_le`: an interval of length `L` has at most `L/r + 1` elements in
  each residue class mod `r`.
* `WeylQuadratic.norm_sum_sq_le`: Weyl's inequality.
-/

open Finset ComplexConjugate

namespace WeylQuadratic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "ψ" => PolyaVinogradov.ψ (p := p)

lemma sum_Ico_eq_range (f : ℤ → ℂ) (A : ℤ) (L : ℕ) :
    ∑ n ∈ Ico A (A + L), f n = ∑ k ∈ range L, f (A + k) := by
  symm
  refine sum_nbij' (fun k => A + k) (fun n => (n - A).toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_range, mem_Ico] at hk ⊢; omega
  · intro n hn; simp only [mem_range, mem_Ico] at hn ⊢; omega
  · intro k _; simp
  · intro n hn; simp only [mem_Ico] at hn; omega
  · intro k _; rfl

/-- Incomplete linear sums: `‖∑_{A ≤ n < B} ψ(b n)‖ ≤ 2 / ‖ψ b - 1‖` for `b ≠ 0`. -/
lemma norm_sum_Ico_le {b : ZMod p} (hb : b ≠ 0) (A B : ℤ) :
    ‖∑ n ∈ Ico A B, ψ (b * n)‖ ≤ 2 / ‖ψ b - 1‖ := by
  rcases le_or_gt B A with h | h
  · rw [Ico_eq_empty (not_lt.mpr h), sum_empty, norm_zero]; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℕ, B = A + L := ⟨(B - A).toNat, by omega⟩
  subst hL
  rw [sum_Ico_eq_range]
  have e : ∀ k : ℕ, ψ (b * ((A + k : ℤ) : ZMod p)) = ψ (b * A) * ψ b ^ k := by
    intro k
    rw [Int.cast_add, mul_add, AddChar.map_add_eq_mul, Int.cast_natCast, mul_comm b (k : ZMod p),
      ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [sum_congr rfl fun k _ => e k]
  rw [← mul_sum, norm_mul, PolyaVinogradov.norm_ψ, one_mul]
  have h1 := PolyaVinogradov.geom_bound (PolyaVinogradov.ψ_ne_one hb)
    (PolyaVinogradov.norm_ψ b) 0 L
  simpa using h1

/-- The truncated quadratic phase. -/
noncomputable def z (a : ZMod p) (N : ℕ) (n : ℤ) : ℂ :=
  if 0 ≤ n ∧ n < N then ψ (a * (n : ZMod p) ^ 2) else 0

lemma supported (a : ZMod p) (N : ℕ) : VanDerCorput.Supported (z a N) N := by
  intro n hn
  simp only [z]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

lemma norm_z_le (a : ZMod p) (N : ℕ) (n : ℤ) : ‖z a N n‖ ≤ 1 := by
  unfold z
  split_ifs
  · rw [PolyaVinogradov.norm_ψ]
  · simp

lemma c_eq (a : ZMod p) (N : ℕ) (h : ℤ) :
    VanDerCorput.c (z a N) N h =
      ψ (a * (h : ZMod p) ^ 2) *
        ∑ n ∈ Ico (max 0 (-h)) (min (N : ℤ) (N - h)), ψ (2 * a * h * n) := by
  unfold VanDerCorput.c
  rw [mul_sum]
  have hs : Ico (max 0 (-h)) (min (N : ℤ) (N - h)) =
      {n ∈ Ico (0 : ℤ) N | 0 ≤ n + h ∧ n + h < N} := by
    ext n; simp only [mem_Ico, mem_filter]; omega
  rw [hs, sum_filter]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_Ico] at hn
  simp only [z]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
  split_ifs with h1
  · rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  · simp

lemma norm_c_le_N (a : ZMod p) (N : ℕ) (h : ℤ) : ‖VanDerCorput.c (z a N) N h‖ ≤ N := by
  unfold VanDerCorput.c
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Ico (0 : ℤ) N, ‖z a N (n + h) * conj (z a N n)‖
      ≤ ∑ n ∈ Ico (0 : ℤ) N, (1 : ℝ) :=
        sum_le_sum fun n _ => by
          rw [norm_mul, Complex.norm_conj]
          exact by nlinarith [norm_z_le a N (n + h), norm_z_le a N n, norm_nonneg (z a N (n + h)),
            norm_nonneg (z a N n)]
    _ = N := by simp

lemma two_ne_zero' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h1
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h1)

/-- The weight function on residues used to bound the autocorrelations. -/
noncomputable def g (a : ZMod p) (N : ℕ) (x : ZMod p) : ℝ :=
  if x = 0 then N else 2 / ‖ψ (2 * a * x) - 1‖

lemma norm_c_le_g (hp2 : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) (N : ℕ) (h : ℤ) :
    ‖VanDerCorput.c (z a N) N h‖ ≤ g a N h := by
  unfold g
  split_ifs with hx
  · exact norm_c_le_N a N h
  · have h2 := two_ne_zero' hp2
    have hb : 2 * a * (h : ZMod p) ≠ 0 := mul_ne_zero (mul_ne_zero h2 ha) hx
    rw [c_eq, norm_mul, PolyaVinogradov.norm_ψ, one_mul]
    exact norm_sum_Ico_le hb _ _

lemma g_nonneg (a : ZMod p) (N : ℕ) (x : ZMod p) : 0 ≤ g a N x := by
  unfold g; split_ifs <;> positivity

lemma sum_g_le (hp2 : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) (N : ℕ) :
    ∑ x, g a N x ≤ N + p * (1 + Real.log p) := by
  have h2 := two_ne_zero' hp2
  have hu : 2 * a ≠ 0 := mul_ne_zero h2 ha
  have hle : ∀ x, g a N x ≤ (if x = 0 then (N : ℝ) else 0) + 2 / ‖ψ (2 * a * x) - 1‖ := by
    intro x
    unfold g
    split_ifs with hx
    · subst hx; simp
    · simp
  refine (sum_le_sum fun x _ => hle x).trans ?_
  rw [sum_add_distrib, sum_ite_eq' univ (0 : ZMod p)]
  simp only [mem_univ, ↓reduceIte]
  have hbij : ∑ x : ZMod p, 2 / ‖ψ (2 * a * x) - 1‖ = ∑ y : ZMod p, 2 / ‖ψ y - 1‖ :=
    Fintype.sum_bijective (fun x => 2 * a * x) (mulLeft_bijective₀ _ hu) _ _ fun _ => rfl
  rw [hbij]
  linarith [PolyaVinogradov.sum_two_div_le (p := p)]

/-- An interval of length `L` contains at most `L / r + 1` integers in a residue class. -/
lemma card_modEq_le (A v : ℤ) (L r : ℕ) (hr : 0 < r) :
    (#{x ∈ Ico A (A + L) | x ≡ v [ZMOD r]} : ℝ) ≤ L / r + 1 := by
  have hc := Int.Ico_filter_modEq_card A (A + L) (r := r) (by exact_mod_cast hr) v
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have key : ((#{x ∈ Ico A (A + L) | x ≡ v [ZMOD r]} : ℤ) : ℚ) ≤ L / r + 1 := by
    rw [hc, Int.cast_max]
    apply max_le
    · push_cast
      have h1 := Int.ceil_lt_add_one (((A : ℚ) + L - v) / r)
      have h2 := Int.le_ceil (((A : ℚ) - v) / r)
      have : ((A : ℚ) + L - v) / r - ((A : ℚ) - v) / r = L / r := by field_simp; ring
      linarith
    · push_cast; positivity
  have h3 : ((#{x ∈ Ico A (A + L) | x ≡ v [ZMOD r]} : ℕ) : ℚ) ≤ L / r + 1 := by
    exact_mod_cast key
  have h4 := (Rat.cast_le (K := ℝ)).mpr h3
  push_cast at h4
  exact h4

lemma sum_Ioo_le (G : ZMod p → ℝ) (hG : ∀ x, 0 ≤ G x) (N : ℕ) (hN : 1 ≤ N) :
    ∑ h ∈ Ioo (-(N : ℤ)) N, G h ≤ (2 * N / p + 1) * ∑ x, G x := by
  rw [← sum_fiberwise (Ioo (-(N : ℤ)) N) (fun h : ℤ => (h : ZMod p)) (fun h => G h), mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hc : ∀ h ∈ {h ∈ Ioo (-(N : ℤ)) N | ((h : ℤ) : ZMod p) = x},
      G ((h : ℤ) : ZMod p) = G x :=
    fun h hh => by rw [(mem_filter.mp hh).2]
  rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hG x)
  have hs : Ioo (-(N : ℤ)) N = Ico (-(N : ℤ) + 1) (-(N : ℤ) + 1 + ((2 * N - 1 : ℕ) : ℤ)) := by
    ext h; simp only [mem_Ioo, mem_Ico]; omega
  have hf : {h ∈ Ioo (-(N : ℤ)) N | ((h : ℤ) : ZMod p) = x} =
      {h ∈ Ico (-(N : ℤ) + 1) (-(N : ℤ) + 1 + ((2 * N - 1 : ℕ) : ℤ)) |
        h ≡ (x.val : ℤ) [ZMOD p]} := by
    rw [hs]
    refine filter_congr fun h _ => ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  rw [hf]
  refine (card_modEq_le _ _ _ _ hp.out.pos).trans ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  gcongr
  have : ((2 * N - 1 : ℕ) : ℝ) = 2 * N - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]
  linarith

lemma sum_range_eq (a : ZMod p) (N : ℕ) :
    ∑ n ∈ range N, ψ (a * (n : ZMod p) ^ 2) = ∑ n ∈ Ico (0 : ℤ) N, z a N n := by
  have := sum_Ico_eq_range (z a N) 0 N
  rw [zero_add] at this
  rw [this]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  simp only [z, zero_add, Int.cast_natCast]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by exact_mod_cast hk⟩)]

/-- **Weyl's inequality** for incomplete quadratic Gauss sums modulo an odd prime `p`:
for `a ≢ 0`, `|∑_{n < N} e(a n² / p)|² ≤ 2 (2N/p + 1) (N + p (1 + log p))`. -/
theorem norm_sum_sq_le (hp2 : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) (N : ℕ) :
    ‖∑ n ∈ range N, ψ (a * (n : ZMod p) ^ 2)‖ ^ 2 ≤
      2 * (2 * N / p + 1) * (N + p * (1 + Real.log p)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [range_zero, sum_empty, norm_zero]
    have : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    norm_num
    positivity
  set X := (2 * (N : ℝ) / p + 1) * (N + p * (1 + Real.log p)) with hX
  have hv := VanDerCorput.van_der_corput N (supported a N) hN
  rw [← sum_range_eq] at hv
  have hcN : ∀ h ∈ Ioo (-(N : ℤ)) N,
      ((N : ℝ) - |(h : ℝ)|) * ‖VanDerCorput.c (z a N) N h‖ ≤ N * g a N h := by
    intro h _
    have h1 := norm_c_le_g hp2 ha N h
    have h2 : (N : ℝ) - |(h : ℝ)| ≤ N := by linarith [abs_nonneg (h : ℝ)]
    have h3 : 0 ≤ ‖VanDerCorput.c (z a N) N h‖ := norm_nonneg _
    have h4 : 0 ≤ (N : ℝ) - |(h : ℝ)| ∨ (N : ℝ) - |(h : ℝ)| < 0 := le_or_gt _ _
    rcases h4 with h4 | h4
    · calc ((N : ℝ) - |(h : ℝ)|) * ‖VanDerCorput.c (z a N) N h‖
          ≤ N * ‖VanDerCorput.c (z a N) N h‖ := mul_le_mul_of_nonneg_right h2 h3
        _ ≤ N * g a N h := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
    · have : ((N : ℝ) - |(h : ℝ)|) * ‖VanDerCorput.c (z a N) N h‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h4.le h3
      exact this.trans (mul_nonneg (Nat.cast_nonneg N) (g_nonneg a N _))
  have hsum : ∑ h ∈ Ioo (-(N : ℤ)) N,
      ((N : ℝ) - |(h : ℝ)|) * ‖VanDerCorput.c (z a N) N h‖ ≤ N * X := by
    refine (sum_le_sum hcN).trans ?_
    rw [← mul_sum, hX]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    refine (sum_Ioo_le (g a N) (g_nonneg a N) N hN).trans ?_
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    gcongr
    exact sum_g_le hp2 ha N
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hX0 : 0 ≤ X := by
    have : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
    positivity
  have key : (N : ℝ) ^ 2 * ‖∑ n ∈ range N, ψ (a * (n : ZMod p) ^ 2)‖ ^ 2 ≤
      (N : ℝ) ^ 2 * (2 * X) := by
    refine hv.trans ?_
    calc ((N : ℝ) + N - 1) * _ ≤ ((N : ℝ) + N - 1) * (N * X) :=
          mul_le_mul_of_nonneg_left hsum (by linarith)
      _ ≤ (N : ℝ) ^ 2 * (2 * X) := by nlinarith
  have hpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have := le_of_mul_le_mul_left key hpos
  linarith

end WeylQuadratic
