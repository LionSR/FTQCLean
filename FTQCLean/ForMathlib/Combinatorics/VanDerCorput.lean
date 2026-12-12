/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.Interval

/-!
# van der Corput's inequality (finite form)

For a complex sequence `z` supported on `[0, N)` and `H ≥ 1`,
`H² |∑ₙ zₙ|² ≤ (N + H - 1) ∑_{|h| < H} (H - |h|) |∑ₙ z_{n+h} conj zₙ|`.

This is the basic "differencing" step of the van der Corput / Weyl method for
exponential sums. The proof averages `z` over windows of length `H`, applies
Cauchy–Schwarz, and expands the square into autocorrelations.

## Main results

* `VanDerCorput.sq_norm_sum_le`: the window form.
* `VanDerCorput.card_fiber`: `#{(r, s) ∈ [0,H)² | r - s = h} = H - |h|`.
* `VanDerCorput.van_der_corput`: the inequality with autocorrelations.
-/

open Finset ComplexConjugate

namespace VanDerCorput

variable (z : ℤ → ℂ) (N H : ℕ)

/-- `z` is supported on `[0, N)`. -/
def Supported : Prop := ∀ n, n < 0 ∨ (N : ℤ) ≤ n → z n = 0

/-- The shifted window sums `w m = ∑_{r < H} z (m + r)`. -/
def w (m : ℤ) : ℂ := ∑ r ∈ range H, z (m + r)

/-- The correlation `c h = ∑_{0 ≤ n < N} z (n + h) conj (z n)`. -/
def c (h : ℤ) : ℂ := ∑ n ∈ Ico (0 : ℤ) N, z (n + h) * conj (z n)

lemma sum_shift (f : ℤ → ℂ) (a b r : ℤ) :
    ∑ m ∈ Ico a b, f (m + r) = ∑ n ∈ Ico (a + r) (b + r), f n := by
  refine sum_nbij' (· + r) (· - r) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [mem_Ico] at hm ⊢; omega
  · intro n hn; simp only [mem_Ico] at hn ⊢; omega
  · intro m _; simp
  · intro n _; simp
  · intro m _; rfl

variable {z N}

lemma sum_supported (hz : Supported z N) (f : ℤ → ℂ) (hf : ∀ n, z n = 0 → f n = 0)
    {a b : ℤ} (ha : a ≤ 0) (hb : (N : ℤ) ≤ b) :
    ∑ n ∈ Ico a b, f n = ∑ n ∈ Ico (0 : ℤ) N, f n := by
  symm
  refine sum_subset (Ico_subset_Ico ha hb) fun n hn hn' => hf n (hz n ?_)
  simp only [mem_Ico] at hn hn'
  omega

/-- `∑_m w m = H ∑_n z n`. -/
lemma sum_w (hz : Supported z N) :
    ∑ m ∈ Ico (-(H : ℤ) + 1) N, w z H m = H * ∑ n ∈ Ico (0 : ℤ) N, z n := by
  simp only [w]
  rw [sum_comm]
  have : ∀ r ∈ range H, ∑ m ∈ Ico (-(H : ℤ) + 1) N, z (m + r) = ∑ n ∈ Ico (0 : ℤ) N, z n := by
    intro r hr
    rw [mem_range] at hr
    rw [sum_shift z]
    exact sum_supported hz z (fun _ h => h) (by omega) (by omega)
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]

/-- `∑_m |w m|² = ∑_{r, s < H} c (r - s)`. -/
lemma sum_norm_sq_w (hz : Supported z N) :
    ((∑ m ∈ Ico (-(H : ℤ) + 1) N, ‖w z H m‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ range H, ∑ s ∈ range H, c z N ((r : ℤ) - s) := by
  push_cast
  have h1 : ∀ m, ((‖w z H m‖ : ℂ)) ^ 2 =
      ∑ r ∈ range H, ∑ s ∈ range H, z (m + r) * conj (z (m + s)) := by
    intro m
    rw [← Complex.mul_conj', w, map_sum, sum_mul_sum]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  calc ∑ m ∈ Ico (-(H : ℤ) + 1) N, z (m + r) * conj (z (m + s))
      = ∑ m ∈ Ico (-(H : ℤ) + 1) N,
          (fun n => z (n + ((r : ℤ) - s)) * conj (z n)) (m + s) :=
        sum_congr rfl fun m _ => by
          beta_reduce; rw [show m + (s : ℤ) + ((r : ℤ) - s) = m + r by ring]
    _ = ∑ n ∈ Ico (-(H : ℤ) + 1 + s) (N + s), z (n + ((r : ℤ) - s)) * conj (z n) :=
        sum_shift (fun n => z (n + ((r : ℤ) - s)) * conj (z n)) _ _ _
    _ = c z N ((r : ℤ) - s) :=
        sum_supported hz _ (fun n h => by simp [h]) (by omega) (by omega)


lemma card_window (hH : 1 ≤ H) : (#(Ico (-(H : ℤ) + 1) N) : ℝ) = N + H - 1 := by
  have h := Int.card_Ico_of_le (a := -(H : ℤ) + 1) (b := N) (by omega)
  have h2 := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h2
  rw [h2]
  ring

/-- **van der Corput's inequality**, window form:
`H² |∑ z|² ≤ (N + H - 1) ∑_m |∑_{r < H} z (m + r)|²`. -/
theorem sq_norm_sum_le (hz : Supported z N) (hH : 1 ≤ H) :
    (H : ℝ) ^ 2 * ‖∑ n ∈ Ico (0 : ℤ) N, z n‖ ^ 2 ≤
      (N + H - 1) * ∑ m ∈ Ico (-(H : ℤ) + 1) N, ‖w z H m‖ ^ 2 := by
  have h1 : (H : ℝ) ^ 2 * ‖∑ n ∈ Ico (0 : ℤ) N, z n‖ ^ 2 =
      ‖∑ m ∈ Ico (-(H : ℤ) + 1) N, w z H m‖ ^ 2 := by
    rw [sum_w H hz, norm_mul, Complex.norm_natCast, mul_pow]
  rw [h1, ← card_window (N := N) (H := H) hH]
  calc ‖∑ m ∈ Ico (-(H : ℤ) + 1) N, w z H m‖ ^ 2
      ≤ (∑ m ∈ Ico (-(H : ℤ) + 1) N, ‖w z H m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- Counting pairs `(r, s) ∈ [0, H)²` with `r - s = h`. -/
lemma card_fiber (h : ℤ) :
    #{x ∈ range H ×ˢ range H | (x.1 : ℤ) - x.2 = h} = H - h.natAbs := by
  rcases Int.eq_nat_or_neg h with ⟨a, rfl | rfl⟩
  · rw [Int.natAbs_natCast, ← card_range (H - a)]
    symm
    refine card_nbij' (fun k => (k + a, k)) (fun x => x.2) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [coe_range, Set.mem_Iio, coe_filter, mem_product, mem_range,
        Set.mem_ofPred_eq] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, by push_cast; ring⟩
    · intro x hx
      simp only [coe_range, Set.mem_Iio, coe_filter, mem_product, mem_range,
        Set.mem_ofPred_eq] at hx ⊢
      omega
    · intro k _; rfl
    · intro x hx
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hx
      ext
      · simp only; omega
      · rfl
  · rw [Int.natAbs_neg, Int.natAbs_natCast, ← card_range (H - a)]
    symm
    refine card_nbij' (fun k => (k, k + a)) (fun x => x.1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [coe_range, Set.mem_Iio, coe_filter, mem_product, mem_range,
        Set.mem_ofPred_eq] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, by push_cast; ring⟩
    · intro x hx
      simp only [coe_range, Set.mem_Iio, coe_filter, mem_product, mem_range,
        Set.mem_ofPred_eq] at hx ⊢
      omega
    · intro k _; rfl
    · intro x hx
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hx
      ext
      · rfl
      · simp only; omega

/-- `∑_{r, s < H} g (r - s) = ∑_{|h| < H} (H - |h|) g h`. -/
lemma sum_sub_eq (g : ℤ → ℝ) :
    ∑ r ∈ range H, ∑ s ∈ range H, g ((r : ℤ) - s) =
      ∑ h ∈ Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * g h := by
  have hp := sum_product (range H) (range H) (fun x : ℕ × ℕ => g ((x.1 : ℤ) - x.2))
  simp only at hp
  rw [← hp]
  rw [← sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => (x.1 : ℤ) - x.2) (t := Ioo (-(H : ℤ)) H)]
  · refine sum_congr rfl fun h hh => ?_
    rw [mem_Ioo] at hh
    have hfib : ∑ x ∈ range H ×ˢ range H with (x.1 : ℤ) - x.2 = h, g ((x.1 : ℤ) - x.2) =
        ∑ x ∈ range H ×ˢ range H with (x.1 : ℤ) - x.2 = h, g h :=
      sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    rw [hfib, sum_const, card_fiber, nsmul_eq_mul]
    congr 1
    have hle : h.natAbs ≤ H := by omega
    rw [Nat.cast_sub hle, Nat.cast_natAbs, Int.cast_abs]
  · intro x hx
    simp only [mem_product, mem_range] at hx
    simp only [mem_Ioo]
    omega

/-- **van der Corput's inequality**: for `z` supported on `[0, N)` and `H ≥ 1`,
`H² |∑_n z n|² ≤ (N + H - 1) ∑_{|h| < H} (H - |h|) |∑_n z (n + h) conj (z n)|`. -/
theorem van_der_corput (hz : Supported z N) (hH : 1 ≤ H) :
    (H : ℝ) ^ 2 * ‖∑ n ∈ Ico (0 : ℤ) N, z n‖ ^ 2 ≤
      (N + H - 1) * ∑ h ∈ Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * ‖c z N h‖ := by
  refine (sq_norm_sum_le H hz hH).trans ?_
  have hN : (0 : ℝ) ≤ N + H - 1 := by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  refine mul_le_mul_of_nonneg_left ?_ hN
  rw [← sum_sub_eq H (fun h => ‖c z N h‖)]
  have h := sum_norm_sq_w H hz
  have hre : ∑ m ∈ Ico (-(H : ℤ) + 1) N, ‖w z H m‖ ^ 2 =
      (∑ r ∈ range H, ∑ s ∈ range H, c z N ((r : ℤ) - s)).re := by
    rw [← h, Complex.ofReal_re]
  rw [hre]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => norm_sum_le _ _)

end VanDerCorput
