/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.TrotterCommutator
import FTQCLean.ForMathlib.Numerics.TrotterMultiTerm
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Trotter error for unitary dynamics

Let `𝔸` be a C*-algebra (for instance `B(ℋ)` or `n × n` complex matrices with the operator
norm), and let `A, B ∈ 𝔸` be **skew-adjoint**, so that `A = -i H₁ t`, `B = -i H₂ t` for
Hamiltonians `H₁, H₂`. Then every `exp (r A)`, `exp (r B)`, `exp (r (A + B))` is unitary, of norm
one, and the exponential growth factor `e^S` of the general bounds disappears.
With `S = ‖A‖ + ‖B‖`, `n ≥ S` and `n > 0`:

* `trotter_error`: `‖e^{A+B} - (e^{A/n} e^{B/n})ⁿ‖ ≤ ‖[A, B]‖ / (2n) + 2 S³ / n²`.
* `trotter_error_list`: for a list of skew-adjoint terms `A₁, …, A_L` with
  `S = ∑ ‖Aⱼ‖`, `‖e^{∑ Aⱼ} - (e^{A₁/n} ⋯ e^{A_L/n})ⁿ‖ ≤ 2 S² / n`, independently of `L`.
* `strang_error`:
  `‖e^{A+B} - (e^{A/2n} e^{B/n} e^{A/2n})ⁿ‖ ≤ 20 S³ / n²`.

For `e^{-iHt}` with `H = H₁ + H₂` this gives the number of Trotter steps
`n = O(t² ‖[H₁, H₂]‖ / ε + t^{3/2} / ε^{1/2})` (first order) and `n = O(t^{3/2} / ε^{1/2})`
(Strang) for accuracy `ε`.

## References

* S. Lloyd, *Universal quantum simulators*, Science 273 (1996).
* A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator
  scaling*, Phys. Rev. X 11 (2021).
-/

open NormedSpace

namespace TrotterUnitary

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
  [CStarRing 𝔸] [Nontrivial 𝔸] [StarModule ℝ 𝔸]

omit [StarModule ℝ 𝔸] in
/-- The exponential of a skew-adjoint element has norm one. -/
lemma norm_exp_skew {x : 𝔸} (hx : x ∈ skewAdjoint 𝔸) : ‖exp x‖ = 1 := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact CStarRing.norm_of_mem_unitary (exp_mem_unitary_of_mem_skewAdjoint hx)

omit [StarRing 𝔸] [CStarRing 𝔸] [Nontrivial 𝔸] [StarModule ℝ 𝔸] in
lemma exp_pow {x : 𝔸} {n : ℕ} (hn : (n : ℝ) ≠ 0) : exp x = exp ((n : ℝ)⁻¹ • x) ^ n := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  rw [← exp_nsmul]; congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn, one_smul]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [StarModule ℝ 𝔸] in
lemma n_mul_pow_le {X Y : 𝔸} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (n : ℕ) :
    ‖X ^ n - Y ^ n‖ ≤ n * ‖Y - X‖ := by
  rcases n with _ | m
  · simp
  · have h := TrotterError.norm_pow_sub_pow_le hX hY m
    rw [one_pow, mul_one, norm_sub_rev X Y] at h
    push_cast; exact h

/-- **Commutator-scaling Trotter error for unitary dynamics.** -/
theorem trotter_error {A B : 𝔸} (hA : A ∈ skewAdjoint 𝔸) (hB : B ∈ skewAdjoint 𝔸) {n : ℕ}
    (hn : 0 < n) (hS : ‖A‖ + ‖B‖ ≤ n) :
    ‖exp (A + B) - (exp ((n : ℝ)⁻¹ • A) * exp ((n : ℝ)⁻¹ • B)) ^ n‖ ≤
      ‖A * B - B * A‖ / (2 * n) + 2 * (‖A‖ + ‖B‖) ^ 3 / (n : ℝ) ^ 2 := by
  set S := ‖A‖ + ‖B‖
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a := (n : ℝ)⁻¹ • A
  set b := (n : ℝ)⁻¹ • B
  have ha : a ∈ skewAdjoint 𝔸 := skewAdjoint.smul_mem _ hA
  have hb : b ∈ skewAdjoint 𝔸 := skewAdjoint.smul_mem _ hB
  have hna : ‖a‖ = ‖A‖ / n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn')]; ring
  have hnb : ‖b‖ = ‖B‖ / n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn')]; ring
  have hs : ‖a‖ + ‖b‖ = S / n := by rw [hna, hnb]; ring
  have hs1 : ‖a‖ + ‖b‖ ≤ 1 := by rw [hs, div_le_one hn']; exact hS
  have hcomm : ‖a * b - b * a‖ = ‖A * B - B * A‖ / (n : ℝ) ^ 2 := by
    simp only [a, b, smul_mul_smul_comm, ← smul_sub]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hsum : a + b = (n : ℝ)⁻¹ • (A + B) := by rw [smul_add]
  rw [exp_pow (x := A + B) hn'.ne', ← hsum]
  have hX : ‖exp (a + b)‖ ≤ 1 := (norm_exp_skew (add_mem ha hb)).le
  have hY : ‖exp a * exp b‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by rw [norm_exp_skew ha, norm_exp_skew hb, one_mul])
  have htel := n_mul_pow_le hX hY n
  have hloc := TrotterCommutator.local_error hs1
  rw [hcomm, hs] at hloc
  calc ‖exp (a + b) ^ n - (exp a * exp b) ^ n‖
      ≤ n * ‖exp a * exp b - exp (a + b)‖ := htel
    _ ≤ n * (‖A * B - B * A‖ / (n : ℝ) ^ 2 / 2 + 2 * (S / n) ^ 3) := by gcongr
    _ = ‖A * B - B * A‖ / (2 * n) + 2 * S ^ 3 / (n : ℝ) ^ 2 := by field_simp

/-- **Strang splitting error for unitary dynamics.** -/
theorem strang_error {A B : 𝔸} (hA : A ∈ skewAdjoint 𝔸) (hB : B ∈ skewAdjoint 𝔸) {n : ℕ}
    (hn : 0 < n) (hS : ‖A‖ + ‖B‖ ≤ n) :
    ‖exp (A + B) - (exp ((2 * (n : ℝ))⁻¹ • A) * exp ((n : ℝ)⁻¹ • B) *
        exp ((2 * (n : ℝ))⁻¹ • A)) ^ n‖ ≤ 20 * (‖A‖ + ‖B‖) ^ 3 / (n : ℝ) ^ 2 := by
  set S := ‖A‖ + ‖B‖
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set u := (2 * (n : ℝ))⁻¹ • A
  set b := (n : ℝ)⁻¹ • B
  have hu' : u ∈ skewAdjoint 𝔸 := skewAdjoint.smul_mem _ hA
  have hb' : b ∈ skewAdjoint 𝔸 := skewAdjoint.smul_mem _ hB
  have hu : ‖u‖ = ‖A‖ / (2 * n) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
  have hb : ‖b‖ = ‖B‖ / n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn')]; ring
  have hs : 2 * ‖u‖ + ‖b‖ = S / n := by rw [hu, hb]; field_simp; ring
  have hs1 : 2 * ‖u‖ + ‖b‖ ≤ 1 := by rw [hs, div_le_one hn']; exact hS
  have hsum : u + u + b = (n : ℝ)⁻¹ • (A + B) := by
    have h2 : (2 * (n : ℝ))⁻¹ + (2 * (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by field_simp; norm_num
    simp only [u, b]
    rw [← add_smul, h2, smul_add]
  rw [exp_pow (x := A + B) hn'.ne', ← hsum]
  have hX : ‖exp (u + u + b)‖ ≤ 1 :=
    (norm_exp_skew (add_mem (add_mem hu' hu') hb')).le
  have hY : ‖exp u * exp b * exp u‖ ≤ 1 := by
    refine (StrangSplitting.norm_mul3_le _ _ _).trans ?_
    rw [norm_exp_skew hu', norm_exp_skew hb', one_mul, one_mul]
  have htel := n_mul_pow_le hX hY n
  have hloc := StrangSplitting.local_error hs1
  rw [hs] at hloc
  calc ‖exp (u + u + b) ^ n - (exp u * exp b * exp u) ^ n‖
      ≤ n * ‖exp u * exp b * exp u - exp (u + u + b)‖ := htel
    _ ≤ n * (20 * (S / n) ^ 3) := by gcongr
    _ = 20 * S ^ 3 / (n : ℝ) ^ 2 := by field_simp

omit [StarModule ℝ 𝔸] in
lemma norm_prod_exp_le {l : List 𝔸} (hl : ∀ x ∈ l, x ∈ skewAdjoint 𝔸) :
    ‖(l.map exp).prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_exp_skew (hl b List.mem_cons_self), one_mul]
    exact ih fun x hx => hl x (List.mem_cons_of_mem _ hx)

/-- **First-order Trotter error for `L` skew-adjoint terms**: `≤ 2 S² / n`. -/
theorem trotter_error_list {A : List 𝔸} (hA : ∀ x ∈ A, x ∈ skewAdjoint 𝔸) {n : ℕ} (hn : 0 < n)
    (hS : TrotterMultiTerm.normSum A ≤ n) :
    ‖exp A.sum - ((A.map ((n : ℝ)⁻¹ • ·)).map exp).prod ^ n‖ ≤
      2 * TrotterMultiTerm.normSum A ^ 2 / n := by
  set S := TrotterMultiTerm.normSum A
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a := A.map ((n : ℝ)⁻¹ • ·)
  have ha : ∀ x ∈ a, x ∈ skewAdjoint 𝔸 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact skewAdjoint.smul_mem _ (hA y hy)
  have hs : TrotterMultiTerm.normSum a = S / n := by
    rw [TrotterMultiTerm.normSum_smul _ (inv_nonneg.2 hn'.le)]; ring
  have hs1 : TrotterMultiTerm.normSum a ≤ 1 := by rw [hs, div_le_one hn']; exact hS
  have hsum : a.sum = (n : ℝ)⁻¹ • A.sum := List.smul_sum.symm
  rw [exp_pow (x := A.sum) hn'.ne', ← hsum]
  have hsk : a.sum ∈ skewAdjoint 𝔸 := by
    rw [hsum]; exact skewAdjoint.smul_mem _ (AddSubgroup.list_sum_mem _ hA)
  have hX : ‖exp a.sum‖ ≤ 1 := (norm_exp_skew hsk).le
  have htel := n_mul_pow_le hX (norm_prod_exp_le ha) n
  have hloc := TrotterMultiTerm.local_error_sq a hs1
  rw [hs] at hloc
  calc ‖exp a.sum ^ n - (a.map exp).prod ^ n‖
      ≤ n * ‖(a.map exp).prod - exp a.sum‖ := htel
    _ ≤ n * (2 * (S / n) ^ 2) := by gcongr
    _ = 2 * S ^ 2 / n := by field_simp

end TrotterUnitary
