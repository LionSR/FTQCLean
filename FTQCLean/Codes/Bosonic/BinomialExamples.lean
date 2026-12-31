/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.BinomialGain

/-!
# The printed binomial codes and mixed loss and gain errors

The binomial codes of Michael et al. (arXiv:1602.00008v3) with `N = 1, 2` as they are printed in
eqs. (2), (3) and (5), with their error words, and the correction of combinations of the operators
`(a†)^j a^k`, eq. (12).

## Main statements

* `Fock.Binomial.corrects_creation_annihilation`: eq. (12) with corrected conditions.
* `Fock.Binomial.not_corrects_creation_add_numOp_sq`: the example below eq. (12), `a† + n̂²`, needs
  more than `N ≥ 2`.
* `Fock.Binomial.corrects_two_two_loss`, `corrects_two_two_loss_gain`, `corrects_two_one`: the
  error sets of the codes (3) and (5).
* `Fock.Binomial.numOp_mulVec_word_two_two`: the dephased state (4).
-/

open Matrix

namespace Fock

namespace Binomial

/-! ### Mixed errors -/

/-- `(a†)^j a^k` on the truncated Fock space. -/
theorem creation_pow_mul_annihilation_pow_apply (D j k : ℕ) (m n : Fin D) :
    (creation D ^ j * annihilation D ^ k) m n =
      if (n : ℕ) + j = m + k ∧ j ≤ m then
        ((Real.sqrt ((m : ℕ).descFactorial j) * Real.sqrt ((n : ℕ).descFactorial k) : ℝ) : ℂ)
      else 0 := by
  rw [creation_pow, annihilation_pow, Matrix.mul_apply]
  simp only [gainOp_apply, lossOp]
  by_cases h : (n : ℕ) + j = m + k ∧ j ≤ m
  · obtain ⟨h1, h2⟩ := h
    rw [ite_eq_left ⟨h1, h2⟩, Finset.sum_eq_single ⟨(m : ℕ) - j, by omega⟩]
    · rw [ite_eq_left (by simp only; omega), ite_eq_left (by simp only; omega),
        Complex.ofReal_mul]
    · intro x _ hx
      rw [ite_eq_right fun h3 => hx (Fin.ext (by simp only; omega)), zero_mul]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h3 : (x : ℕ) + j = m
    · rw [ite_eq_right (show ¬ (x : ℕ) + k = n by omega), mul_zero]
    · rw [ite_eq_right h3, zero_mul]

open Polynomial in
theorem sum_coeff_smul_numOp_pow_mul_apply (D : ℕ) (P : ℂ[X]) (A : Matrix (Fin D) (Fin D) ℂ)
    (m n : Fin D) :
    (∑ d ∈ Finset.range (P.natDegree + 1), P.coeff d • (numOp D ^ d * A)) m n =
      P.eval ((m : ℕ) : ℂ) * A m n := by
  rw [Matrix.sum_apply, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.smul_apply, numOp_pow, Matrix.diagonal_mul, smul_eq_mul, mul_assoc]

/-- `(a†)^j a^k = P(n̂) a^(k-j)` for `j ≤ k`, with `P(x) = x (x-1) ⋯ (x-j+1)`. -/
theorem creation_pow_mul_annihilation_pow_of_le (D : ℕ) {j k : ℕ} (h : j ≤ k) :
    creation D ^ j * annihilation D ^ k =
      ∑ d ∈ Finset.range ((descPochhammer ℂ j).natDegree + 1),
        (descPochhammer ℂ j).coeff d • lossDephOp D (k - j) d := by
  ext m n
  refine Eq.trans ?_ (sum_coeff_smul_numOp_pow_mul_apply D _ _ m n).symm
  rw [creation_pow_mul_annihilation_pow_apply, descPochhammer_eval_eq_descFactorial, lossOp]
  by_cases h1 : (m : ℕ) + (k - j) = n
  · rw [ite_eq_left h1]
    have h2 : (n : ℕ).descFactorial k =
        (n : ℕ).descFactorial (k - j) * (m : ℕ).descFactorial j := by
      have h3 := Nat.descFactorial_mul_descFactorial (n := n) (Nat.sub_le k j)
      rw [← h3, show k - (k - j) = j by omega, show (n : ℕ) - (k - j) = m by omega, mul_comm]
    by_cases h4 : j ≤ (m : ℕ)
    · rw [ite_eq_left ⟨by omega, h4⟩, h2, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        mul_left_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
      push_cast
      rfl
    · rw [ite_eq_right fun h5 => h4 h5.2, Nat.descFactorial_eq_zero_iff_lt.2 (by omega),
        Nat.cast_zero, zero_mul]
  · rw [ite_eq_right h1, ite_eq_right (by omega), mul_zero]

open Polynomial in
/-- `(a†)^j a^k = P(n̂) (a†)^(j-k)` for `k ≤ j`, with
`P(x) = y (y-1) ⋯ (y-k+1)` for `y = x - (j - k)`. -/
theorem creation_pow_mul_annihilation_pow_of_ge (D : ℕ) {j k : ℕ} (h : k ≤ j) :
    creation D ^ j * annihilation D ^ k =
      ∑ d ∈ Finset.range (((descPochhammer ℂ k).comp (X - C ((j - k : ℕ) : ℂ))).natDegree + 1),
        ((descPochhammer ℂ k).comp (X - C ((j - k : ℕ) : ℂ))).coeff d • gainErr D (j - k) d := by
  ext m n
  refine Eq.trans ?_ (sum_coeff_smul_numOp_pow_mul_apply D _ _ m n).symm
  rw [creation_pow_mul_annihilation_pow_apply, gainOp_apply]
  by_cases h1 : (n : ℕ) + (j - k) = m
  · rw [ite_eq_left h1, eval_comp, eval_sub, eval_X, eval_C,
      show (((m : ℕ) : ℂ) - ((j - k : ℕ) : ℂ)) = ((n : ℕ) : ℂ) by rw [← h1]; push_cast; ring,
      descPochhammer_eval_eq_descFactorial]
    have h2 : (m : ℕ).descFactorial j =
        (m : ℕ).descFactorial (j - k) * (n : ℕ).descFactorial k := by
      have h3 := Nat.descFactorial_mul_descFactorial (n := m) (Nat.sub_le j k)
      rw [← h3, show j - (j - k) = k by omega, show (m : ℕ) - (j - k) = n by omega, mul_comm]
    by_cases h4 : j ≤ (m : ℕ)
    · rw [ite_eq_left ⟨by omega, h4⟩, h2, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
      push_cast
      rfl
    · rw [ite_eq_right fun h5 => h4 h5.2, (Nat.descFactorial_eq_zero_iff_lt (n := n)).2 (by omega),
        Nat.cast_zero, zero_mul]
  · rw [ite_eq_right h1, ite_eq_right (by omega), mul_zero]

/-- **Correction of mixed errors** (arXiv:1602.00008v3, eq. (12), corrected): if `L + G ≤ S`, the
binomial code corrects all linear combinations of the operators `(a†)^j a^k` with
`-L ≤ j - k ≤ G` and `j + k ≤ N`. The printed conditions `0 ≤ j - k ≤ G`, `0 ≤ k - j ≤ L` allow only
`j = k`. -/
theorem corrects_creation_annihilation (N S : ℕ) {D : ℕ} (L G : ℕ) (hD : dim N S + G ≤ D)
    (hS : L + G ≤ S) :
    QCode.Corrects (codeIn N S D) (Submodule.span ℂ
      {E | ∃ j k, j ≤ k + G ∧ k ≤ j + L ∧ j + k ≤ N ∧ E = creation D ^ j * annihilation D ^ k} :
        Set (Matrix (Fin D) (Fin D) ℂ)) := by
  rw [QCode.corrects_span_iff]
  refine (corrects_shift_dephasing N S L G hD hS).of_subset_span ?_
  rintro _ ⟨j, k, hG, hL, hN, rfl⟩
  rcases le_total j k with h | h
  · rw [creation_pow_mul_annihilation_pow_of_le D h]
    refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inl ⟨k - j, d, by omega, ?_, rfl⟩))
    rw [descPochhammer_natDegree, Finset.mem_range] at hd
    omega
  · rw [creation_pow_mul_annihilation_pow_of_ge D h]
    refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr ⟨j - k, d, by omega, ?_, rfl⟩))
    rw [Polynomial.natDegree_comp, descPochhammer_natDegree, Polynomial.natDegree_X_sub_C, mul_one,
      Finset.mem_range] at hd
    omega

/-! ### The example `a† + n̂²` -/

theorem ofReal_sqrt_mul_self (n : ℕ) :
    ((Real.sqrt n : ℝ) : ℂ) * (Real.sqrt n : ℝ) = n := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

theorem sqrt_div_four (x : ℝ) : Real.sqrt (x / 2 ^ 2) = Real.sqrt x / 2 := by
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]

theorem creation_add_numOp_sq_mulVec_apply (i : Fin 2) (m : Fin 8) :
    ((creation 8 + numOp 8 ^ 2) *ᵥ wordIn 2 1 8 i) m =
    (Real.sqrt ((m : ℕ).descFactorial 1) : ℂ) * amp 2 1 i ((m : ℕ) - 1) +
      ((m : ℕ) : ℂ) ^ 2 * amp 2 1 i m := by
  rw [add_mulVec, Pi.add_apply, ← pow_one (creation 8), creation_pow, numOp_pow,
    mulVec_diagonal]
  congr 1
  exact gainOp_mulVec_apply 8 1 (fun n => (amp 2 1 i n : ℂ)) m

theorem creation_add_numOp_sq_mulVec_zero :
    (creation 8 + numOp 8 ^ 2) *ᵥ wordIn 2 1 8 0 =
    ![0, 1 / 2, 0, 0, 8 * (Real.sqrt 3 : ℂ), (Real.sqrt 5 * Real.sqrt 3 / 2 : ℝ), 0, 0] := by
  funext m
  rw [creation_add_numOp_sq_mulVec_apply]
  fin_cases m <;> simp [amp]
  · ring
  · ring

theorem creation_add_numOp_sq_mulVec_one :
    (creation 8 + numOp 8 ^ 2) *ᵥ wordIn 2 1 8 1 =
    ![0, 0, 2 * (Real.sqrt 3 : ℂ), 3 / 2, 0, 0, 18, (Real.sqrt 7 / 2 : ℝ)] := by
  funext m
  rw [creation_add_numOp_sq_mulVec_apply]
  fin_cases m <;> simp [amp]
  · ring
  · linear_combination (1 / 2 : ℂ) * ofReal_sqrt_mul_self 3
  · ring
  · ring

/-- **The condition `N ≥ 2` is not enough for `a† + n̂²`.** The binomial code with `N = 2`, `S = 1`
does not correct the error `a† + n̂²`: the expectation values of `A† A` in the two codewords are
`196` and `340`. The source (arXiv:1602.00008v3, below eq. (12)) asks for `G ≥ 1`, `N ≥ 2`,
`L ≥ 0`. The operator `n̂²` contains `(a†)² a²`, so `corrects_creation_annihilation` needs
`N ≥ 4`. -/
theorem not_corrects_creation_add_numOp_sq :
    ¬ QCode.Corrects (codeIn 2 1 8) {creation 8 + numOp 8 ^ 2} := by
  intro h
  obtain ⟨c, hc⟩ := QCode.corrects_iff_forall_exists.1 h _ rfl _ rfl
  have hm : ∀ i, wordIn 2 1 8 i ∈ codeIn 2 1 8 := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hw : ∀ i, star (wordIn 2 1 8 i) ⬝ᵥ wordIn 2 1 8 i = 1 := fun i => by
    simpa using wordIn_orthonormal 2 1 (D := 8) (by norm_num [dim]) i i
  have h0 := hc _ (hm 0) _ (hm 0)
  have h1 := hc _ (hm 1) _ (hm 1)
  rw [hw, mul_one] at h0 h1
  have s3 : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have s5 : (Real.sqrt 5 : ℂ) * Real.sqrt 5 = 5 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have s7 : (Real.sqrt 7 : ℂ) * Real.sqrt 7 = 7 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have v0 : c = 196 := by
    rw [← h0, creation_add_numOp_sq_mulVec_zero]
    simp only [dotProduct, Fin.sum_univ_eight, Pi.star_apply]
    simp
    linear_combination (64 + (5 : ℂ) / 4) * s3 + (Real.sqrt 3 * Real.sqrt 3 / 4 : ℂ) * s5
  have v1 : c = 340 := by
    rw [← h1, creation_add_numOp_sq_mulVec_one]
    simp only [dotProduct, Fin.sum_univ_eight, Pi.star_apply]
    simp
    linear_combination 4 * s3 + (1 / 4 : ℂ) * s7
  rw [v0] at v1
  norm_num at v1

/-! ### The printed codes -/

theorem annihilation_mulVec_word_apply (N S : ℕ) (i : Fin 2) (m : Fin (dim N S)) :
    (annihilation (dim N S) *ᵥ word N S i) m =
      ((Real.sqrt ((m : ℕ) + 1) : ℝ) : ℂ) * amp N S i ((m : ℕ) + 1) := by
  have h := lossOp_mulVec_apply (dim N S) 1 (fun n => (amp N S i n : ℂ))
    (fun n hn => by rw [amp_eq_zero_of_le N S hn, Complex.ofReal_zero]) m
  rw [Nat.descFactorial_one, Nat.cast_add, Nat.cast_one] at h
  exact h

/-- The error words of the code (2): `a |W_0⟩ = √2 |3⟩` (arXiv:1602.00008v3, §I). -/
theorem annihilation_mulVec_kitten_zero :
    annihilation (dim 1 1) *ᵥ word 1 1 0 =
      fun m : Fin (dim 1 1) => if (m : ℕ) = 3 then (Real.sqrt 2 : ℂ) else 0 := by
  have key : (Real.sqrt (3 + 1) : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = Real.sqrt 2 := by
    have h : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
    rw [show ((3 : ℝ) + 1) = 2 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    push_cast
    field_simp
  funext m
  rw [annihilation_mulVec_word_apply]
  fin_cases m <;> simp [amp, key]

/-- The error words of the code (2): `a |W_1⟩ = √2 |1⟩` (arXiv:1602.00008v3, §I). -/
theorem annihilation_mulVec_kitten_one :
    annihilation (dim 1 1) *ᵥ word 1 1 1 =
      fun m : Fin (dim 1 1) => if (m : ℕ) = 1 then (Real.sqrt 2 : ℂ) else 0 := by
  funext m
  rw [annihilation_mulVec_word_apply]
  fin_cases m <;> simp [amp]
  norm_num

/-- `|W_0⟩ = (|0⟩ + √3 |6⟩)/2` (arXiv:1602.00008v3, eq. (3)). -/
theorem word_two_two_zero : word 2 2 0 = fun m : Fin (dim 2 2) =>
    if (m : ℕ) = 0 then (1 / 2 : ℂ) else if (m : ℕ) = 6 then (Real.sqrt 3 / 2 : ℂ) else 0 := by
  funext m
  fin_cases m <;> simp [word, amp]

/-- `|W_1⟩ = (√3 |3⟩ + |9⟩)/2` (arXiv:1602.00008v3, eq. (3)). -/
theorem word_two_two_one : word 2 2 1 = fun m : Fin (dim 2 2) =>
    if (m : ℕ) = 3 then (Real.sqrt 3 / 2 : ℂ) else if (m : ℕ) = 9 then (1 / 2 : ℂ) else 0 := by
  funext m
  fin_cases m <;> simp [word, amp]

/-- `|W_0⟩ = (|0⟩ + √3 |4⟩)/2` (arXiv:1602.00008v3, eq. (5)). -/
theorem word_two_one_zero : word 2 1 0 = fun m : Fin (dim 2 1) =>
    if (m : ℕ) = 0 then (1 / 2 : ℂ) else if (m : ℕ) = 4 then (Real.sqrt 3 / 2 : ℂ) else 0 := by
  funext m
  fin_cases m <;> simp [word, amp]

/-- `|W_1⟩ = (√3 |2⟩ + |6⟩)/2` (arXiv:1602.00008v3, eq. (5)). -/
theorem word_two_one_one : word 2 1 1 = fun m : Fin (dim 2 1) =>
    if (m : ℕ) = 2 then (Real.sqrt 3 / 2 : ℂ) else if (m : ℕ) = 6 then (1 / 2 : ℂ) else 0 := by
  funext m
  fin_cases m <;> simp [word, amp]

/-- The error words of the code (3): `a |W_0⟩ = (3/√2) |5⟩` (arXiv:1602.00008v3, §I). -/
theorem annihilation_mulVec_word_two_two_zero :
    annihilation (dim 2 2) *ᵥ word 2 2 0 =
      (3 / Real.sqrt 2 : ℂ) • fun m : Fin (dim 2 2) => if (m : ℕ) = 5 then 1 else 0 := by
  have key : (Real.sqrt (5 + 1) : ℂ) * ((Real.sqrt 3 : ℂ) / 2) = 3 / Real.sqrt 2 := by
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
    rw [show ((5 : ℝ) + 1) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), eq_div_iff h2]
    push_cast
    linear_combination (Real.sqrt 3 * Real.sqrt 3 / 2 : ℂ) * ofReal_sqrt_mul_self 2 +
      ofReal_sqrt_mul_self 3
  funext m
  rw [annihilation_mulVec_word_apply]
  fin_cases m <;> simp [amp, key]

/-- The error words of the code (3): `a |W_1⟩ = (3/√2) (|2⟩ + |8⟩)/√2`
(arXiv:1602.00008v3, §I). -/
theorem annihilation_mulVec_word_two_two_one :
    annihilation (dim 2 2) *ᵥ word 2 2 1 =
      (3 / Real.sqrt 2 : ℂ) • fun m : Fin (dim 2 2) =>
        if (m : ℕ) = 2 ∨ (m : ℕ) = 8 then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  have h2 := ofReal_sqrt_mul_self 2
  push_cast at h2
  have key : (Real.sqrt (2 + 1) : ℂ) * ((Real.sqrt 3 : ℂ) / 2) =
      3 / Real.sqrt 2 * (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [show ((2 : ℝ) + 1) = 3 by norm_num, ← div_eq_mul_inv, div_div, h2]
    linear_combination (1 / 2 : ℂ) * ofReal_sqrt_mul_self 3
  have key' : (Real.sqrt (8 + 1) : ℂ) * (2 : ℂ)⁻¹ = 3 / Real.sqrt 2 * (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [show ((8 : ℝ) + 1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), ← div_eq_mul_inv,
      ← div_eq_mul_inv, div_div, h2]
    norm_num
  funext m
  rw [annihilation_mulVec_word_apply]
  fin_cases m <;> simp [amp, key, key']

/-- The dephasing error word of `|W_0⟩`: `(√3 |0⟩ - |6⟩)/2` (arXiv:1602.00008v3, §I). -/
noncomputable def dephasedZero : Fin (dim 2 2) → ℂ := fun m =>
  if (m : ℕ) = 0 then (Real.sqrt 3 / 2 : ℂ) else if (m : ℕ) = 6 then (-1 / 2 : ℂ) else 0

/-- The dephasing error word of `|W_1⟩`: `(|3⟩ - √3 |9⟩)/2` (arXiv:1602.00008v3, §I). -/
noncomputable def dephasedOne : Fin (dim 2 2) → ℂ := fun m =>
  if (m : ℕ) = 3 then (1 / 2 : ℂ) else if (m : ℕ) = 9 then (-Real.sqrt 3 / 2 : ℂ) else 0

/-- The dephased state (arXiv:1602.00008v3, eq. (4)), before normalization: for
`ψ = u W_0 + v W_1`,
`n̂ ψ = 3√3 (u (√3 W_0 - E_0)/2 + v (√3 W_1 - E_1)/2)`. -/
theorem numOp_mulVec_word_two_two (u v : ℂ) :
    numOp (dim 2 2) *ᵥ (u • word 2 2 0 + v • word 2 2 1) =
      (3 * Real.sqrt 3 : ℂ) • (u • ((1 / 2 : ℂ) • ((Real.sqrt 3 : ℂ) • word 2 2 0 - dephasedZero)) +
        v • ((1 / 2 : ℂ) • ((Real.sqrt 3 : ℂ) • word 2 2 1 - dephasedOne))) := by
  have s3 : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have key : (Real.sqrt 3 : ℂ) * (2 : ℂ)⁻¹ - (Real.sqrt 3 : ℂ) / 2 = 0 := by ring
  rw [word_two_two_zero, word_two_two_one]
  funext m
  rw [numOp, mulVec_diagonal]
  fin_cases m <;> simp [dephasedZero, dephasedOne, key]
  · linear_combination (-(3 / 4 : ℂ) * v * Real.sqrt 3) * s3
  · linear_combination (-(3 / 4 : ℂ) * u * Real.sqrt 3) * s3
  · linear_combination (-(3 / 2 : ℂ) * v) * s3

/-- The code (3) corrects `{1, a, a², n̂}` (arXiv:1602.00008v3, §I). -/
theorem corrects_two_two_loss :
    QCode.Corrects (code 2 2) {1, annihilation (dim 2 2), annihilation (dim 2 2) ^ 2,
      numOp (dim 2 2)} := by
  refine (corrects_loss_gain_dephasing (Dm := dim 2 2) 2 2 2 0 1 (by simp) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).mono ?_
  rintro _ (rfl | rfl | rfl | rfl)
  · exact Or.inl (Or.inl ⟨0, by norm_num, (pow_zero _).symm⟩)
  · exact Or.inl (Or.inl ⟨1, by norm_num, (pow_one _).symm⟩)
  · exact Or.inl (Or.inl ⟨2, by norm_num, rfl⟩)
  · exact Or.inr ⟨1, le_rfl, (pow_one _).symm⟩

/-- The code (3) corrects `{1, a, a†, n̂}` (arXiv:1602.00008v3, §I). The Fock space has room for
the photon that is gained. -/
theorem corrects_two_two_loss_gain {D : ℕ} (hD : dim 2 2 + 1 ≤ D) :
    QCode.Corrects (codeIn 2 2 D) {1, annihilation D, creation D, numOp D} := by
  refine (corrects_loss_gain_dephasing (Dm := D) 2 2 1 1 1 hD (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).mono ?_
  rintro _ (rfl | rfl | rfl | rfl)
  · exact Or.inl (Or.inl ⟨0, by norm_num, (pow_zero _).symm⟩)
  · exact Or.inl (Or.inl ⟨1, by norm_num, (pow_one _).symm⟩)
  · exact Or.inl (Or.inr ⟨1, by norm_num, (pow_one _).symm⟩)
  · exact Or.inr ⟨1, le_rfl, (pow_one _).symm⟩

/-- The code (5) corrects `{1, a, n̂}` (arXiv:1602.00008v3, eq. (5)). -/
theorem corrects_two_one :
    QCode.Corrects (code 2 1) {1, annihilation (dim 2 1), numOp (dim 2 1)} := by
  refine (corrects_loss_gain_dephasing (Dm := dim 2 1) 2 1 1 0 1 (by simp) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).mono ?_
  rintro _ (rfl | rfl | rfl)
  · exact Or.inl (Or.inl ⟨0, by norm_num, (pow_zero _).symm⟩)
  · exact Or.inl (Or.inl ⟨1, by norm_num, (pow_one _).symm⟩)
  · exact Or.inr ⟨1, le_rfl, (pow_one _).symm⟩

end Binomial

end Fock
