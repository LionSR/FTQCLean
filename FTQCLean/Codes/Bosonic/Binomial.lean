/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.Fock
import FTQCLean.Quantum.Code.Conditions

/-!
# Binomial codes correct photon loss

The binomial code with parameters `N, S` (Michael, Silveri, Brierley, Albert, Salmilehto, Jiang,
Girvin, arXiv:1602.00008v3, eq. (7)) encodes a qubit in one bosonic mode with codewords

`|W_{0/1}⟩ = ∑_{p even/odd, 0 ≤ p ≤ N+1} √(C(N+1, p) / 2^N) |p (S+1)⟩`.

Its photon numbers are multiples of the spacing `S + 1`, and at most `(N+1)(S+1)`, so the code
lives in the Fock space with at most `(N+1)(S+1)` photons. We prove that the code corrects the
loss of up to `L` photons, the error set `{1, a, a², …, a^L}`, whenever `L ≤ S` and `L ≤ N`
(arXiv:1602.00008v3, §II, the case `G = D = 0`): the Knill–Laflamme conditions
`⟨W_i| (a†)^ℓ a^{ℓ'} |W_j⟩ = c_ℓ δ_{ℓ ℓ'} δ_{i j}` hold.

* For `ℓ ≠ ℓ'` the two states `a^ℓ |W_i⟩` and `a^{ℓ'} |W_j⟩` are supported on photon numbers
  `≡ -ℓ` and `≡ -ℓ' (mod S+1)`, which differ since `|ℓ - ℓ'| ≤ L ≤ S`.
* For `ℓ = ℓ'` and `i ≠ j` the supports are disjoint, by parity of `p`.
* For `ℓ = ℓ'` and `i = j` the value is `∑_{p ≡ i} C(N+1, p) desc(p(S+1), ℓ) / 2^N`, which does
  not depend on `i` by the binomial identity `Fock.sum_even_choose_descFactorial_eq_sum_odd`
  (here `ℓ ≤ N` is used).

The smallest instance, `N = S = L = 1`, is the code `|W_0⟩ = (|0⟩ + |4⟩)/√2`, `|W_1⟩ = |2⟩`
(arXiv:1602.00008v3, eq. (2)).

## Main definitions

* `Fock.Binomial.dim N S`: the Fock space dimension `(N+1)(S+1) + 1`.
* `Fock.Binomial.word N S i`: the codeword `|W_i⟩`.
* `Fock.Binomial.code N S`: the code space, spanned by the two codewords.

## Main statements

* `Fock.Binomial.word_orthonormal`: the codewords are orthonormal.
* `Fock.Binomial.corrects_loss`: the code corrects `{a^ℓ : ℓ ≤ L}` for `L ≤ min(N, S)`.
* `Fock.Binomial.corrects_annihilation_pow`: the same, stated with powers of `a`.
* `Fock.Binomial.kitten_corrects`: the kitten code `N = S = 1` corrects one photon loss.
-/

open Finset Matrix

namespace Fock

namespace Binomial

variable (N S : ℕ)

/-- The dimension `(N+1)(S+1) + 1` of the Fock space holding the binomial code. -/
abbrev dim : ℕ := (N + 1) * (S + 1) + 1

/-- The amplitude of `|W_i⟩` at photon number `n`. -/
noncomputable def amp (i : ℕ) (n : ℕ) : ℝ :=
  if (S + 1) ∣ n ∧ n / (S + 1) ≤ N + 1 ∧ (n / (S + 1)) % 2 = i then
    Real.sqrt (((N + 1).choose (n / (S + 1)) : ℝ) / 2 ^ N) else 0

/-- The codeword `|W_i⟩` of the binomial code (arXiv:1602.00008v3, eq. (7)). -/
noncomputable def word (i : Fin 2) : Fin (dim N S) → ℂ := fun m => (amp N S i m : ℂ)

/-- The binomial code: the span of its two codewords. -/
noncomputable def code : QCode (Fin (dim N S)) := Submodule.span ℂ (Set.range (word N S))

theorem amp_eq_zero_of_le {i n : ℕ} (hn : dim N S ≤ n) : amp N S i n = 0 := by
  rw [amp, ite_eq_right]
  rintro ⟨⟨q, rfl⟩, hq, -⟩
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos S)] at hq
  have : (S + 1) * q ≤ (N + 1) * (S + 1) := by nlinarith
  change (N + 1) * (S + 1) + 1 ≤ _ at hn
  omega

theorem amp_mul_amp (i j n : ℕ) :
    amp N S i n * amp N S j n =
      if (S + 1) ∣ n ∧ n / (S + 1) ≤ N + 1 ∧ (n / (S + 1)) % 2 = i ∧ i = j then
        ((N + 1).choose (n / (S + 1)) : ℝ) / 2 ^ N else 0 := by
  unfold amp
  by_cases h : (S + 1) ∣ n ∧ n / (S + 1) ≤ N + 1
  · by_cases hpi : (n / (S + 1)) % 2 = i
    · by_cases hij : i = j
      · subst hij
        rw [ite_eq_left ⟨h.1, h.2, hpi⟩, ite_eq_left ⟨h.1, h.2, hpi, rfl⟩,
          Real.mul_self_sqrt (by positivity)]
      · rw [ite_eq_right (show ¬ ((S + 1) ∣ n ∧ n / (S + 1) ≤ N + 1 ∧ (n / (S + 1)) % 2 = j)
          by omega), mul_zero, ite_eq_right (by tauto)]
    · rw [ite_eq_right (show ¬ ((S + 1) ∣ n ∧ n / (S + 1) ≤ N + 1 ∧ (n / (S + 1)) % 2 = i)
        by tauto), zero_mul, ite_eq_right (by tauto)]
  · rw [ite_eq_right (by tauto), zero_mul, ite_eq_right (by tauto)]

/-- Two shifts of the codewords by different losses `ℓ ≠ ℓ' ≤ S` have disjoint supports. -/
theorem amp_mul_amp_shift_eq_zero {i j ℓ ℓ' : ℕ} (hℓ : ℓ ≤ S) (hℓ' : ℓ' ≤ S) (hne : ℓ ≠ ℓ')
    (m : ℕ) : amp N S i (m + ℓ) * amp N S j (m + ℓ') = 0 := by
  unfold amp
  by_cases h1 : (S + 1) ∣ (m + ℓ)
  · by_cases h2 : (S + 1) ∣ (m + ℓ')
    · exfalso
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := (Nat.dvd_sub h2 h1)
        rw [show m + ℓ' - (m + ℓ) = ℓ' - ℓ by omega] at this
        have := Nat.le_of_dvd (by omega) this
        omega
      · have := (Nat.dvd_sub h1 h2)
        rw [show m + ℓ - (m + ℓ') = ℓ - ℓ' by omega] at this
        have := Nat.le_of_dvd (by omega) this
        omega
    · rw [ite_eq_right (show ¬ ((S + 1) ∣ (m + ℓ') ∧ _) from fun h => h2 h.1), mul_zero]
  · rw [ite_eq_right (show ¬ ((S + 1) ∣ (m + ℓ) ∧ _) from fun h => h1 h.1), zero_mul]

/-- Sums over the photon numbers of the code reduce to sums over `p = n / (S+1)`. -/
theorem sum_range_dvd (g : ℕ → ℝ) :
    ∑ n ∈ range (dim N S), (if (S + 1) ∣ n ∧ n / (S + 1) ≤ N + 1 then g (n / (S + 1)) else 0) =
      ∑ p ∈ range (N + 2), g p := by
  rw [← Finset.sum_filter]
  have himg : (range (dim N S)).filter (fun n => (S + 1) ∣ n ∧ n / (S + 1) ≤ N + 1) =
      (range (N + 2)).image (fun p => p * (S + 1)) := by
    ext n
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, hq⟩
      rw [Nat.mul_div_cancel_left _ (Nat.succ_pos S)] at hq
      exact ⟨q, by omega, by ring⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, ⟨p, by ring⟩, ?_⟩
      · have : p * (S + 1) ≤ (N + 1) * (S + 1) := Nat.mul_le_mul_right _ (by omega)
        change p * (S + 1) < (N + 1) * (S + 1) + 1
        omega
      · rw [Nat.mul_div_cancel _ (Nat.succ_pos S)]; omega
  rw [himg, Finset.sum_image]
  · exact Finset.sum_congr rfl fun p _ => by rw [Nat.mul_div_cancel _ (Nat.succ_pos S)]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos S) h

/-- Shifting the summation index of a function vanishing below `ℓ` and from `D` on. -/
theorem sum_range_shift (D ℓ : ℕ) (f : ℕ → ℝ) (h1 : ∀ n < ℓ, f n = 0)
    (h2 : ∀ n, D ≤ n → f n = 0) : ∑ m ∈ range D, f (m + ℓ) = ∑ n ∈ range D, f n := by
  have e1 := Finset.sum_range_add f ℓ D
  have e2 := Finset.sum_range_add f D ℓ
  rw [Finset.sum_eq_zero (fun n hn => h1 n (mem_range.1 hn)), zero_add] at e1
  rw [Finset.sum_eq_zero (fun x _ => h2 (D + x) (by omega)), add_zero] at e2
  rw [add_comm ℓ D] at e1
  simp_rw [add_comm _ ℓ]
  rw [← e1, e2]

/-- The Knill–Laflamme matrix elements as a real sum. -/
theorem star_lossOp_word_dotProduct (ℓ ℓ' : ℕ) (i j : Fin 2) :
    star (lossOp (dim N S) ℓ *ᵥ word N S i) ⬝ᵥ (lossOp (dim N S) ℓ' *ᵥ word N S j) =
      ((∑ m ∈ range (dim N S), Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S i (m + ℓ) *
        (Real.sqrt ((m + ℓ').descFactorial ℓ') * amp N S j (m + ℓ')) : ℝ) : ℂ) := by
  have hz : ∀ (k : ℕ) (n : ℕ), dim N S ≤ n → ((amp N S k n : ℝ) : ℂ) = 0 := fun k n hn => by
    rw [amp_eq_zero_of_le N S hn, Complex.ofReal_zero]
  rw [dotProduct]
  have hw : ∀ k : Fin 2, word N S k = fun m : Fin (dim N S) => ((amp N S k (m : ℕ) : ℝ) : ℂ) :=
    fun k => rfl
  simp only [Pi.star_apply, hw, lossOp_mulVec_apply _ _ _ (hz _)]
  rw [Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- The Knill–Laflamme constant of the loss `a^ℓ`: `∑_{p even} C(N+1, p) desc(p(S+1), ℓ) / 2^N`. -/
noncomputable def klConst (ℓ : ℕ) : ℝ :=
  ∑ p ∈ range (N + 2), (if p % 2 = 0 then ((N + 1).choose p : ℝ) *
    ((p * (S + 1)).descFactorial ℓ : ℝ) else 0) / 2 ^ N

/-- Weighted sums of `amp_i · amp_j` reduce to sums over the parity class of `i`. -/
theorem sum_mul_amp_mul_amp (g : ℕ → ℝ) (i j : Fin 2) :
    ∑ n ∈ range (dim N S), g n * (amp N S i n * amp N S j n) =
      if i = j then ∑ p ∈ range (N + 2), (if p % 2 = (i : ℕ) then
        ((N + 1).choose p : ℝ) * g (p * (S + 1)) else 0) / 2 ^ N else 0 := by
  have hmul : ∀ n, g n * (amp N S i n * amp N S j n) =
      if (S + 1) ∣ n ∧ n / (S + 1) ≤ N + 1 then
        (if (n / (S + 1)) % 2 = (i : ℕ) ∧ (i : ℕ) = j then
          ((N + 1).choose (n / (S + 1)) : ℝ) * g (n / (S + 1) * (S + 1)) / 2 ^ N else 0)
        else 0 := by
    intro n
    rw [amp_mul_amp N S i j n]
    by_cases h : (S + 1) ∣ n ∧ n / (S + 1) ≤ N + 1
    · rw [ite_eq_left h, Nat.div_mul_cancel h.1]
      by_cases h' : (n / (S + 1)) % 2 = (i : ℕ) ∧ (i : ℕ) = j
      · rw [ite_eq_left ⟨h.1, h.2, h'.1, h'.2⟩, ite_eq_left h']; ring
      · rw [ite_eq_right (by tauto), ite_eq_right h', mul_zero]
    · rw [ite_eq_right (by tauto), ite_eq_right h, mul_zero]
  simp_rw [hmul]
  rw [sum_range_dvd N S (fun p => if p % 2 = (i : ℕ) ∧ (i : ℕ) = j then
    ((N + 1).choose p : ℝ) * g (p * (S + 1)) / 2 ^ N else 0)]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [and_true]
    split_ifs <;> simp
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    exact hij (Fin.ext h)

/-- The diagonal matrix elements `⟨W_i| (a†)^ℓ a^ℓ |W_j⟩`. -/
theorem diag_sum (ℓ : ℕ) (hℓ : ℓ ≤ N) (i j : Fin 2) :
    (∑ m ∈ range (dim N S), Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S i (m + ℓ) *
      (Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S j (m + ℓ))) =
      if i = j then klConst N S ℓ else 0 := by
  -- shift the summation index
  have hshift := sum_range_shift (dim N S) ℓ
    (fun n => ((n.descFactorial ℓ : ℕ) : ℝ) * (amp N S i n * amp N S j n))
    (fun n hn => by simp [Nat.descFactorial_eq_zero_iff_lt.2 hn])
    (fun n hn => by simp [amp_eq_zero_of_le N S hn])
  have hterm : ∀ m : ℕ, Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S i (m + ℓ) *
      (Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S j (m + ℓ)) =
      (((m + ℓ).descFactorial ℓ : ℕ) : ℝ) * (amp N S i (m + ℓ) * amp N S j (m + ℓ)) := by
    intro m
    have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((m + ℓ).descFactorial ℓ))
    calc _ = (Real.sqrt ((m + ℓ).descFactorial ℓ) * Real.sqrt ((m + ℓ).descFactorial ℓ)) *
          (amp N S i (m + ℓ) * amp N S j (m + ℓ)) := by ring
      _ = _ := by rw [this]
  simp_rw [hterm]
  rw [hshift]
  rw [sum_mul_amp_mul_amp]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, klConst]
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with h0 | h1
    · subst h0
      rfl
    · subst h1
      rw [← Finset.sum_div, ← Finset.sum_div, sum_even_choose_descFactorial_eq_sum_odd N S ℓ hℓ]
      rfl
  · rw [ite_eq_right hij, ite_eq_right hij]

/-- `klConst 0 = 1`: half of the `2^{N+1}` subsets have even size. -/
theorem klConst_zero : klConst N S 0 = 1 := by
  have hid := sum_even_choose_descFactorial_eq_sum_odd N S 0 (Nat.zero_le _)
  have htot : ∑ p ∈ range (N + 2), ((N + 1).choose p : ℝ) = 2 ^ (N + 1) := by
    exact_mod_cast Nat.sum_range_choose (N + 1)
  have hsplit : ∑ p ∈ range (N + 2), ((N + 1).choose p : ℝ) =
      ∑ p ∈ range (N + 2), (if p % 2 = 0 then ((N + 1).choose p : ℝ) *
        ((p * (S + 1)).descFactorial 0 : ℝ) else 0) +
      ∑ p ∈ range (N + 2), (if p % 2 = 1 then ((N + 1).choose p : ℝ) *
        ((p * (S + 1)).descFactorial 0 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;> simp [hp]
  rw [klConst, ← Finset.sum_div]
  rw [← hid, htot] at hsplit
  rw [div_eq_one_iff_eq (by positivity)]
  rw [pow_succ] at hsplit
  linarith

/-- The codewords are orthonormal. -/
theorem word_orthonormal (i j : Fin 2) :
    star (word N S i) ⬝ᵥ word N S j = if i = j then 1 else 0 := by
  have h := star_lossOp_word_dotProduct N S 0 0 i j
  rw [lossOp_zero, Matrix.one_mulVec, Matrix.one_mulVec] at h
  have hd := diag_sum N S 0 (Nat.zero_le _) i j
  rw [h, hd, klConst_zero]
  split_ifs <;> simp

/-- **Binomial codes correct photon loss.** For `L ≤ S` and `L ≤ N`, the binomial code corrects
the loss of up to `L` photons, the error set `{a^ℓ : ℓ ≤ L}` (arXiv:1602.00008v3, §II). -/
theorem corrects_loss (L : ℕ) (hLS : L ≤ S) (hLN : L ≤ N) :
    QCode.Corrects (code N S) {E | ∃ ℓ ≤ L, E = lossOp (dim N S) ℓ} := by
  unfold code
  rw [QCode.corrects_iff_of_orthonormal (word_orthonormal N S) rfl]
  rintro _ ⟨ℓ, hℓ, rfl⟩ _ ⟨ℓ', hℓ', rfl⟩
  by_cases heq : ℓ = ℓ'
  · subst heq
    refine ⟨(klConst N S ℓ : ℂ), fun i j => ?_⟩
    rw [star_lossOp_word_dotProduct, diag_sum N S ℓ (by omega) i j]
    split_ifs <;> simp
  · refine ⟨0, fun i j => ?_⟩
    rw [star_lossOp_word_dotProduct]
    have : ∀ m, Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S i (m + ℓ) *
        (Real.sqrt ((m + ℓ').descFactorial ℓ') * amp N S j (m + ℓ')) = 0 := by
      intro m
      have := amp_mul_amp_shift_eq_zero N S (i := i) (j := j) (by omega) (by omega) heq m
      calc _ = Real.sqrt ((m + ℓ).descFactorial ℓ) * Real.sqrt ((m + ℓ').descFactorial ℓ') *
            (amp N S i (m + ℓ) * amp N S j (m + ℓ')) := by ring
        _ = 0 := by rw [this, mul_zero]
    simp only [this, Finset.sum_const_zero, Complex.ofReal_zero]
    split_ifs <;> rfl

/-- The same, with the losses written as powers of the annihilation operator. -/
theorem corrects_annihilation_pow (L : ℕ) (hLS : L ≤ S) (hLN : L ≤ N) :
    QCode.Corrects (code N S) {E | ∃ ℓ ≤ L, E = annihilation (dim N S) ^ ℓ} := by
  simp_rw [annihilation_pow]
  exact corrects_loss N S L hLS hLN

/-! ### The kitten code `N = S = 1` -/

/-- The kitten code's `|W_0⟩ = (|0⟩ + |4⟩)/√2` (arXiv:1602.00008v3, eq. (2)). -/
theorem kitten_word_zero :
    word 1 1 0 = fun m : Fin (dim 1 1) =>
      if (m : ℕ) = 0 ∨ (m : ℕ) = 4 then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by
  funext m
  fin_cases m <;> simp [word, amp, Real.sqrt_inv]

/-- The kitten code's `|W_1⟩ = |2⟩` (arXiv:1602.00008v3, eq. (2)). -/
theorem kitten_word_one :
    word 1 1 1 = fun m : Fin (dim 1 1) => if (m : ℕ) = 2 then (1 : ℂ) else 0 := by
  funext m
  fin_cases m <;> simp [word, amp]

/-- The kitten code corrects a single photon loss: the error set `{1, a}`
(arXiv:1602.00008v3, eq. (2)). -/
theorem kitten_corrects :
    QCode.Corrects (code 1 1) {E | E = 1 ∨ E = annihilation (dim 1 1)} := by
  convert corrects_annihilation_pow 1 1 1 le_rfl le_rfl using 2
  ext E
  constructor
  · rintro (rfl | rfl)
    exacts [⟨0, Nat.zero_le _, (pow_zero _).symm⟩, ⟨1, le_rfl, (pow_one _).symm⟩]
  · rintro ⟨ℓ, hℓ, rfl⟩
    interval_cases ℓ
    exacts [Or.inl (pow_zero _), Or.inr (pow_one _)]

end Binomial

end Fock
