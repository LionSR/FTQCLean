/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.Binomial

/-!
# Binomial codes correct photon loss and dephasing

Michael, Silveri, Brierley, Albert, Salmilehto, Jiang and Girvin (arXiv:1602.00008v2, §II) state
that the binomial code with spacing `S + 1`, `S = L + G`, and `N = max(L, G, 2D)` corrects up to
`L` photon losses, `G` photon gains and `D` dephasing errors. We prove the case without gains,
with the losses taken as the operators `a^ℓ` and the dephasing errors as `n̂^d`: for `L ≤ S`,
`L ≤ N` and `2D ≤ N` the code corrects `{a^ℓ : ℓ ≤ L} ∪ {n̂^d : d ≤ D}`.

The proof gives more (`Fock.Binomial.corrects_loss_dephasing`, the library's statement): the
code corrects every product `n̂^d a^ℓ` with `ℓ ≤ L ≤ S` and `ℓ + 2d ≤ N`. The Knill–Laflamme
matrix element `⟨W_i| (a†)^ℓ n̂^{d+d'} a^{ℓ'} |W_j⟩` vanishes for `ℓ ≠ ℓ'` because the supports
of `a^ℓ |W_i⟩` and `a^{ℓ'} |W_j⟩` differ modulo `S + 1`, and for `ℓ = ℓ'` it is
`δ_{ij} ∑_{p ≡ i} C(N+1, p) P(p) / 2^N` for the polynomial
`P(p) = desc(p (S+1), ℓ) (p (S+1) - ℓ)^{d+d'}` of degree `ℓ + d + d' ≤ N`, which does not depend
on the parity `i` by `Fock.sum_even_choose_eval_eq_sum_odd`.

## Main definitions

* `Fock.Binomial.errOp N S ℓ d`: the error `n̂^d a^ℓ`.

## Main statements

* `Fock.Binomial.corrects_loss_dephasing`: the code corrects `{n̂^d a^ℓ : ℓ ≤ L, ℓ + 2d ≤ N}`
  for `L ≤ S`.
* `Fock.Binomial.corrects_loss_or_dephasing`: the code corrects `{a^ℓ : ℓ ≤ L} ∪ {n̂^d : d ≤ D}`
  for `L ≤ S`, `L ≤ N` and `2D ≤ N`.
* `Fock.Binomial.mean_photon`: both codewords have mean photon number `(N+1)(S+1)/2`.
-/

open Finset Matrix

namespace Fock

namespace Binomial

variable (N S : ℕ)

/-- The error `n̂^d a^ℓ`: loss of `ℓ` photons followed by the `d`-th power of the number
operator. -/
noncomputable def errOp (ℓ d : ℕ) : Matrix (Fin (dim N S)) (Fin (dim N S)) ℂ :=
  numOp (dim N S) ^ d * lossOp (dim N S) ℓ

theorem errOp_zero_right (ℓ : ℕ) : errOp N S ℓ 0 = lossOp (dim N S) ℓ := by
  rw [errOp, pow_zero, one_mul]

theorem errOp_zero_left (d : ℕ) : errOp N S 0 d = numOp (dim N S) ^ d := by
  rw [errOp, lossOp_zero, mul_one]

/-- The components of `n̂^d a^ℓ |W_i⟩` are real. -/
theorem errOp_mulVec_word_apply (ℓ d : ℕ) (i : Fin 2) (m : Fin (dim N S)) :
    (errOp N S ℓ d *ᵥ word N S i) m =
      (((m : ℕ) : ℝ) ^ d * (Real.sqrt (((m : ℕ) + ℓ).descFactorial ℓ) *
        amp N S i ((m : ℕ) + ℓ)) : ℝ) := by
  have hz : ∀ n, dim N S ≤ n → ((amp N S i n : ℝ) : ℂ) = 0 := fun n hn => by
    rw [amp_eq_zero_of_le N S hn, Complex.ofReal_zero]
  have hw : word N S i = fun m : Fin (dim N S) => ((amp N S i (m : ℕ) : ℝ) : ℂ) := rfl
  rw [errOp, numOp_pow_mul_mulVec_apply, hw, lossOp_mulVec_apply _ _ _ hz]
  push_cast
  ring

/-- The Knill–Laflamme matrix elements of the errors `n̂^d a^ℓ` as a real sum. -/
theorem star_errOp_word_dotProduct (ℓ d ℓ' d' : ℕ) (i j : Fin 2) :
    star (errOp N S ℓ d *ᵥ word N S i) ⬝ᵥ (errOp N S ℓ' d' *ᵥ word N S j) =
      ((∑ m ∈ range (dim N S), (m : ℝ) ^ (d + d') *
        (Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S i (m + ℓ) *
          (Real.sqrt ((m + ℓ').descFactorial ℓ') * amp N S j (m + ℓ'))) : ℝ) : ℂ) := by
  rw [dotProduct]
  simp only [Pi.star_apply, errOp_mulVec_word_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  rw [Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_add]
  ring_nf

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

/-- The weighted parity sum `∑_{p ≡ i} C(N+1, p) g(p (S+1)) / 2^N`. -/
noncomputable def paritySum (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ p ∈ range (N + 2), (if p % 2 = i then ((N + 1).choose p : ℝ) * g (p * (S + 1)) else 0) /
    2 ^ N

/-- The two parity sums agree when `g (p (S+1))` is a polynomial in `p` of degree `≤ N`. -/
theorem paritySum_zero_eq_one (g : ℕ → ℝ) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ N)
    (hg : ∀ p : ℕ, g (p * (S + 1)) = P.eval (p : ℝ)) :
    paritySum N S g 0 = paritySum N S g 1 := by
  rw [paritySum, paritySum, ← Finset.sum_div, ← Finset.sum_div]
  simp only [hg]
  rw [sum_even_choose_eval_eq_sum_odd N P hdeg]

/-- **Mean photon number.** For `N ≥ 1` both binomial codewords have mean photon number
`⟨W_i| n̂ |W_i⟩ = (N+1)(S+1)/2` (arXiv:1602.00008v2, §II). -/
theorem mean_photon (hN : 1 ≤ N) (i : Fin 2) :
    ∑ n ∈ range (dim N S), (n : ℝ) * (amp N S i n * amp N S i n) = (N + 1) * (S + 1) / 2 := by
  set g : ℕ → ℝ := fun n => (n : ℝ)
  have hsum : ∀ k : Fin 2, ∑ n ∈ range (dim N S), (n : ℝ) * (amp N S k n * amp N S k n) =
      paritySum N S g k := fun k => by
    rw [show (fun n : ℕ => (n : ℝ) * (amp N S k n * amp N S k n)) =
      fun n => g n * (amp N S k n * amp N S k n) from rfl, sum_mul_amp_mul_amp, ite_eq_left rfl]
    rfl
  have heq := paritySum_zero_eq_one N S g (Polynomial.C ((S : ℝ) + 1) * Polynomial.X)
    ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans hN))
    (fun p => by simp [g]; ring)
  have htot : paritySum N S g 0 + paritySum N S g 1 = (N + 1) * (S + 1) := by
    rw [paritySum, paritySum, ← Finset.sum_div, ← Finset.sum_div, ← add_div,
      ← Finset.sum_add_distrib]
    have hterm : ∀ p ∈ range (N + 2),
        ((if p % 2 = 0 then ((N + 1).choose p : ℝ) * g (p * (S + 1)) else 0) +
          (if p % 2 = 1 then ((N + 1).choose p : ℝ) * g (p * (S + 1)) else 0)) =
        ((S : ℝ) + 1) * ((p * (N + 1).choose p : ℕ) : ℝ) := by
      intro p _
      rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;> simp [hp, g] <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum,
      Nat.sum_range_mul_choose (N + 1), Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [hsum i]
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with h0 | h1
  · subst h0
    change paritySum N S g 0 = _
    linarith
  · subst h1
    change paritySum N S g 1 = _
    linarith

/-- The weight `(n - ℓ)^K desc(n, ℓ)` of the diagonal Knill–Laflamme sums. -/
noncomputable def klWeight (ℓ K : ℕ) (n : ℕ) : ℝ :=
  ((n : ℝ) - ℓ) ^ K * (n.descFactorial ℓ : ℝ)

theorem klWeight_eq_eval (ℓ K p : ℕ) :
    klWeight ℓ K (p * (S + 1)) =
      (((descPochhammer ℝ ℓ) * (Polynomial.X - Polynomial.C (ℓ : ℝ)) ^ K).comp
        (Polynomial.C ((S : ℝ) + 1) * Polynomial.X)).eval (p : ℝ) := by
  rw [Polynomial.mul_comp, Polynomial.eval_mul, Fock.eval_descPochhammer_comp S ℓ p,
    klWeight, mul_comm]
  congr 1
  simp only [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  push_cast
  ring

theorem natDegree_klWeight_le (ℓ K : ℕ) :
    (((descPochhammer ℝ ℓ) * (Polynomial.X - Polynomial.C (ℓ : ℝ)) ^ K).comp
      (Polynomial.C ((S : ℝ) + 1) * Polynomial.X)).natDegree ≤ ℓ + K := by
  have h1 := Polynomial.natDegree_comp_le
    (p := (descPochhammer ℝ ℓ) * (Polynomial.X - Polynomial.C (ℓ : ℝ)) ^ K)
    (q := Polynomial.C ((S : ℝ) + 1) * Polynomial.X)
  have h2 : (Polynomial.C ((S : ℝ) + 1) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have h3 : ((descPochhammer ℝ ℓ) * (Polynomial.X - Polynomial.C (ℓ : ℝ)) ^ K).natDegree ≤
      ℓ + K := by
    refine Polynomial.natDegree_mul_le.trans (add_le_add (descPochhammer_natDegree ℝ ℓ).le ?_)
    refine Polynomial.natDegree_pow_le.trans ?_
    rw [Polynomial.natDegree_X_sub_C, mul_one]
  calc _ ≤ _ := h1
    _ ≤ (ℓ + K) * 1 := Nat.mul_le_mul h3 h2
    _ = ℓ + K := mul_one _

/-- The diagonal matrix elements `⟨W_i| (a†)^ℓ n̂^K a^ℓ |W_j⟩`, for `ℓ + K ≤ N`. -/
theorem diag_sum_pow (ℓ K : ℕ) (hN : ℓ + K ≤ N) (i j : Fin 2) :
    (∑ m ∈ range (dim N S), (m : ℝ) ^ K *
      (Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S i (m + ℓ) *
        (Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S j (m + ℓ)))) =
      if i = j then paritySum N S (klWeight ℓ K) 0 else 0 := by
  have hshift := sum_range_shift (dim N S) ℓ
    (fun n => klWeight ℓ K n * (amp N S i n * amp N S j n))
    (fun n hn => by simp [klWeight, Nat.descFactorial_eq_zero_iff_lt.2 hn])
    (fun n hn => by simp [amp_eq_zero_of_le N S hn])
  have hterm : ∀ m : ℕ, (m : ℝ) ^ K *
      (Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S i (m + ℓ) *
        (Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S j (m + ℓ))) =
      klWeight ℓ K (m + ℓ) * (amp N S i (m + ℓ) * amp N S j (m + ℓ)) := by
    intro m
    have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((m + ℓ).descFactorial ℓ))
    rw [klWeight]
    push_cast
    calc _ = (m : ℝ) ^ K * (Real.sqrt ((m + ℓ).descFactorial ℓ) *
          Real.sqrt ((m + ℓ).descFactorial ℓ)) * (amp N S i (m + ℓ) * amp N S j (m + ℓ)) := by
          ring
      _ = _ := by rw [this, add_sub_cancel_right]
  simp_rw [hterm]
  rw [hshift, sum_mul_amp_mul_amp]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with h0 | h1
    · subst h0; rfl
    · subst h1
      exact (paritySum_zero_eq_one N S _ _ ((natDegree_klWeight_le S ℓ K).trans hN)
        (klWeight_eq_eval S ℓ K)).symm
  · rw [ite_eq_right hij, ite_eq_right hij]

/-- **Binomial codes correct loss and dephasing**, the library's statement: for `L ≤ S` the
binomial code corrects every error `n̂^d a^ℓ` with `ℓ ≤ L` and `ℓ + 2d ≤ N`. -/
theorem corrects_loss_dephasing (L : ℕ) (hLS : L ≤ S) :
    QCode.Corrects (code N S) {E | ∃ ℓ d, ℓ ≤ L ∧ ℓ + 2 * d ≤ N ∧ E = errOp N S ℓ d} := by
  unfold code
  rw [QCode.corrects_iff_of_orthonormal (word_orthonormal N S) rfl]
  rintro _ ⟨ℓ, d, hℓ, hd, rfl⟩ _ ⟨ℓ', d', hℓ', hd', rfl⟩
  by_cases heq : ℓ = ℓ'
  · subst heq
    refine ⟨(paritySum N S (klWeight ℓ (d + d')) 0 : ℂ), fun i j => ?_⟩
    rw [star_errOp_word_dotProduct, diag_sum_pow N S ℓ (d + d') (by omega) i j]
    split_ifs <;> simp
  · refine ⟨0, fun i j => ?_⟩
    rw [star_errOp_word_dotProduct]
    have : ∀ m : ℕ, (m : ℝ) ^ (d + d') *
        (Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S i (m + ℓ) *
          (Real.sqrt ((m + ℓ').descFactorial ℓ') * amp N S j (m + ℓ'))) = 0 := by
      intro m
      have := amp_mul_amp_shift_eq_zero N S (i := i) (j := j) (by omega) (by omega) heq m
      calc _ = (m : ℝ) ^ (d + d') * Real.sqrt ((m + ℓ).descFactorial ℓ) *
            Real.sqrt ((m + ℓ').descFactorial ℓ') *
            (amp N S i (m + ℓ) * amp N S j (m + ℓ')) := by ring
        _ = 0 := by rw [this, mul_zero]
    simp only [this, Finset.sum_const_zero, Complex.ofReal_zero]
    split_ifs <;> rfl

/-- **Binomial codes correct loss or dephasing** (arXiv:1602.00008v2, §II, without gains): for
`L ≤ S`, `L ≤ N` and `2D ≤ N` the binomial code corrects the losses `a^ℓ`, `ℓ ≤ L`, and the
dephasing errors `n̂^d`, `d ≤ D`. -/
theorem corrects_loss_or_dephasing (L D : ℕ) (hLS : L ≤ S) (hLN : L ≤ N) (hDN : 2 * D ≤ N) :
    QCode.Corrects (code N S)
      ({E | ∃ ℓ ≤ L, E = lossOp (dim N S) ℓ} ∪ {E | ∃ d ≤ D, E = numOp (dim N S) ^ d}) := by
  refine (corrects_loss_dephasing N S L hLS).mono ?_
  rintro _ (⟨ℓ, hℓ, rfl⟩ | ⟨d, hd, rfl⟩)
  · exact ⟨ℓ, 0, hℓ, by omega, (errOp_zero_right N S ℓ).symm⟩
  · exact ⟨0, d, Nat.zero_le _, by omega, (errOp_zero_left N S d).symm⟩

end Binomial

end Fock
