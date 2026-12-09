/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.BinomialDephasing
import FTQCLean.Codes.Bosonic.SpacedFock

/-!
# Spaced Fock-state codes against loss and dephasing

For a spaced code (`Fock.SpacedCode`: codewords on photon numbers that are multiples of `S + 1`,
codeword `i` on the multiples `p (S + 1)` with `p ≡ i (mod q)`) the Knill–Laflamme conditions for
the errors `n̂^d a^ℓ` (loss of `ℓ` photons followed by a power of the number operator, the
leading terms of a dephasing channel) reduce to moment conditions, as for pure loss
(`Fock.SpacedCode.corrects_loss_iff`): for `ℓ, ℓ' ≤ S`

`⟨W_i| (n̂^d a^ℓ)† n̂^{d'} a^{ℓ'} |W_j⟩ = δ_{ℓ ℓ'} δ_{i j} ∑_n (n-ℓ)^{d+d'} desc(n, ℓ) |⟨n|W_i⟩|²`.

We prove, the library's statements generalizing the binomial case
(`Fock.Binomial.corrects_loss_dephasing`, arXiv:1602.00008v2, §II):

* a spaced code corrects `{n̂^d a^ℓ : ℓ ≤ L, d ≤ M}`, `L ≤ S`, if and only if the weighted moments
  `∑_n (n - ℓ)^K desc(n, ℓ) |⟨n|W_i⟩|²`, `ℓ ≤ L`, `K ≤ 2M`, agree for all codewords
  (`Fock.SpacedCode.corrects_loss_dephasing_iff`);
* it suffices that the power moments `⟨n̂^k⟩ = ∑_n n^k |⟨n|W_i⟩|²` agree for `k ≤ L + 2M`
  (`Fock.SpacedCode.corrects_loss_dephasing_of_powMoment`), since the weights are polynomials in
  `n` of degree `ℓ + K`;
* the power moments of the binomial codewords agree up to order `N`, so the binomial code corrects
  `{n̂^d a^ℓ : ℓ ≤ L, d ≤ M}` for `L ≤ S` and `L + 2M ≤ N` (`Fock.Binomial.corrects_lossDeph`).

## Main definitions

* `Fock.lossDephOp D ℓ d`: the error `n̂^d a^ℓ` on the truncated Fock space.
* `Fock.SpacedCode.wmoment C i ℓ K`: the weighted moment `∑_n (n - ℓ)^K desc(n, ℓ) |⟨n|W_i⟩|²`.
* `Fock.SpacedCode.powMoment C i k`: the power moment `∑_n n^k |⟨n|W_i⟩|²`.
-/

open Finset Matrix

namespace Fock

/-- The error `n̂^d a^ℓ`: loss of `ℓ` photons followed by the `d`-th power of the number
operator. -/
noncomputable def lossDephOp (D ℓ d : ℕ) : Matrix (Fin D) (Fin D) ℂ := numOp D ^ d * lossOp D ℓ

theorem lossDephOp_zero_right (D ℓ : ℕ) : lossDephOp D ℓ 0 = lossOp D ℓ := by
  rw [lossDephOp, pow_zero, one_mul]

theorem lossDephOp_zero_left (D d : ℕ) : lossDephOp D 0 d = numOp D ^ d := by
  rw [lossDephOp, lossOp_zero, mul_one]

namespace SpacedCode

variable {q D S : ℕ} (C : SpacedCode q D S)

/-- The weighted moment `∑_n (n - ℓ)^K desc(n, ℓ) |⟨n|W_i⟩|²`, the expectation of
`(a†)^ℓ n̂^K a^ℓ` in `|W_i⟩`. -/
noncomputable def wmoment (i : Fin q) (ℓ K : ℕ) : ℝ :=
  ∑ n ∈ range D, ((n : ℝ) - ℓ) ^ K * (n.descFactorial ℓ : ℝ) * Complex.normSq (C.ext i n)

/-- The power moment `⟨n̂^k⟩ = ∑_n n^k |⟨n|W_i⟩|²`. -/
noncomputable def powMoment (i : Fin q) (k : ℕ) : ℝ :=
  ∑ n ∈ range D, (n : ℝ) ^ k * Complex.normSq (C.ext i n)

theorem wmoment_zero (i : Fin q) (ℓ : ℕ) : C.wmoment i ℓ 0 = C.moment i ℓ := by
  simp only [wmoment, moment, pow_zero, one_mul]

theorem lossDephOp_mulVec_apply (ℓ d : ℕ) (i : Fin q) (m : Fin D) :
    (lossDephOp D ℓ d *ᵥ C.word i) m =
      ((((m : ℕ) : ℝ) ^ d * Real.sqrt (((m : ℕ) + ℓ).descFactorial ℓ) : ℝ) : ℂ) *
        C.ext i ((m : ℕ) + ℓ) := by
  rw [lossDephOp, numOp_pow_mul_mulVec_apply, C.word_eq i,
    lossOp_mulVec_apply D ℓ (C.ext i) (fun n hn => C.ext_eq_zero_of_le i hn)]
  push_cast
  ring

/-- **The Knill–Laflamme matrix elements for loss and dephasing**: for `ℓ, ℓ' ≤ S`,
`⟨W_i| (n̂^d a^ℓ)† n̂^{d'} a^{ℓ'} |W_j⟩ = δ_{ℓ ℓ'} δ_{i j} · wmoment_i(ℓ, d + d')`. -/
theorem star_lossDephOp_dotProduct {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ S) (hℓ' : ℓ' ≤ S) (d d' : ℕ)
    (i j : Fin q) :
    star (lossDephOp D ℓ d *ᵥ C.word i) ⬝ᵥ (lossDephOp D ℓ' d' *ᵥ C.word j) =
      if ℓ = ℓ' ∧ i = j then (C.wmoment i ℓ (d + d') : ℂ) else 0 := by
  rw [dotProduct]
  simp only [Pi.star_apply, C.lossDephOp_mulVec_apply]
  have hterm : ∀ m : ℕ,
      star ((((m : ℝ) ^ d * Real.sqrt ((m + ℓ).descFactorial ℓ) : ℝ) : ℂ) * C.ext i (m + ℓ)) *
        ((((m : ℝ) ^ d' * Real.sqrt ((m + ℓ').descFactorial ℓ') : ℝ) : ℂ) * C.ext j (m + ℓ')) =
      (((m : ℝ) ^ (d + d') * (Real.sqrt ((m + ℓ).descFactorial ℓ) *
        Real.sqrt ((m + ℓ').descFactorial ℓ')) : ℝ) : ℂ) *
        (star (C.ext i (m + ℓ)) * C.ext j (m + ℓ')) := by
    intro m
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, pow_add]
    push_cast
    ring
  simp_rw [hterm]
  by_cases heq : ℓ = ℓ'
  · subst heq
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left ⟨rfl, rfl⟩, wmoment]
      have hshift := Binomial.sum_range_shift D ℓ
        (fun n => ((n : ℝ) - ℓ) ^ (d + d') * (n.descFactorial ℓ : ℝ) *
          Complex.normSq (C.ext i n))
        (fun n hn => by simp [Nat.descFactorial_eq_zero_iff_lt.2 hn])
        (fun n hn => by simp [C.ext_eq_zero_of_le i hn])
      rw [← hshift, Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((m + ℓ).descFactorial ℓ))
      rw [this, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      push_cast
      ring
    · rw [ite_eq_right (fun h => hij h.2)]
      simp only [C.ext_mul_ext_eq_zero hij, mul_zero, Finset.sum_const_zero]
  · rw [ite_eq_right (fun h => heq h.1)]
    simp only [C.ext_mul_ext_shift_eq_zero hℓ hℓ' heq, mul_zero, Finset.sum_const_zero]

/-- **Loss and dephasing correction is moment matching.** For `L ≤ S`, a spaced code corrects
the errors `n̂^d a^ℓ` with `ℓ ≤ L` and `d ≤ M` if and only if all its codewords have the same
weighted moments `⟨(a†)^ℓ n̂^K a^ℓ⟩` for `ℓ ≤ L` and `K ≤ 2M`. -/
theorem corrects_loss_dephasing_iff {L M : ℕ} (hLS : L ≤ S) :
    QCode.Corrects C.code {E | ∃ ℓ d, ℓ ≤ L ∧ d ≤ M ∧ E = lossDephOp D ℓ d} ↔
      ∀ ℓ ≤ L, ∀ K ≤ 2 * M, ∀ i j, C.wmoment i ℓ K = C.wmoment j ℓ K := by
  unfold code
  rw [QCode.corrects_iff_of_orthonormal C.word_orthonormal rfl]
  constructor
  · intro h ℓ hℓ K hK i j
    obtain ⟨c, hc⟩ := h _ ⟨ℓ, min K M, hℓ, min_le_right _ _, rfl⟩ _
      ⟨ℓ, K - min K M, hℓ, by omega, rfl⟩
    have h0 := hc i i
    have h1 := hc j j
    rw [C.star_lossDephOp_dotProduct (by omega) (by omega), ite_eq_left ⟨rfl, rfl⟩,
      ite_eq_left rfl, show min K M + (K - min K M) = K by omega] at h0 h1
    exact_mod_cast h0.trans h1.symm
  · rintro h _ ⟨ℓ, d, hℓ, hd, rfl⟩ _ ⟨ℓ', d', hℓ', hd', rfl⟩
    by_cases heq : ℓ = ℓ'
    · subst heq
      rcases isEmpty_or_nonempty (Fin q) with hq | ⟨⟨i₀⟩⟩
      · exact ⟨0, fun i => isEmptyElim i⟩
      refine ⟨(C.wmoment i₀ ℓ (d + d') : ℂ), fun i j => ?_⟩
      rw [C.star_lossDephOp_dotProduct (by omega) (by omega)]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, h ℓ hℓ (d + d') (by omega) i i₀]
      · rw [ite_eq_right (fun h => hij h.2), ite_eq_right hij]
    · refine ⟨0, fun i j => ?_⟩
      rw [C.star_lossDephOp_dotProduct (by omega) (by omega), ite_eq_right (fun h => heq h.1)]
      split_ifs <;> rfl

/-- A polynomial weight of degree at most `T` integrates to a combination of the power moments of
order at most `T`. -/
theorem sum_eval_mul_normSq (P : Polynomial ℝ) {T : ℕ} (hP : P.natDegree ≤ T) (i : Fin q) :
    ∑ n ∈ range D, P.eval (n : ℝ) * Complex.normSq (C.ext i n) =
      ∑ k ∈ range (T + 1), P.coeff k * C.powMoment i k := by
  simp only [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul, powMoment,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  ring

/-- The weight `(n - ℓ)^K desc(n, ℓ)` as a polynomial of degree at most `ℓ + K`. -/
theorem wmoment_eq_sum (i : Fin q) (ℓ K : ℕ) :
    C.wmoment i ℓ K = ∑ k ∈ range (ℓ + K + 1),
      ((descPochhammer ℝ ℓ) * (Polynomial.X - Polynomial.C (ℓ : ℝ)) ^ K).coeff k *
        C.powMoment i k := by
  have hdeg : ((descPochhammer ℝ ℓ) * (Polynomial.X - Polynomial.C (ℓ : ℝ)) ^ K).natDegree ≤
      ℓ + K := by
    refine Polynomial.natDegree_mul_le.trans (add_le_add (descPochhammer_natDegree ℝ ℓ).le ?_)
    refine Polynomial.natDegree_pow_le.trans ?_
    rw [Polynomial.natDegree_X_sub_C, mul_one]
  rw [← C.sum_eval_mul_normSq _ hdeg, wmoment]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.eval_mul, descPochhammer_eval_eq_descFactorial, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- **Matching power moments suffice.** For `L ≤ S`, if all codewords have the same power moments
`⟨n̂^k⟩` for `k ≤ L + 2M`, the spaced code corrects the errors `n̂^d a^ℓ` with `ℓ ≤ L` and
`d ≤ M`. -/
theorem corrects_loss_dephasing_of_powMoment {L M : ℕ} (hLS : L ≤ S)
    (h : ∀ k ≤ L + 2 * M, ∀ i j, C.powMoment i k = C.powMoment j k) :
    QCode.Corrects C.code {E | ∃ ℓ d, ℓ ≤ L ∧ d ≤ M ∧ E = lossDephOp D ℓ d} := by
  refine (C.corrects_loss_dephasing_iff hLS).2 fun ℓ hℓ K hK i j => ?_
  rw [C.wmoment_eq_sum, C.wmoment_eq_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (by have := Finset.mem_range.1 hk; omega) i j]

end SpacedCode

namespace Binomial

variable (N S : ℕ)

theorem spacedCode_ext (i : Fin 2) (n : ℕ) :
    (spacedCode N S).ext i n = ((amp N S i n : ℝ) : ℂ) := by
  by_cases hn : n < dim N S
  · simp [SpacedCode.ext, hn, spacedCode, word]
  · rw [(spacedCode N S).ext_eq_zero_of_le i (by omega), amp_eq_zero_of_le N S (by omega),
      Complex.ofReal_zero]

/-- The power moments `⟨n̂^k⟩` of the two binomial codewords agree for `k ≤ N`. -/
theorem spacedCode_powMoment_eq (k : ℕ) (hk : k ≤ N) :
    (spacedCode N S).powMoment 0 k = (spacedCode N S).powMoment 1 k := by
  have h : ∀ i : Fin 2, (spacedCode N S).powMoment i k =
      paritySum N S (fun n => (n : ℝ) ^ k) i := by
    intro i
    have := sum_mul_amp_mul_amp N S (fun n => (n : ℝ) ^ k) i i
    rw [ite_eq_left rfl, ← Finset.sum_div] at this
    rw [SpacedCode.powMoment, paritySum, ← Finset.sum_div, ← this]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [spacedCode_ext, Complex.normSq_ofReal]
  rw [h, h]
  refine paritySum_zero_eq_one N S _ ((Polynomial.C ((S : ℝ) + 1) * Polynomial.X) ^ k) ?_ ?_
  · refine Polynomial.natDegree_pow_le.trans ?_
    calc k * (Polynomial.C ((S : ℝ) + 1) * Polynomial.X).natDegree ≤ k * 1 :=
          Nat.mul_le_mul_left _ ((Polynomial.natDegree_C_mul_le _ _).trans
            Polynomial.natDegree_X_le)
      _ ≤ N := by omega
  · intro p
    simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    push_cast
    ring

/-- **Binomial codes correct loss and dephasing, via moments**: for `L ≤ S` and `L + 2M ≤ N` the
binomial code corrects every error `n̂^d a^ℓ` with `ℓ ≤ L` and `d ≤ M`, since its power moments
agree up to order `N` (`Fock.SpacedCode.corrects_loss_dephasing_of_powMoment`). -/
theorem corrects_lossDeph (L M : ℕ) (hLS : L ≤ S) (hN : L + 2 * M ≤ N) :
    QCode.Corrects (code N S) {E | ∃ ℓ d, ℓ ≤ L ∧ d ≤ M ∧ E = lossDephOp (dim N S) ℓ d} := by
  refine (spacedCode N S).corrects_loss_dephasing_of_powMoment hLS fun k hk i j => ?_
  have h01 := spacedCode_powMoment_eq N S k (by omega)
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact h01 | exact h01.symm

end Binomial

end Fock
