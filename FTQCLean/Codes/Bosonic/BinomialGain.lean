/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.BinomialDephasing

/-!
# Binomial codes correct photon loss, gain and dephasing

Michael, Silveri, Brierley, Albert, Salmilehto, Jiang and Girvin (arXiv:1602.00008v3, §II) state
that the binomial code with spacing `S + 1`, `S = L + G`, and `N = max(L, G, 2D)` corrects up to
`L` photon losses, `G` photon gains and `D` dephasing errors. We prove this with the errors taken
as the operators `a^ℓ` (`ℓ ≤ L`), `(a†)^g` (`g ≤ G`) and `n̂^d` (`d ≤ D`), for any `S ≥ L + G` and
`N ≥ max(L, G, 2D)`: `Fock.Binomial.corrects_loss_gain_dephasing`.

Gains raise the photon number, so the codewords, whose photon numbers are at most `(N+1)(S+1)`,
are placed in a truncated Fock space `Fin D → ℂ` with `D ≥ (N+1)(S+1) + 1 + G`; on the states
that matter the truncated `a†` then acts as the true creation operator.

The proof gives the products as well (`Fock.Binomial.corrects_shift_dephasing`, the library's
statement): the code corrects every `n̂^d a^ℓ` with `ℓ ≤ L`, `ℓ + 2d ≤ N`, and every
`n̂^d (a†)^g` with `g ≤ G`, `g + 2d ≤ N`. The Knill–Laflamme matrix elements between errors
shifting the photon number by different amounts vanish, since the shifts differ by at most
`L + G ≤ S`; between errors with the same shift they are parity sums of a polynomial of degree at
most `N`, equal for both codewords by `Fock.sum_even_choose_eval_eq_sum_odd`.

## Main definitions

* `Fock.Binomial.wordIn N S D i`, `Fock.Binomial.codeIn N S D`: the binomial code in the Fock
  space `Fin D → ℂ`.
* `Fock.Binomial.lossErr D ℓ d`, `Fock.Binomial.gainErr D g d`: the errors `n̂^d a^ℓ` and
  `n̂^d (a†)^g`.

## Main statements

* `Fock.Binomial.corrects_shift_dephasing`: the library's statement with products.
* `Fock.Binomial.corrects_loss_gain_dephasing`: the code corrects
  `{a^ℓ : ℓ ≤ L} ∪ {(a†)^g : g ≤ G} ∪ {n̂^d : d ≤ D}`.
-/

open Finset Matrix

namespace Fock

namespace Binomial

variable (N S : ℕ)

/-! ### The code in a larger Fock space -/

/-- The codeword `|W_i⟩` in the Fock space with at most `D - 1` photons. -/
noncomputable def wordIn (D : ℕ) (i : Fin 2) : Fin D → ℂ := fun m => (amp N S i m : ℂ)

/-- The binomial code in the Fock space with at most `D - 1` photons. -/
noncomputable def codeIn (D : ℕ) : QCode (Fin D) := Submodule.span ℂ (Set.range (wordIn N S D))

theorem wordIn_dim : wordIn N S (dim N S) = word N S := rfl

theorem codeIn_dim : codeIn N S (dim N S) = code N S := rfl

/-- Sums over `range D` of functions vanishing from `dim N S` on. -/
theorem sum_range_of_dim_le {D : ℕ} (hD : dim N S ≤ D) (f : ℕ → ℝ)
    (hf : ∀ n, dim N S ≤ n → f n = 0) :
    ∑ n ∈ range D, f n = ∑ n ∈ range (dim N S), f n := by
  symm
  refine Finset.sum_subset (Finset.range_mono hD) fun n _ hn' => hf n ?_
  simpa using hn'

/-- The inner product of two real vectors. -/
theorem star_ofReal_dotProduct {D : ℕ} (u v : ℕ → ℝ) :
    star (fun m : Fin D => ((u (m : ℕ) : ℝ) : ℂ)) ⬝ᵥ (fun m : Fin D => ((v (m : ℕ) : ℝ) : ℂ)) =
      ((∑ m ∈ range D, u m * v m : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]

/-- The codewords are orthonormal in every Fock space that holds them. -/
theorem wordIn_orthonormal {D : ℕ} (hD : dim N S ≤ D) (i j : Fin 2) :
    star (wordIn N S D i) ⬝ᵥ wordIn N S D j = if i = j then 1 else 0 := by
  have h := word_orthonormal N S i j
  rw [← wordIn_dim] at h
  change star (fun m : Fin (dim N S) => ((amp N S i (m : ℕ) : ℝ) : ℂ)) ⬝ᵥ
    (fun m : Fin (dim N S) => ((amp N S j (m : ℕ) : ℝ) : ℂ)) = _ at h
  change star (fun m : Fin D => ((amp N S i (m : ℕ) : ℝ) : ℂ)) ⬝ᵥ
    (fun m : Fin D => ((amp N S j (m : ℕ) : ℝ) : ℂ)) = _
  rw [star_ofReal_dotProduct (amp N S i) (amp N S j)] at h ⊢
  rw [sum_range_of_dim_le N S hD _ (fun n hn => by simp [amp_eq_zero_of_le N S hn])]
  exact h

/-- Two photon numbers closer than `S + 1` cannot both carry amplitude unless they agree. -/
theorem amp_mul_amp_eq_zero_of_ne {a b : ℕ} (hne : a ≠ b) (h1 : a ≤ b + S) (h2 : b ≤ a + S)
    (i j : ℕ) : amp N S i a * amp N S j b = 0 := by
  unfold amp
  by_cases ha : (S + 1) ∣ a
  · by_cases hb : (S + 1) ∣ b
    · exfalso
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hb ha)
        omega
      · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub ha hb)
        omega
    · rw [ite_eq_right (show ¬ ((S + 1) ∣ b ∧ _) from fun h => hb h.1), mul_zero]
  · rw [ite_eq_right (show ¬ ((S + 1) ∣ a ∧ _) from fun h => ha h.1), zero_mul]

/-! ### Errors and their action on the codewords -/

/-- The error `n̂^d a^ℓ` on the Fock space with at most `D - 1` photons. -/
noncomputable def lossErr (D ℓ d : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  numOp D ^ d * lossOp D ℓ

/-- The error `n̂^d (a†)^g` on the Fock space with at most `D - 1` photons. -/
noncomputable def gainErr (D g d : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  numOp D ^ d * gainOp D g

theorem gainErr_zero (D d : ℕ) : gainErr D 0 d = lossErr D 0 d := by
  rw [gainErr, lossErr, gainOp_zero, lossOp_zero]

/-- The components of `n̂^d a^ℓ |W_i⟩`. -/
noncomputable def lossVec (i : Fin 2) (ℓ d : ℕ) (m : ℕ) : ℝ :=
  (m : ℝ) ^ d * (Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S i (m + ℓ))

/-- The components of `n̂^d (a†)^g |W_i⟩`. -/
noncomputable def gainVec (i : Fin 2) (g d : ℕ) (m : ℕ) : ℝ :=
  (m : ℝ) ^ d * (Real.sqrt (m.descFactorial g) * amp N S i (m - g))

theorem lossErr_mulVec {D : ℕ} (hD : dim N S ≤ D) (ℓ d : ℕ) (i : Fin 2) :
    lossErr D ℓ d *ᵥ wordIn N S D i = fun m : Fin D => ((lossVec N S i ℓ d (m : ℕ) : ℝ) : ℂ) := by
  have hz : ∀ n, D ≤ n → ((amp N S i n : ℝ) : ℂ) = 0 := fun n hn => by
    rw [amp_eq_zero_of_le N S (hD.trans hn), Complex.ofReal_zero]
  funext m
  rw [lossErr, numOp_pow_mul_mulVec_apply]
  change _ * (lossOp D ℓ *ᵥ fun n : Fin D => ((amp N S i (n : ℕ) : ℝ) : ℂ)) m = _
  rw [lossOp_mulVec_apply _ _ _ hz, lossVec]
  push_cast
  ring

theorem gainErr_mulVec (D g d : ℕ) (i : Fin 2) :
    gainErr D g d *ᵥ wordIn N S D i = fun m : Fin D => ((gainVec N S i g d (m : ℕ) : ℝ) : ℂ) := by
  funext m
  rw [gainErr, numOp_pow_mul_mulVec_apply]
  change _ * (gainOp D g *ᵥ fun n : Fin D => ((amp N S i (n : ℕ) : ℝ) : ℂ)) m = _
  rw [gainOp_mulVec_apply D g (fun n => ((amp N S i n : ℝ) : ℂ)), gainVec]
  push_cast
  ring

/-! ### The Knill–Laflamme matrix elements -/

/-- The weight `(n + g)^K desc(n + g, g)` of the diagonal gain sums. -/
noncomputable def gainWeight (g K : ℕ) (n : ℕ) : ℝ :=
  ((n : ℝ) + g) ^ K * ((n + g).descFactorial g : ℝ)

/-- The polynomial `p ↦ desc(p (S+1) + g, g) (p (S+1) + g)^K`, of degree at most `g + K`. -/
noncomputable def gainPoly (g K : ℕ) : Polynomial ℝ :=
  (descPochhammer ℝ g * Polynomial.X ^ K).comp
    (Polynomial.C ((S : ℝ) + 1) * Polynomial.X + Polynomial.C (g : ℝ))

theorem gainWeight_eq_eval (g K p : ℕ) :
    gainWeight g K (p * (S + 1)) = (gainPoly S g K).eval (p : ℝ) := by
  rw [gainPoly, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have h := descPochhammer_eval_eq_descFactorial ℝ (p * (S + 1) + g) g
  push_cast at h
  rw [gainWeight, mul_comm, ← h]
  push_cast
  ring_nf

theorem natDegree_gainPoly_le (g K : ℕ) : (gainPoly S g K).natDegree ≤ g + K := by
  have h1 := Polynomial.natDegree_comp_le (p := descPochhammer ℝ g * Polynomial.X ^ K)
    (q := Polynomial.C ((S : ℝ) + 1) * Polynomial.X + Polynomial.C (g : ℝ))
  have h2 : (Polynomial.C ((S : ℝ) + 1) * Polynomial.X + Polynomial.C (g : ℝ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1)))
  have h3 : (descPochhammer ℝ g * Polynomial.X ^ K).natDegree ≤ g + K :=
    Polynomial.natDegree_mul_le.trans (add_le_add (descPochhammer_natDegree ℝ g).le
      (Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X, mul_one])))
  calc _ ≤ _ := h1
    _ ≤ (g + K) * 1 := Nat.mul_le_mul h3 h2
    _ = g + K := mul_one _

/-- The Knill–Laflamme conditions between two losses. -/
theorem kl_loss_loss {D : ℕ} (hD : dim N S ≤ D) {ℓ d ℓ' d' : ℕ} (hℓ : ℓ ≤ S) (hℓ' : ℓ' ≤ S)
    (hN : ℓ = ℓ' → ℓ + (d + d') ≤ N) : ∃ C : ℂ, ∀ i j : Fin 2,
      star (lossErr D ℓ d *ᵥ wordIn N S D i) ⬝ᵥ (lossErr D ℓ' d' *ᵥ wordIn N S D j) =
        if i = j then C else 0 := by
  have hsum : ∀ i j : Fin 2,
      star (lossErr D ℓ d *ᵥ wordIn N S D i) ⬝ᵥ (lossErr D ℓ' d' *ᵥ wordIn N S D j) =
      ((∑ m ∈ range (dim N S), (m : ℝ) ^ (d + d') *
        (Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S i (m + ℓ) *
          (Real.sqrt ((m + ℓ').descFactorial ℓ') * amp N S j (m + ℓ'))) : ℝ) : ℂ) := by
    intro i j
    rw [lossErr_mulVec N S hD, lossErr_mulVec N S hD,
      star_ofReal_dotProduct (lossVec N S i ℓ d) (lossVec N S j ℓ' d'),
      sum_range_of_dim_le N S hD _
        (fun n hn => by simp [lossVec, amp_eq_zero_of_le N S (show dim N S ≤ n + ℓ by omega)])]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [lossVec, lossVec, pow_add]
    ring
  by_cases heq : ℓ = ℓ'
  · subst heq
    refine ⟨(paritySum N S (klWeight ℓ (d + d')) 0 : ℂ), fun i j => ?_⟩
    rw [hsum, diag_sum_pow N S ℓ (d + d') (hN rfl) i j]
    split_ifs <;> simp
  · refine ⟨0, fun i j => ?_⟩
    rw [hsum]
    have : ∀ m : ℕ, (m : ℝ) ^ (d + d') *
        (Real.sqrt ((m + ℓ).descFactorial ℓ) * amp N S i (m + ℓ) *
          (Real.sqrt ((m + ℓ').descFactorial ℓ') * amp N S j (m + ℓ'))) = 0 := by
      intro m
      have := amp_mul_amp_shift_eq_zero N S (i := i) (j := j) hℓ hℓ' heq m
      calc _ = (m : ℝ) ^ (d + d') * Real.sqrt ((m + ℓ).descFactorial ℓ) *
            Real.sqrt ((m + ℓ').descFactorial ℓ') *
            (amp N S i (m + ℓ) * amp N S j (m + ℓ')) := by ring
        _ = 0 := by rw [this, mul_zero]
    simp only [this, Finset.sum_const_zero, Complex.ofReal_zero]
    split_ifs <;> rfl

/-- The Knill–Laflamme conditions between two gains. -/
theorem kl_gain_gain {D g d g' d' : ℕ} (hg : dim N S + g ≤ D) (hg' : dim N S + g' ≤ D)
    (hgS : g ≤ S) (hgS' : g' ≤ S) (hN : g = g' → g + (d + d') ≤ N) : ∃ C : ℂ, ∀ i j : Fin 2,
      star (gainErr D g d *ᵥ wordIn N S D i) ⬝ᵥ (gainErr D g' d' *ᵥ wordIn N S D j) =
        if i = j then C else 0 := by
  have hsum : ∀ i j : Fin 2,
      star (gainErr D g d *ᵥ wordIn N S D i) ⬝ᵥ (gainErr D g' d' *ᵥ wordIn N S D j) =
      ((∑ m ∈ range D, gainVec N S i g d m * gainVec N S j g' d' m : ℝ) : ℂ) := by
    intro i j
    rw [gainErr_mulVec, gainErr_mulVec,
      star_ofReal_dotProduct (gainVec N S i g d) (gainVec N S j g' d')]
  by_cases heq : g = g'
  · subst heq
    refine ⟨(paritySum N S (gainWeight g (d + d')) 0 : ℂ), fun i j => ?_⟩
    rw [hsum]
    -- substitute `m = n + g`
    have hshift := sum_range_shift D g
      (fun m => (m : ℝ) ^ (d + d') * (m.descFactorial g : ℝ) *
        (amp N S i (m - g) * amp N S j (m - g)))
      (fun n hn => by simp [Nat.descFactorial_eq_zero_iff_lt.2 hn])
      (fun n hn => by simp [amp_eq_zero_of_le N S (show dim N S ≤ n - g by omega)])
    have hterm : ∀ m : ℕ, gainVec N S i g d m * gainVec N S j g d' m =
        (m : ℝ) ^ (d + d') * (m.descFactorial g : ℝ) *
          (amp N S i (m - g) * amp N S j (m - g)) := by
      intro m
      have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (m.descFactorial g))
      rw [gainVec, gainVec, pow_add]
      calc _ = (m : ℝ) ^ d * (m : ℝ) ^ d' * (Real.sqrt (m.descFactorial g) *
            Real.sqrt (m.descFactorial g)) * (amp N S i (m - g) * amp N S j (m - g)) := by ring
        _ = _ := by rw [this]
    simp_rw [hterm]
    rw [← hshift]
    have hterm' : ∀ m : ℕ, ((m + g : ℕ) : ℝ) ^ (d + d') * ((m + g).descFactorial g : ℝ) *
        (amp N S i (m + g - g) * amp N S j (m + g - g)) =
        gainWeight g (d + d') m * (amp N S i m * amp N S j m) := by
      intro m
      rw [Nat.add_sub_cancel, gainWeight]
      push_cast
      ring
    simp_rw [hterm']
    rw [sum_range_of_dim_le N S (le_of_add_le_left hg) _
      (fun n hn => by simp [amp_eq_zero_of_le N S hn]), sum_mul_amp_mul_amp]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with h0 | h1
      · subst h0; rfl
      · subst h1
        have := paritySum_zero_eq_one N S (gainWeight g (d + d')) _
          ((natDegree_gainPoly_le S g (d + d')).trans (hN rfl)) (gainWeight_eq_eval S g (d + d'))
        exact congrArg Complex.ofReal this.symm
    · rw [ite_eq_right hij, ite_eq_right hij, Complex.ofReal_zero]
  · refine ⟨0, fun i j => ?_⟩
    rw [hsum]
    have : ∀ m : ℕ, gainVec N S i g d m * gainVec N S j g' d' m = 0 := by
      intro m
      rw [gainVec, gainVec]
      by_cases hm : g ≤ m ∧ g' ≤ m
      · have := amp_mul_amp_eq_zero_of_ne N S (a := m - g) (b := m - g') (by omega)
          (by omega) (by omega) i j
        calc _ = (m : ℝ) ^ d * (m : ℝ) ^ d' * Real.sqrt (m.descFactorial g) *
              Real.sqrt (m.descFactorial g') * (amp N S i (m - g) * amp N S j (m - g')) := by
              ring
          _ = 0 := by rw [this, mul_zero]
      · rcases not_and_or.1 hm with h | h
        · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp
        · rw [Nat.descFactorial_eq_zero_iff_lt.2 (show m < g' by omega)]; simp
    simp only [this, Finset.sum_const_zero, Complex.ofReal_zero]
    split_ifs <;> rfl

/-- A loss and a gain that do not both vanish shift the codewords to disjoint supports. -/
theorem lossVec_mul_gainVec_eq_zero {ℓ g : ℕ} (hpos : 0 < ℓ + g) (hS : ℓ + g ≤ S)
    (i j : Fin 2) (d d' m : ℕ) : lossVec N S i ℓ d m * gainVec N S j g d' m = 0 := by
  rw [lossVec, gainVec]
  by_cases hm : g ≤ m
  · have := amp_mul_amp_eq_zero_of_ne N S (a := m + ℓ) (b := m - g) (by omega) (by omega)
      (by omega) i j
    calc _ = (m : ℝ) ^ d * (m : ℝ) ^ d' * Real.sqrt ((m + ℓ).descFactorial ℓ) *
          Real.sqrt (m.descFactorial g) * (amp N S i (m + ℓ) * amp N S j (m - g)) := by ring
      _ = 0 := by rw [this, mul_zero]
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (show m < g by omega)]; simp

/-- The Knill–Laflamme conditions between a loss and a gain that do not both vanish. -/
theorem kl_loss_gain {D : ℕ} (hD : dim N S ≤ D) {ℓ d g d' : ℕ} (hpos : 0 < ℓ + g)
    (hS : ℓ + g ≤ S) : ∀ i j : Fin 2,
      star (lossErr D ℓ d *ᵥ wordIn N S D i) ⬝ᵥ (gainErr D g d' *ᵥ wordIn N S D j) = 0 ∧
      star (gainErr D g d' *ᵥ wordIn N S D j) ⬝ᵥ (lossErr D ℓ d *ᵥ wordIn N S D i) = 0 := by
  intro i j
  rw [lossErr_mulVec N S hD, gainErr_mulVec,
    star_ofReal_dotProduct (lossVec N S i ℓ d) (gainVec N S j g d'),
    star_ofReal_dotProduct (gainVec N S j g d') (lossVec N S i ℓ d)]
  simp only [lossVec_mul_gainVec_eq_zero N S hpos hS, mul_comm (gainVec N S j g d' _),
    Finset.sum_const_zero, Complex.ofReal_zero, and_self]

/-! ### Correction -/

/-- **Binomial codes correct loss, gain and dephasing**, the library's statement with
products: if `L + G ≤ S` and the Fock space holds `G` photons above the code, the binomial code
corrects every `n̂^d a^ℓ` with `ℓ ≤ L`, `ℓ + 2d ≤ N`, and every `n̂^d (a†)^g` with `g ≤ G`,
`g + 2d ≤ N`. -/
theorem corrects_shift_dephasing {D : ℕ} (L G : ℕ) (hD : dim N S + G ≤ D) (hS : L + G ≤ S) :
    QCode.Corrects (codeIn N S D)
      ({E | ∃ ℓ d, ℓ ≤ L ∧ ℓ + 2 * d ≤ N ∧ E = lossErr D ℓ d} ∪
        {E | ∃ g d, g ≤ G ∧ g + 2 * d ≤ N ∧ E = gainErr D g d}) := by
  have hD' : dim N S ≤ D := le_of_add_le_left hD
  unfold codeIn
  rw [QCode.corrects_iff_of_orthonormal (wordIn_orthonormal N S hD') rfl]
  rintro _ (⟨ℓ, d, hℓ, hd, rfl⟩ | ⟨g, d, hg, hd, rfl⟩) _
    (⟨ℓ', d', hℓ', hd', rfl⟩ | ⟨g', d', hg', hd', rfl⟩)
  · exact kl_loss_loss N S hD' (by omega) (by omega) (fun _ => by omega)
  · by_cases h0 : ℓ = 0 ∧ g' = 0
    · obtain ⟨rfl, rfl⟩ := h0
      rw [gainErr_zero]
      exact kl_loss_loss N S hD' (by omega) (by omega) (fun _ => by omega)
    · refine ⟨0, fun i j => ?_⟩
      rw [(kl_loss_gain N S hD' (d := d) (d' := d') (by omega) (by omega) i j).1]
      split_ifs <;> rfl
  · by_cases h0 : g = 0 ∧ ℓ' = 0
    · obtain ⟨rfl, rfl⟩ := h0
      rw [gainErr_zero]
      exact kl_loss_loss N S hD' (by omega) (by omega) (fun _ => by omega)
    · refine ⟨0, fun i j => ?_⟩
      rw [(kl_loss_gain N S hD' (d := d') (d' := d) (by omega) (by omega) j i).2]
      split_ifs <;> rfl
  · exact kl_gain_gain N S (by omega) (by omega) (by omega) (by omega) (fun _ => by omega)

/-- **Binomial codes correct loss, gain and dephasing** (arXiv:1602.00008v3, §II): if
`L + G ≤ S`, `max(L, G, 2D) ≤ N` and the Fock space holds `G` photons above the code, the
binomial code corrects the losses `a^ℓ` (`ℓ ≤ L`), the gains `(a†)^g` (`g ≤ G`) and the
dephasing errors `n̂^d` (`d ≤ D`). -/
theorem corrects_loss_gain_dephasing {Dm : ℕ} (L G D : ℕ) (hDm : dim N S + G ≤ Dm)
    (hS : L + G ≤ S) (hL : L ≤ N) (hG : G ≤ N) (hD : 2 * D ≤ N) :
    QCode.Corrects (codeIn N S Dm)
      ({E | ∃ ℓ ≤ L, E = annihilation Dm ^ ℓ} ∪ {E | ∃ g ≤ G, E = creation Dm ^ g} ∪
        {E | ∃ d ≤ D, E = numOp Dm ^ d}) := by
  refine (corrects_shift_dephasing N S L G hDm hS).mono ?_
  rintro _ ((⟨ℓ, hℓ, rfl⟩ | ⟨g, hg, rfl⟩) | ⟨d, hd, rfl⟩)
  · refine Or.inl ⟨ℓ, 0, hℓ, by omega, ?_⟩
    rw [annihilation_pow, lossErr, pow_zero, one_mul]
  · refine Or.inr ⟨g, 0, hg, by omega, ?_⟩
    rw [creation_pow, gainErr, pow_zero, one_mul]
  · refine Or.inl ⟨0, d, Nat.zero_le _, by omega, ?_⟩
    rw [lossErr, lossOp_zero, mul_one]

end Binomial

end Fock
