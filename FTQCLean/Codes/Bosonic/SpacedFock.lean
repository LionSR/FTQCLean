/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.Binomial

/-!
# Spaced Fock-state codes: loss correction is moment matching

A qubit code on one bosonic mode whose codewords are supported on photon numbers that are
multiples of a spacing `S + 1`, the codeword `|W_0⟩` on even multiples and `|W_1⟩` on odd ones,
satisfies most of the Knill–Laflamme conditions for photon loss automatically: `a^ℓ |W_i⟩` lives
on photon numbers `≡ -ℓ (mod S+1)`, so for `ℓ ≠ ℓ' ≤ S` the states `a^ℓ |W_i⟩` and `a^{ℓ'} |W_j⟩`
are orthogonal, and for `ℓ = ℓ'` and `i ≠ j` they are orthogonal by parity. The only remaining
conditions are the diagonal ones,
`⟨W_0| (a†)^ℓ a^ℓ |W_0⟩ = ⟨W_1| (a†)^ℓ a^ℓ |W_1⟩`, equalities of the moments
`∑_n n (n-1) ⋯ (n-ℓ+1) |⟨n|W_i⟩|²`. This is the reduction from which Michael et al. derive the
binomial codes (arXiv:1602.00008v2, §II). We prove:

* such a code corrects `{a^ℓ : ℓ ≤ L}`, `L ≤ S`, if and only if the moments of order `ℓ ≤ L` of
  its two codewords agree (`Fock.SpacedCode.corrects_loss_iff`);
* such a code always detects the loss of `1, …, S` photons (`Fock.SpacedCode.detects_loss`);
* the binomial code is a spaced code (`Fock.Binomial.spacedCode`), so its moments agree.

## Main definitions

* `Fock.SpacedCode D S`: two normalized codewords on `Fin D → ℂ` with spacing `S + 1` and
  alternating parity.
* `Fock.SpacedCode.moment C i ℓ`: the moment `∑_n desc(n, ℓ) |⟨n|W_i⟩|²`.
-/

open Finset Matrix

namespace Fock

/-- A qubit code on the truncated Fock space with spacing `S + 1`: the codeword `|W_i⟩` is
normalized and supported on photon numbers `p (S+1)` with `p ≡ i (mod 2)`. -/
structure SpacedCode (D S : ℕ) where
  /-- The codewords `|W_0⟩, |W_1⟩`. -/
  word : Fin 2 → Fin D → ℂ
  /-- Codeword `i` is supported on photon numbers `p (S+1)` with `p ≡ i (mod 2)`. -/
  supp : ∀ i m, word i m ≠ 0 → (S + 1) ∣ (m : ℕ) ∧ ((m : ℕ) / (S + 1)) % 2 = i
  /-- The codewords are normalized. -/
  norm : ∀ i, star (word i) ⬝ᵥ word i = 1

namespace SpacedCode

variable {D S : ℕ} (C : SpacedCode D S)

/-- The code space spanned by the two codewords. -/
noncomputable def code : QCode (Fin D) := Submodule.span ℂ (Set.range C.word)

/-- The codeword as a function of the photon number, zero from `D` on. -/
noncomputable def ext (i : Fin 2) (n : ℕ) : ℂ := if h : n < D then C.word i ⟨n, h⟩ else 0

theorem word_eq (i : Fin 2) : C.word i = fun m : Fin D => C.ext i (m : ℕ) := by
  funext m
  simp [ext, m.isLt]

theorem ext_eq_zero_of_le (i : Fin 2) {n : ℕ} (hn : D ≤ n) : C.ext i n = 0 := by
  simp [ext, show ¬ n < D by omega]

theorem ext_supp {i : Fin 2} {n : ℕ} (h : C.ext i n ≠ 0) :
    (S + 1) ∣ n ∧ (n / (S + 1)) % 2 = i := by
  by_cases hn : n < D
  · simp only [ext, hn, dite_true] at h
    exact C.supp i ⟨n, hn⟩ h
  · exact absurd (C.ext_eq_zero_of_le i (by omega)) h

/-- The moment `∑_n desc(n, ℓ) |⟨n|W_i⟩|²`, the expectation of `(a†)^ℓ a^ℓ` in `|W_i⟩`. -/
noncomputable def moment (i : Fin 2) (ℓ : ℕ) : ℝ :=
  ∑ n ∈ range D, (n.descFactorial ℓ : ℝ) * Complex.normSq (C.ext i n)

/-- Shifts by different losses `ℓ ≠ ℓ' ≤ S` have disjoint supports. -/
theorem ext_mul_ext_shift_eq_zero {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ S) (hℓ' : ℓ' ≤ S) (hne : ℓ ≠ ℓ')
    (i j : Fin 2) (m : ℕ) : star (C.ext i (m + ℓ)) * C.ext j (m + ℓ') = 0 := by
  by_cases h1 : C.ext i (m + ℓ) = 0
  · rw [h1, star_zero, zero_mul]
  by_cases h2 : C.ext j (m + ℓ') = 0
  · rw [h2, mul_zero]
  exfalso
  have d1 := (C.ext_supp h1).1
  have d2 := (C.ext_supp h2).1
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub d2 d1)
    omega
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub d1 d2)
    omega

/-- The two codewords have disjoint supports. -/
theorem ext_mul_ext_eq_zero {i j : Fin 2} (hij : i ≠ j) (n : ℕ) :
    star (C.ext i n) * C.ext j n = 0 := by
  by_cases h1 : C.ext i n = 0
  · rw [h1, star_zero, zero_mul]
  by_cases h2 : C.ext j n = 0
  · rw [h2, mul_zero]
  exact absurd (Fin.ext ((C.ext_supp h1).2.symm.trans (C.ext_supp h2).2)) hij

/-- **The Knill–Laflamme matrix elements of a spaced code**: for `ℓ, ℓ' ≤ S`,
`⟨W_i| (a†)^ℓ a^{ℓ'} |W_j⟩ = δ_{ℓ ℓ'} δ_{i j} · moment_i(ℓ)`. -/
theorem star_lossOp_dotProduct {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ S) (hℓ' : ℓ' ≤ S) (i j : Fin 2) :
    star (lossOp D ℓ *ᵥ C.word i) ⬝ᵥ (lossOp D ℓ' *ᵥ C.word j) =
      if ℓ = ℓ' ∧ i = j then (C.moment i ℓ : ℂ) else 0 := by
  rw [C.word_eq i, C.word_eq j, dotProduct]
  simp only [Pi.star_apply,
    lossOp_mulVec_apply D ℓ (C.ext i) (fun n hn => C.ext_eq_zero_of_le i hn),
    lossOp_mulVec_apply D ℓ' (C.ext j) (fun n hn => C.ext_eq_zero_of_le j hn)]
  have hterm : ∀ m : ℕ, star (((Real.sqrt ((m + ℓ).descFactorial ℓ) : ℝ) : ℂ) * C.ext i (m + ℓ)) *
      (((Real.sqrt ((m + ℓ').descFactorial ℓ') : ℝ) : ℂ) * C.ext j (m + ℓ')) =
      ((Real.sqrt ((m + ℓ).descFactorial ℓ) * Real.sqrt ((m + ℓ').descFactorial ℓ') : ℝ) : ℂ) *
        (star (C.ext i (m + ℓ)) * C.ext j (m + ℓ')) := by
    intro m
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  simp_rw [hterm]
  by_cases heq : ℓ = ℓ'
  · subst heq
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left ⟨rfl, rfl⟩, moment]
      -- shift the summation index
      have hshift := Binomial.sum_range_shift D ℓ
        (fun n => (n.descFactorial ℓ : ℝ) * Complex.normSq (C.ext i n))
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

theorem moment_zero (i : Fin 2) : C.moment i 0 = 1 := by
  have h := C.star_lossOp_dotProduct (Nat.zero_le S) (Nat.zero_le S) i i
  rw [lossOp_zero, one_mulVec, C.norm, ite_eq_left ⟨rfl, rfl⟩] at h
  exact_mod_cast h.symm

/-- The codewords are orthonormal. -/
theorem word_orthonormal (i j : Fin 2) :
    star (C.word i) ⬝ᵥ C.word j = if i = j then 1 else 0 := by
  have h := C.star_lossOp_dotProduct (Nat.zero_le S) (Nat.zero_le S) i j
  rw [lossOp_zero, one_mulVec, one_mulVec] at h
  rw [h]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, C.moment_zero]; simp
  · rw [ite_eq_right (fun h => hij h.2), ite_eq_right hij]

/-- **Loss correction is moment matching.** For `L ≤ S`, a spaced code corrects the loss of up
to `L` photons, `{a^ℓ : ℓ ≤ L}`, if and only if its two codewords have the same moments
`⟨(a†)^ℓ a^ℓ⟩` for `ℓ ≤ L` (arXiv:1602.00008v2, §II). -/
theorem corrects_loss_iff {L : ℕ} (hLS : L ≤ S) :
    QCode.Corrects C.code {E | ∃ ℓ ≤ L, E = lossOp D ℓ} ↔
      ∀ ℓ ≤ L, C.moment 0 ℓ = C.moment 1 ℓ := by
  unfold code
  rw [QCode.corrects_iff_of_orthonormal C.word_orthonormal rfl]
  constructor
  · intro h ℓ hℓ
    obtain ⟨c, hc⟩ := h _ ⟨ℓ, hℓ, rfl⟩ _ ⟨ℓ, hℓ, rfl⟩
    have h0 := hc 0 0
    have h1 := hc 1 1
    rw [C.star_lossOp_dotProduct (by omega) (by omega), ite_eq_left ⟨rfl, rfl⟩,
      ite_eq_left rfl] at h0 h1
    exact_mod_cast h0.trans h1.symm
  · rintro h _ ⟨ℓ, hℓ, rfl⟩ _ ⟨ℓ', hℓ', rfl⟩
    by_cases heq : ℓ = ℓ'
    · subst heq
      refine ⟨(C.moment 0 ℓ : ℂ), fun i j => ?_⟩
      rw [C.star_lossOp_dotProduct (by omega) (by omega)]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with h0 | h1
        · rw [h0]
        · rw [h1, h ℓ hℓ]
      · rw [ite_eq_right (fun h => hij h.2), ite_eq_right hij]
    · refine ⟨0, fun i j => ?_⟩
      rw [C.star_lossOp_dotProduct (by omega) (by omega), ite_eq_right (fun h => heq h.1)]
      split_ifs <;> rfl

/-- **Spaced codes detect loss**: a code with spacing `S + 1` detects the loss of `ℓ` photons
for every `1 ≤ ℓ ≤ S`. -/
theorem detects_loss {ℓ : ℕ} (hpos : 1 ≤ ℓ) (hℓ : ℓ ≤ S) :
    lossOp D ℓ ∈ QCode.detectable C.code := by
  unfold code
  rw [QCode.mem_detectable_iff_of_orthonormal C.word_orthonormal rfl]
  refine ⟨0, fun i j => ?_⟩
  have h := C.star_lossOp_dotProduct (Nat.zero_le S) hℓ i j
  rw [lossOp_zero, one_mulVec, ite_eq_right (fun h => by omega)] at h
  rw [h]
  split_ifs <;> rfl

end SpacedCode

/-! ### The binomial code is a spaced code -/

namespace Binomial

variable (N S : ℕ)

/-- The binomial code as a spaced code. -/
noncomputable def spacedCode : SpacedCode (dim N S) S where
  word := word N S
  supp i m h := by
    simp only [word, amp, ne_eq, Complex.ofReal_eq_zero, ite_eq_right_iff, not_forall] at h
    obtain ⟨⟨h1, -, h3⟩, -⟩ := h
    exact ⟨h1, h3⟩
  norm i := by rw [word_orthonormal, ite_eq_left rfl]

theorem spacedCode_code : (spacedCode N S).code = code N S := rfl

/-- The moments of the two binomial codewords agree up to order `min(N, S)`. -/
theorem spacedCode_moment_eq (ℓ : ℕ) (hS : ℓ ≤ S) (hN : ℓ ≤ N) :
    (spacedCode N S).moment 0 ℓ = (spacedCode N S).moment 1 ℓ :=
  ((spacedCode N S).corrects_loss_iff hS).1 (corrects_loss N S ℓ hS hN) ℓ le_rfl

end Binomial

end Fock
