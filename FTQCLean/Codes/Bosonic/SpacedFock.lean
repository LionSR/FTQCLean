/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.Binomial

/-!
# Spaced Fock-state codes: loss correction is moment matching

A code on one bosonic mode with `q` codewords `|W_0⟩, …, |W_{q-1}⟩`, each supported on photon
numbers `p (S+1)` that are multiples of a spacing `S + 1`, with `p ≡ i (mod q)` for `|W_i⟩`,
satisfies most of the Knill–Laflamme conditions for photon loss automatically: `a^ℓ |W_i⟩` lives
on photon numbers `≡ -ℓ (mod S+1)`, so for `ℓ ≠ ℓ' ≤ S` the states `a^ℓ |W_i⟩` and `a^{ℓ'} |W_j⟩`
are orthogonal, and for `ℓ = ℓ'` and `i ≠ j` they are orthogonal because `p mod q` differs. The
only remaining conditions are the diagonal ones,
`⟨W_i| (a†)^ℓ a^ℓ |W_i⟩ = ⟨W_j| (a†)^ℓ a^ℓ |W_j⟩`, equalities of the moments
`∑_n n (n-1) ⋯ (n-ℓ+1) |⟨n|W_i⟩|²`. For qubits (`q = 2`, `|W_0⟩` on even and `|W_1⟩` on odd
multiples) this is the reduction from which Michael et al. derive the binomial codes
(arXiv:1602.00008v3, §II). We prove:

* such a code corrects `{a^ℓ : ℓ ≤ L}`, `L ≤ S`, if and only if the moments of order `ℓ ≤ L` of
  all its codewords agree (`Fock.SpacedCode.corrects_loss_iff`);
* such a code always detects the loss of `1, …, S` photons (`Fock.SpacedCode.detects_loss`);
* the binomial code is a spaced code (`Fock.Binomial.spacedCode`), so its moments agree.

## Main definitions

* `Fock.SpacedCode q D S`: `q` normalized codewords on `Fin D → ℂ` with spacing `S + 1`, the
  codeword `i` on multiples `p (S+1)` with `p ≡ i (mod q)`.
* `Fock.SpacedCode.moment C i ℓ`: the moment `∑_n desc(n, ℓ) |⟨n|W_i⟩|²`.
-/

open Finset Matrix

namespace Fock

/-- A code with `q` codewords on the truncated Fock space with spacing `S + 1`: the codeword
`|W_i⟩` is normalized and supported on photon numbers `p (S+1)` with `p ≡ i (mod q)`. -/
structure SpacedCode (q D S : ℕ) where
  /-- The codewords `|W_0⟩, …, |W_{q-1}⟩`. -/
  word : Fin q → Fin D → ℂ
  /-- Codeword `i` is supported on photon numbers `p (S+1)` with `p ≡ i (mod q)`. -/
  supp : ∀ i m, word i m ≠ 0 → (S + 1) ∣ (m : ℕ) ∧ ((m : ℕ) / (S + 1)) % q = i
  /-- The codewords are normalized. -/
  norm : ∀ i, star (word i) ⬝ᵥ word i = 1

namespace SpacedCode

variable {q D S : ℕ} (C : SpacedCode q D S)

/-- The code space spanned by the two codewords. -/
noncomputable def code : QCode (Fin D) := Submodule.span ℂ (Set.range C.word)

/-- The codeword as a function of the photon number, zero from `D` on. -/
noncomputable def ext (i : Fin q) (n : ℕ) : ℂ := if h : n < D then C.word i ⟨n, h⟩ else 0

theorem word_eq (i : Fin q) : C.word i = fun m : Fin D => C.ext i (m : ℕ) := by
  funext m
  simp [ext, m.isLt]

theorem ext_eq_zero_of_le (i : Fin q) {n : ℕ} (hn : D ≤ n) : C.ext i n = 0 := by
  simp [ext, show ¬ n < D by omega]

theorem ext_supp {i : Fin q} {n : ℕ} (h : C.ext i n ≠ 0) :
    (S + 1) ∣ n ∧ (n / (S + 1)) % q = i := by
  by_cases hn : n < D
  · simp only [ext, hn, dite_true] at h
    exact C.supp i ⟨n, hn⟩ h
  · exact absurd (C.ext_eq_zero_of_le i (by omega)) h

/-- The moment `∑_n desc(n, ℓ) |⟨n|W_i⟩|²`, the expectation of `(a†)^ℓ a^ℓ` in `|W_i⟩`. -/
noncomputable def moment (i : Fin q) (ℓ : ℕ) : ℝ :=
  ∑ n ∈ range D, (n.descFactorial ℓ : ℝ) * Complex.normSq (C.ext i n)

/-- Shifts by different losses `ℓ ≠ ℓ' ≤ S` have disjoint supports. -/
theorem ext_mul_ext_shift_eq_zero {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ S) (hℓ' : ℓ' ≤ S) (hne : ℓ ≠ ℓ')
    (i j : Fin q) (m : ℕ) : star (C.ext i (m + ℓ)) * C.ext j (m + ℓ') = 0 := by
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

/-- Different codewords have disjoint supports. -/
theorem ext_mul_ext_eq_zero {i j : Fin q} (hij : i ≠ j) (n : ℕ) :
    star (C.ext i n) * C.ext j n = 0 := by
  by_cases h1 : C.ext i n = 0
  · rw [h1, star_zero, zero_mul]
  by_cases h2 : C.ext j n = 0
  · rw [h2, mul_zero]
  exact absurd (Fin.ext ((C.ext_supp h1).2.symm.trans (C.ext_supp h2).2)) hij

/-- Matrix elements of two losses with a weight `g` of the number of photons left. -/
theorem sum_star_shift_mul {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ S) (hℓ' : ℓ' ≤ S) (g : ℝ → ℝ) (i j : Fin q) :
    ∑ m : Fin D, ((g (m : ℕ) * (Real.sqrt (((m : ℕ) + ℓ).descFactorial ℓ) *
        Real.sqrt (((m : ℕ) + ℓ').descFactorial ℓ')) : ℝ) : ℂ) *
        (star (C.ext i ((m : ℕ) + ℓ)) * C.ext j ((m : ℕ) + ℓ')) =
      if ℓ = ℓ' ∧ i = j then ((∑ n ∈ range D, g ((n : ℝ) - ℓ) * (n.descFactorial ℓ : ℝ) *
        Complex.normSq (C.ext i n) : ℝ) : ℂ) else 0 := by
  by_cases heq : ℓ = ℓ'
  · subst heq
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have hshift := Binomial.sum_range_shift D ℓ
        (fun n => g ((n : ℝ) - ℓ) * (n.descFactorial ℓ : ℝ) * Complex.normSq (C.ext i n))
        (fun n hn => by simp [Nat.descFactorial_eq_zero_iff_lt.2 hn])
        (fun n hn => by simp [C.ext_eq_zero_of_le i hn])
      rw [← hshift, Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (((m : ℕ) + ℓ).descFactorial ℓ))
      rw [this, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Nat.cast_add,
        add_sub_cancel_right]
      push_cast
      ring
    · rw [ite_eq_right (fun h => hij h.2)]
      simp only [C.ext_mul_ext_eq_zero hij, mul_zero, Finset.sum_const_zero]
  · rw [ite_eq_right (fun h => heq h.1)]
    simp only [C.ext_mul_ext_shift_eq_zero hℓ hℓ' heq, mul_zero, Finset.sum_const_zero]

/-- **The Knill–Laflamme matrix elements of a spaced code**: for `ℓ, ℓ' ≤ S`,
`⟨W_i| (a†)^ℓ a^{ℓ'} |W_j⟩ = δ_{ℓ ℓ'} δ_{i j} · moment_i(ℓ)`. -/
theorem star_lossOp_dotProduct {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ S) (hℓ' : ℓ' ≤ S) (i j : Fin q) :
    star (lossOp D ℓ *ᵥ C.word i) ⬝ᵥ (lossOp D ℓ' *ᵥ C.word j) =
      if ℓ = ℓ' ∧ i = j then (C.moment i ℓ : ℂ) else 0 := by
  have h := C.sum_star_shift_mul hℓ hℓ' (fun _ => 1) i j
  simp only [one_mul] at h
  rw [moment, ← h, C.word_eq i, C.word_eq j, dotProduct]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Pi.star_apply, lossOp_mulVec_apply D ℓ (C.ext i) (fun n hn => C.ext_eq_zero_of_le i hn),
    lossOp_mulVec_apply D ℓ' (C.ext j) (fun n hn => C.ext_eq_zero_of_le j hn), star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem moment_zero (i : Fin q) : C.moment i 0 = 1 := by
  have h := C.star_lossOp_dotProduct (Nat.zero_le S) (Nat.zero_le S) i i
  rw [lossOp_zero, one_mulVec, C.norm, ite_eq_left ⟨rfl, rfl⟩] at h
  exact_mod_cast h.symm

/-- The codewords are orthonormal. -/
theorem word_orthonormal (i j : Fin q) :
    star (C.word i) ⬝ᵥ C.word j = if i = j then 1 else 0 := by
  have h := C.star_lossOp_dotProduct (Nat.zero_le S) (Nat.zero_le S) i j
  rw [lossOp_zero, one_mulVec, one_mulVec] at h
  rw [h]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, C.moment_zero]; simp
  · rw [ite_eq_right (fun h => hij h.2), ite_eq_right hij]

/-- **Loss correction is moment matching.** For `L ≤ S`, a spaced code corrects the loss of up
to `L` photons, `{a^ℓ : ℓ ≤ L}`, if and only if all its codewords have the same moments
`⟨(a†)^ℓ a^ℓ⟩` for `ℓ ≤ L` (for qubits, arXiv:1602.00008v3, §II). -/
theorem corrects_loss_iff {L : ℕ} (hLS : L ≤ S) :
    QCode.Corrects C.code {E | ∃ ℓ ≤ L, E = lossOp D ℓ} ↔
      ∀ ℓ ≤ L, ∀ i j, C.moment i ℓ = C.moment j ℓ := by
  unfold code
  rw [QCode.corrects_iff_of_orthonormal C.word_orthonormal rfl]
  constructor
  · intro h ℓ hℓ i j
    obtain ⟨c, hc⟩ := h _ ⟨ℓ, hℓ, rfl⟩ _ ⟨ℓ, hℓ, rfl⟩
    have h0 := hc i i
    have h1 := hc j j
    rw [C.star_lossOp_dotProduct (by omega) (by omega), ite_eq_left ⟨rfl, rfl⟩,
      ite_eq_left rfl] at h0 h1
    exact_mod_cast h0.trans h1.symm
  · rintro h _ ⟨ℓ, hℓ, rfl⟩ _ ⟨ℓ', hℓ', rfl⟩
    by_cases heq : ℓ = ℓ'
    · subst heq
      rcases isEmpty_or_nonempty (Fin q) with hq | ⟨⟨i₀⟩⟩
      · exact ⟨0, fun i => isEmptyElim i⟩
      refine ⟨(C.moment i₀ ℓ : ℂ), fun i j => ?_⟩
      rw [C.star_lossOp_dotProduct (by omega) (by omega)]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, h ℓ hℓ i i₀]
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
noncomputable def spacedCode : SpacedCode 2 (dim N S) S where
  word := word N S
  supp i m h := by
    simp only [word, amp, ne_eq, Complex.ofReal_eq_zero, ite_eq_right_iff, not_forall] at h
    obtain ⟨⟨h1, -, h3⟩, -⟩ := h
    exact ⟨h1, h3⟩
  norm i := by rw [word_orthonormal, ite_eq_left rfl]

/-- The moments of the two binomial codewords agree up to order `min(N, S)`. -/
theorem spacedCode_moment_eq (ℓ : ℕ) (hS : ℓ ≤ S) (hN : ℓ ≤ N) :
    (spacedCode N S).moment 0 ℓ = (spacedCode N S).moment 1 ℓ :=
  ((spacedCode N S).corrects_loss_iff hS).1 (corrects_loss N S ℓ hS hN) ℓ le_rfl 0 1

end Binomial

end Fock
