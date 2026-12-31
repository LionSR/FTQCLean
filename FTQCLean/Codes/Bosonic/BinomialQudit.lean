/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.BinomialGain
import FTQCLean.Codes.Bosonic.SpacedDephasing
import FTQCLean.Codes.Bosonic.SpacedRotation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Heralded errors, dual basis, logical `X`, and qudit binomial codes

This module completes the remaining exact algebraic results of Michael, Silveri, Brierley, Albert,
Salmilehto, Jiang and Girvin, *New class of quantum error-correcting codes for a bosonic mode*,
arXiv:1602.00008v3, Phys. Rev. X 6, 031006 (2016):

1. **Heralding `S - 2N` further errors** (§II.A, Fig. 1): when `S > 2N`, the binomial code
   corrects up to `N` photon losses and `N` photon gains, and the `S - 2N` intermediate shifts
   `N + 1 ≤ k ≤ S - N` are detectable and map the code space orthogonally to all corrected loss and
   gain subspaces (`Fock.Binomial.heralds_loss_of_two_mul_lt`, `Fock.SpacedCode.heralds_loss`).
2. **Dual basis words `|W_±⟩` and logical `X`** (§VI, eq. (38); Appendix B, eq. (B5)): explicit
   amplitudes `(-1)^{b·p} √(C(N+1, p) / 2^{N+1})` of `|W_±⟩ = (|W_0⟩ ± |W_1⟩)/√2`, orthonormality,
   action of the logical `Z` rotation, and the unitary Householder reflection
   `logicalX = I - 2 |W_-⟩⟨W_-|` swapping `|W_0⟩ ↔ |W_1⟩`.
3. **Extended binomial coefficients `binom(n, m)_d`** (Appendix C, eqs. (C1)–(C3), with the
   corrected base case `binom(n, m)_1 = δ_{m, 0}`): generating function
   `∑_m binom(n, m)_d X^m = (∑_{j < d} X^j)^n`, root-of-unity sum identity for `d ∤ k`, and
   polynomial moment identity across residue classes modulo `d`.
4. **Qudit binomial codes** (§II.A, eq. (9); Appendix C, eqs. (C5)–(C8)): `d`-dimensional bosonic
   codes packaged as `Fock.SpacedCode d (dim d N S) S`, proving orthonormality, equal photon-number
   moments up to order `N`, closed-form first and second moments `α₁` and `α₂`, loss correction for
   `L ≤ min(N, S)`, loss+dephasing correction for `L ≤ S`, `L + 2M ≤ N`, and rotation symmetry.

## Main definitions

* `Fock.Binomial.dualWord N S b`: the dual-basis codewords `|W_+⟩` (`b = 0`) and `|W_-⟩` (`b = 1`).
* `Fock.Binomial.logicalX N S`: the unitary logical `X` operator `I - 2 |W_-⟩⟨W_-|`.
* `Fock.extBinom n m d`: the extended binomial coefficient `binom(n, m)_d`.
* `Fock.BinomialQudit.word d N S μ`: the qudit binomial codeword `|W_μ⟩` (`μ : Fin d`).
* `Fock.BinomialQudit.spacedCode d N S hd`: the qudit binomial code as a `Fock.SpacedCode`.
-/

open Finset Matrix Polynomial

namespace Fock

/-! ## Part 1: Heralding further errors (Section II.A, Fig. 1) -/

namespace SpacedCode

variable {q D S : ℕ} (C : SpacedCode q D S)

/-- **Spaced codes herald losses between `L + 1` and `S`.** Whenever `L < k ≤ S`, the error `a^k`
is detectable and its image `a^k |W_i⟩` is orthogonal to every corrected loss subspace `a^ℓ |W_j⟩`
for `ℓ ≤ L`. -/
theorem heralds_loss {L k : ℕ} (hLk : L < k) (hkS : k ≤ S) :
    lossOp D k ∈ QCode.detectable C.code ∧
      ∀ ℓ ≤ L, ∀ i j : Fin q,
        star (lossOp D k *ᵥ C.word i) ⬝ᵥ (lossOp D ℓ *ᵥ C.word j) = 0 := by
  refine ⟨C.detects_loss (by omega) hkS, fun ℓ hℓ i j => ?_⟩
  rw [C.star_lossOp_dotProduct hkS (by omega), ite_eq_right (fun h => by omega)]

end SpacedCode

namespace Binomial

variable (N S : ℕ)

/-- There are exactly `S - 2 * N` integers `k` in the heralding band `N + 1 ≤ k ≤ S - N`. -/
theorem card_heralded_shifts (h : 2 * N ≤ S) :
    (Finset.Icc (N + 1) (S - N)).card = S - 2 * N := by
  rw [Nat.card_Icc]
  omega

/-- **Heralding `S - 2N` further errors when `S > 2N`** (Michael et al., arXiv:1602.00008v3,
§II.A, Fig. 1): for `2N < S` and a Fock space `D ≥ dim N S + N`, the binomial code corrects up to
`N` photon losses and `N` photon gains, and every intermediate loss `a^k` with
`N + 1 ≤ k ≤ S - N` (a band of `S - 2N` errors) is detectable and maps the code space orthogonally
to every corrected loss space `a^ℓ |W_j⟩` (`ℓ ≤ N`) and every corrected gain space
`(a†)^g |W_j⟩` (`g ≤ N`). -/
theorem heralds_loss_of_two_mul_lt {D : ℕ} (hD : dim N S + N ≤ D) (hS : 2 * N < S) :
    QCode.Corrects (codeIn N S D)
      ({E | ∃ ℓ ≤ N, E = annihilation D ^ ℓ} ∪ {E | ∃ g ≤ N, E = creation D ^ g}) ∧
    ∀ k ∈ Finset.Icc (N + 1) (S - N),
      lossOp D k ∈ QCode.detectable (codeIn N S D) ∧
      (∀ ℓ ≤ N, ∀ i j : Fin 2,
        star (lossOp D k *ᵥ wordIn N S D i) ⬝ᵥ (lossOp D ℓ *ᵥ wordIn N S D j) = 0) ∧
      (∀ g ≤ N, ∀ i j : Fin 2,
        star (lossOp D k *ᵥ wordIn N S D i) ⬝ᵥ (gainOp D g *ᵥ wordIn N S D j) = 0) := by
  have hD0 : dim N S ≤ D := le_of_add_le_left hD
  refine ⟨?_, fun k hk => ?_⟩
  · refine (corrects_loss_gain_dephasing N S N N 0 hD (by omega) le_rfl le_rfl (by omega)).mono ?_
    rintro E (hE | hE)
    · exact Or.inl (Or.inl hE)
    · exact Or.inl (Or.inr hE)
  · rw [Finset.mem_Icc] at hk
    obtain ⟨hk1, hk2⟩ := hk
    refine ⟨?_, ?_, ?_⟩
    · unfold codeIn
      rw [QCode.mem_detectable_iff_of_orthonormal (wordIn_orthonormal N S hD0) rfl]
      obtain ⟨c, hc⟩ := kl_loss_loss N S hD0 (ℓ := 0) (ℓ' := k) (d := 0) (d' := 0)
        (Nat.zero_le S) (by omega) (fun h => by omega)
      refine ⟨c, fun i j => ?_⟩
      simpa [lossDephOp, lossOp_zero] using hc i j
    · intro ℓ hℓ i j
      have hne : k ≠ ℓ := by omega
      have hmul : ∀ m : ℕ, lossVec N S i k 0 m * lossVec N S j ℓ 0 m = 0 := by
        intro m
        rw [lossVec, lossVec]
        have ha := amp_mul_amp_shift_eq_zero N S (i := i) (j := j) (by omega) (by omega) hne m
        calc _ = (m : ℝ) ^ 0 * (m : ℝ) ^ 0 * Real.sqrt ((m + k).descFactorial k) *
              Real.sqrt ((m + ℓ).descFactorial ℓ) *
              (amp N S i (m + k) * amp N S j (m + ℓ)) := by ring
          _ = 0 := by rw [ha, mul_zero]
      have hdot : star (lossDephOp D k 0 *ᵥ wordIn N S D i) ⬝ᵥ
          (lossDephOp D ℓ 0 *ᵥ wordIn N S D j) = 0 := by
        rw [lossErr_mulVec N S hD0, lossErr_mulVec N S hD0,
          star_ofReal_dotProduct (lossVec N S i k 0) (lossVec N S j ℓ 0)]
        simp [hmul]
      simpa [lossDephOp] using hdot
    · intro g hg i j
      have hdot := (kl_loss_gain N S hD0 (ℓ := k) (d := 0) (g := g) (d' := 0)
        (by omega) (by omega) i j).1
      simpa [lossDephOp, gainErr] using hdot

/-! ## Part 2: Dual basis words `|W_±⟩` (Appendix B, eq. (B5)) and logical `X` (eq. (38)) -/

/-- The dual-basis codewords `|W_+⟩ = (|W_0⟩ + |W_1⟩) / √2` (`b = 0`) and
`|W_-⟩ = (|W_0⟩ - |W_1⟩) / √2` (`b = 1`) (Michael et al., arXiv:1602.00008v3, Appendix B,
eq. (B5)). -/
noncomputable def dualWord (b : Fin 2) : Fin (dim N S) → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (word N S 0 + ((-1 : ℂ) ^ (b : ℕ)) • word N S 1)

theorem dualWord_mem_code (b : Fin 2) : dualWord N S b ∈ code N S := by
  unfold dualWord code
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.subset_span ⟨0, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

/-- **Explicit formula for the dual-basis codewords** (arXiv:1602.00008v3, Appendix B, eq. (B5)):
`|W_±⟩ = ∑_{p=0}^{N+1} (±1)^p √(C(N+1, p) / 2^{N+1}) |p(S+1)⟩`. -/
theorem dualWord_apply (b : Fin 2) (m : Fin (dim N S)) :
    dualWord N S b m =
      if (S + 1) ∣ (m : ℕ) ∧ (m : ℕ) / (S + 1) ≤ N + 1 then
        (((-1 : ℝ) ^ ((b : ℕ) * ((m : ℕ) / (S + 1))) *
          Real.sqrt (((N + 1).choose ((m : ℕ) / (S + 1)) : ℝ) / 2 ^ (N + 1)) : ℝ) : ℂ)
      else 0 := by
  have hsqrt : (1 / Real.sqrt 2 : ℝ) *
      Real.sqrt (((N + 1).choose ((m : ℕ) / (S + 1)) : ℝ) / 2 ^ N) =
      Real.sqrt (((N + 1).choose ((m : ℕ) / (S + 1)) : ℝ) / 2 ^ (N + 1)) := by
    rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [pow_succ]
    ring
  simp only [dualWord, Pi.smul_apply, Pi.add_apply, smul_eq_mul, word, amp, Fin.val_zero,
    Fin.val_one]
  by_cases h : (S + 1) ∣ (m : ℕ) ∧ (m : ℕ) / (S + 1) ≤ N + 1
  · rw [ite_eq_left h]
    rcases Nat.mod_two_eq_zero_or_one ((m : ℕ) / (S + 1)) with hp | hp
    · have h0 : (S + 1) ∣ (m : ℕ) ∧ (m : ℕ) / (S + 1) ≤ N + 1 ∧ (m : ℕ) / (S + 1) % 2 = 0 :=
        ⟨h.1, h.2, hp⟩
      have h1 : ¬ ((S + 1) ∣ (m : ℕ) ∧ (m : ℕ) / (S + 1) ≤ N + 1 ∧ (m : ℕ) / (S + 1) % 2 = 1) :=
        fun ⟨_, _, h'⟩ => by omega
      rw [ite_eq_left h0, ite_eq_right h1]
      have heven : Even ((b : ℕ) * ((m : ℕ) / (S + 1))) :=
        (Nat.even_iff.2 hp).mul_left (b : ℕ)
      rw [heven.neg_one_pow, one_mul, ← hsqrt]
      push_cast
      ring
    · have h0 : ¬ ((S + 1) ∣ (m : ℕ) ∧ (m : ℕ) / (S + 1) ≤ N + 1 ∧ (m : ℕ) / (S + 1) % 2 = 0) :=
        fun ⟨_, _, h'⟩ => by omega
      have h1 : (S + 1) ∣ (m : ℕ) ∧ (m : ℕ) / (S + 1) ≤ N + 1 ∧ (m : ℕ) / (S + 1) % 2 = 1 :=
        ⟨h.1, h.2, hp⟩
      rw [ite_eq_right h0, ite_eq_left h1]
      have hpow : (-1 : ℝ) ^ ((b : ℕ) * ((m : ℕ) / (S + 1))) = (-1 : ℝ) ^ (b : ℕ) := by
        rw [mul_comm, pow_mul, (Nat.odd_iff.2 hp).neg_one_pow]
      rw [hpow, ← hsqrt]
      push_cast
      ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩),
      ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]
    simp

/-- The dual-basis codewords `|W_+⟩, |W_-⟩` are orthonormal. -/
theorem dualWord_orthonormal (a b : Fin 2) :
    star (dualWord N S a) ⬝ᵥ dualWord N S b = if a = b then 1 else 0 := by
  have h00 := word_orthonormal N S 0 0
  have h01 := word_orthonormal N S 0 1
  have h10 := word_orthonormal N S 1 0
  have h11 := word_orthonormal N S 1 1
  simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    at h00 h01 h10 h11
  unfold dualWord
  rw [star_smul, smul_dotProduct, dotProduct_smul, star_add, star_smul,
    add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    h00, h01, h10, h11]
  have hsq : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [this]
    push_cast
    rfl
  have hstar : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [hstar]
  rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with rfl | rfl <;>
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, star_one, star_neg,
      smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
  · calc _ = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 + 1) := by ring
      _ = (1 / 2 : ℂ) * (1 + 1) := by rw [hsq]
      _ = 1 := by ring
  · ring
  · ring
  · calc _ = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 + 1) := by ring
      _ = (1 / 2 : ℂ) * (1 + 1) := by rw [hsq]
      _ = 1 := by ring

/-- The logical `Z` rotation `R(π/(S+1))` maps `|W_+⟩ ↔ |W_-⟩`. -/
theorem rotOp_mulVec_dualWord_logical (b : Fin 2) :
    rotOp (dim N S) (2 * Real.pi / (2 * (S + 1) : ℕ)) *ᵥ dualWord N S b =
      dualWord N S (1 - b) := by
  have h0 := (spacedCode N S).rotOp_mulVec_word_logical 0
  have h1 := (spacedCode N S).rotOp_mulVec_word_logical 1
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  have hphase0 : Complex.exp (((2 * Real.pi / (2 : ℕ) : ℝ) : ℂ) * ((0 : ℕ) : ℂ) * Complex.I) =
      1 := by simp
  have hphase1 : Complex.exp (((2 * Real.pi / (2 : ℕ) : ℝ) : ℂ) * ((1 : ℕ) : ℂ) * Complex.I) =
      -1 := by
    have : (((2 * Real.pi / (2 : ℕ) : ℝ) : ℂ) * ((1 : ℕ) : ℂ) * Complex.I) =
        Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  rw [hphase0, one_smul] at h0
  rw [hphase1] at h1
  unfold dualWord
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  change ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (rotOp (dim N S) (2 * Real.pi / (2 * (S + 1) : ℕ)) *ᵥ (spacedCode N S).word 0 +
        ((-1 : ℂ) ^ (b : ℕ)) •
          (rotOp (dim N S) (2 * Real.pi / (2 * (S + 1) : ℕ)) *ᵥ (spacedCode N S).word 1)) = _
  rw [h0, h1]
  rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with rfl | rfl <;>
    simp [spacedCode]

/-- **Logical `X` operator** (arXiv:1602.00008v3, §VI, eq. (38)): the unitary Householder
reflection `I - 2 |W_-⟩⟨W_-|`, which fixes `|W_+⟩`, negates `|W_-⟩`, and swaps `|W_0⟩ ↔ |W_1⟩`. -/
noncomputable def logicalX : Matrix (Fin (dim N S)) (Fin (dim N S)) ℂ :=
  1 - (2 : ℂ) • Matrix.vecMulVec (dualWord N S 1) (star (dualWord N S 1))

theorem logicalX_hermitian : (logicalX N S)ᴴ = logicalX N S := by
  ext i j
  simp only [logicalX, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_sub, star_mul',
    Complex.star_def, map_ofNat]
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [hij, Ne.symm hij, mul_comm]

theorem logicalX_mul_self : logicalX N S * logicalX N S = 1 := by
  have hnorm : star (dualWord N S 1) ⬝ᵥ dualWord N S 1 = 1 := by
    simpa using dualWord_orthonormal N S 1 1
  have hproj : Matrix.vecMulVec (dualWord N S 1) (star (dualWord N S 1)) *
      Matrix.vecMulVec (dualWord N S 1) (star (dualWord N S 1)) =
      Matrix.vecMulVec (dualWord N S 1) (star (dualWord N S 1)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ k, dualWord N S 1 i * star (dualWord N S 1) k *
            (dualWord N S 1 k * star (dualWord N S 1) j)
        = dualWord N S 1 i * (∑ k, star (dualWord N S 1) k * dualWord N S 1 k) *
            star (dualWord N S 1) j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = dualWord N S 1 i * (star (dualWord N S 1) ⬝ᵥ dualWord N S 1) *
            star (dualWord N S 1) j := rfl
      _ = dualWord N S 1 i * star (dualWord N S 1) j := by rw [hnorm, mul_one]
  unfold logicalX
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hproj]
  ext i j
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem logicalX_unitary :
    (logicalX N S)ᴴ * logicalX N S = 1 ∧ logicalX N S * (logicalX N S)ᴴ = 1 := by
  rw [logicalX_hermitian, logicalX_mul_self]
  exact ⟨rfl, rfl⟩

/-- `logicalX |W_0⟩ = |W_1⟩` and `logicalX |W_1⟩ = |W_0⟩`. -/
theorem logicalX_mulVec_word (i : Fin 2) :
    logicalX N S *ᵥ word N S i = word N S (1 - i) := by
  have h00 := word_orthonormal N S 0 0
  have h01 := word_orthonormal N S 0 1
  have h10 := word_orthonormal N S 1 0
  have h11 := word_orthonormal N S 1 1
  simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    at h00 h01 h10 h11
  have hvec : ∀ w : Fin (dim N S) → ℂ,
      logicalX N S *ᵥ w = w - ((2 : ℂ) * (star (dualWord N S 1) ⬝ᵥ w)) • dualWord N S 1 := by
    intro w
    rw [logicalX, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    funext m
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hsq : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [this]; push_cast; rfl
  have hdot0 : star (dualWord N S 1) ⬝ᵥ word N S 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    unfold dualWord
    rw [star_smul, smul_dotProduct, star_add, star_smul, add_dotProduct, smul_dotProduct,
      h00, h10]
    simp [Complex.conj_ofReal]
  have hdot1 : star (dualWord N S 1) ⬝ᵥ word N S 1 = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    unfold dualWord
    rw [star_smul, smul_dotProduct, star_add, star_smul, add_dotProduct, smul_dotProduct,
      h01, h11]
    simp [Complex.conj_ofReal]
  rw [hvec]
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · rw [hdot0]
    funext m
    simp only [dualWord, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Fin.val_one, pow_one, neg_mul, one_mul, sub_zero]
    have hcoeff : (2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      rw [mul_assoc, hsq]; ring
    calc word N S 0 m - (2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (word N S 0 m + -(word N S 1 m)))
        = word N S 0 m - ((2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (word N S 0 m - word N S 1 m) := by ring
      _ = word N S 1 m := by rw [hcoeff]; ring
  · rw [hdot1]
    funext m
    simp only [dualWord, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Fin.val_one, pow_one, neg_mul, one_mul, sub_self]
    have hcoeff : (2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      rw [mul_assoc, hsq]; ring
    calc word N S 1 m - (2 : ℂ) * -((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (word N S 0 m + -(word N S 1 m)))
        = word N S 1 m + ((2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (word N S 0 m - word N S 1 m) := by ring
      _ = word N S 0 m := by rw [hcoeff]; ring

end Binomial

/-! ## Part 3: Extended binomial coefficients (Appendix C, eqs. (C1)–(C3)) -/

/-- **Extended binomial (polynomial) coefficients `binom(n, m)_d`** (Michael et al.,
arXiv:1602.00008v3, Appendix C, eq. (C1), with the corrected base case `binom(n, m)_1 = δ_{m, 0}`):
the coefficient of `X^m` in `(1 + X + ⋯ + X^{d-1})^n`. -/
def extBinom : ℕ → ℕ → ℕ → ℕ
  | n, m, 0 => if n = 0 ∧ m = 0 then 1 else 0
  | _, m, 1 => if m = 0 then 1 else 0
  | n, m, d + 2 =>
      ∑ k ∈ range (n + 1), if k ≤ m then n.choose k * extBinom k (m - k) (d + 1) else 0

theorem extBinom_one (n m : ℕ) : extBinom n m 1 = if m = 0 then 1 else 0 := rfl

theorem extBinom_two (n m : ℕ) : extBinom n m 2 = n.choose m := by
  simp only [extBinom]
  by_cases hm : m ≤ n
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      split_ifs with h1 h2
      · omega
      · simp
      · rfl
    · intro hm'; exact absurd (Finset.mem_range.2 (by omega)) hm'
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ n := by rw [Finset.mem_range] at hk; omega
    split_ifs with h1 h2
    · omega
    · simp
    · rfl

private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem eval_finset_sum' {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `extBinom n m d` vanishes for `m > n * (d - 1)`. -/
theorem extBinom_eq_zero_of_gt : ∀ {d n m : ℕ}, 1 ≤ d → n * (d - 1) < m → extBinom n m d = 0
  | 0, _, _, hd, _ => by omega
  | 1, _, m, _, hm => by simp [extBinom]; omega
  | d + 2, n, m, _, hm => by
      simp only [extBinom]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' : k ≤ n := by rw [Finset.mem_range] at hk; omega
      split_ifs with hkm
      · have hmul : k * (d + 1) ≤ n * (d + 1) := Nat.mul_le_mul_right (d + 1) hk'
        have hgt : k * (d + 1 - 1) < m - k := by
          simp only [Nat.add_sub_cancel]
          have h1 : k * d + k = k * (d + 1) := by ring
          have hm' : n * (d + 1) < m := by rwa [show d + 2 - 1 = d + 1 by omega] at hm
          omega
        rw [extBinom_eq_zero_of_gt (by omega) hgt, mul_zero]
      · rfl

/-- **Generating function coefficient identity** (Appendix C, eq. (C2)): for every `d, n, m : ℕ`,
the `m`-th coefficient of `(∑_{j < d} X^j)^n` is `extBinom n m d`. -/
theorem coeff_geom_pow_eq_extBinom {R : Type*} [CommSemiring R] :
    ∀ (d n m : ℕ),
      ((∑ j ∈ range d, (Polynomial.X : Polynomial R) ^ j) ^ n).coeff m = (extBinom n m d : R)
  | 0, n, m => by
      simp only [Finset.range_zero, Finset.sum_empty, extBinom]
      cases n with
      | zero => simp [Polynomial.coeff_one]
      | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
  | 1, n, m => by
      simp [extBinom, Polynomial.coeff_one]
  | d + 2, n, m => by
      set Q : Polynomial R := ∑ j ∈ range (d + 1), Polynomial.X ^ j
      have hsplit : ∑ j ∈ range (d + 2), (Polynomial.X : Polynomial R) ^ j =
          Polynomial.X * Q + 1 := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      rw [hsplit, add_pow]
      simp only [one_pow, mul_one, coeff_finset_sum, extBinom, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, mul_comm ((Polynomial.X : Polynomial R) ^ k * Q ^ k),
        ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with hkm
      · rw [coeff_geom_pow_eq_extBinom (d + 1) k (m - k), Nat.cast_mul]
      · simp

/-- **Generating function of the extended binomial coefficients** (arXiv:1602.00008v3, Appendix C,
eq. (C2)): for `d ≥ 1`,
`∑_{m=0}^{n(d-1)} binom(n, m)_d X^m = (∑_{j=0}^{d-1} X^j)^n`. -/
theorem extBinom_generating {R : Type*} [CommSemiring R] {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∑ m ∈ range (n * (d - 1) + 1), Polynomial.C (extBinom n m d : R) * Polynomial.X ^ m =
      (∑ j ∈ range d, (Polynomial.X : Polynomial R) ^ j) ^ n := by
  ext m
  rw [coeff_geom_pow_eq_extBinom d n m, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m ≤ n * (d - 1)
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; rw [ite_eq_right hkm.symm]
    · intro hm'; exact absurd (Finset.mem_range.2 (by omega)) hm'
  · rw [extBinom_eq_zero_of_gt hd (by omega), Nat.cast_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ n * (d - 1) := by rw [Finset.mem_range] at hk; omega
    rw [ite_eq_right (by omega)]

/-- The extended binomial coefficients of order `(n, d)` sum to `d^n`. -/
theorem sum_extBinom {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∑ m ∈ range (n * (d - 1) + 1), extBinom n m d = d ^ n := by
  have h := congrArg (Polynomial.eval (1 : ℕ)) (extBinom_generating (R := ℕ) hd n)
  rw [eval_finset_sum', Polynomial.eval_pow, eval_finset_sum'] at h
  simpa using h

/-- **Root-of-unity sum identity** (arXiv:1602.00008v3, Appendix C, eq. (C3), corrected): for a
primitive `d`-th root of unity `w`, `n ≥ 1`, and any `k` not divisible by `d`,
`∑_{m=0}^{n(d-1)} binom(n, m)_d w^{k m} = 0`. -/
theorem sum_extBinom_root_pow_eq_zero {d n k : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {w : ℂ} (hw : IsPrimitiveRoot w d) (hk : ¬ d ∣ k) :
    ∑ m ∈ range (n * (d - 1) + 1), (extBinom n m d : ℂ) * w ^ (k * m) = 0 := by
  have hgen := congrArg (Polynomial.eval (w ^ k)) (extBinom_generating (R := ℂ) hd n)
  rw [eval_finset_sum', Polynomial.eval_pow, eval_finset_sum'] at hgen
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hgen
  have hLHS : ∑ m ∈ range (n * (d - 1) + 1), (extBinom n m d : ℂ) * w ^ (k * m) =
      ∑ m ∈ range (n * (d - 1) + 1), (extBinom n m d : ℂ) * (w ^ k) ^ m :=
    Finset.sum_congr rfl fun m _ => by rw [pow_mul]
  rw [hLHS, hgen]
  have hne : w ^ k ≠ 1 := fun h => hk (hw.dvd_of_pow_eq_one k h)
  have hgeom : (∑ j ∈ range d, (w ^ k) ^ j) * (w ^ k - 1) = 0 := by
    rw [geom_sum_mul, ← pow_mul, mul_comm k d, pow_mul, hw.pow_eq_one, one_pow, sub_self]
  have hzero : ∑ j ∈ range d, (w ^ k) ^ j = 0 :=
    (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hne)
  rw [hzero, zero_pow (by omega)]

/-! ### Formal derivatives and residue-class moment matching -/

private theorem iterate_derivative_X_pow (r m : ℕ) :
    (Polynomial.derivative (R := ℂ))^[r] (Polynomial.X ^ m) =
      Polynomial.C ((m.descFactorial r : ℕ) : ℂ) * Polynomial.X ^ (m - r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    cases hmr : m - r with
    | zero =>
      have hlt : m < r + 1 := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.2 hlt]
      simp
    | succ t =>
      have hsub : m - (r + 1) = t := by omega
      have hdesc : m.descFactorial (r + 1) = (t + 1) * m.descFactorial r := by
        rw [Nat.descFactorial_succ, hmr]
      rw [hsub, hdesc, Nat.add_sub_cancel]
      simp only [Nat.cast_mul, Polynomial.C_mul]
      ring

private theorem iterate_derivative_eval_eq_zero_of_pow_dvd (z : ℂ) (r : ℕ) :
    ∀ (M : ℕ) (F : Polynomial ℂ),
      r < M → (Polynomial.X - Polynomial.C z) ^ M ∣ F →
      ((Polynomial.derivative^[r]) F).eval z = 0 := by
  induction r with
  | zero =>
    intro M F hM hdiv
    obtain ⟨G, rfl⟩ := hdiv
    simp [zero_pow (by omega : M ≠ 0)]
  | succ r ih =>
    intro M F hM hdiv
    obtain ⟨G, rfl⟩ := hdiv
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Function.iterate_succ_apply, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one]
    have hdvd : (Polynomial.X - Polynomial.C z) ^ M' ∣
        (Polynomial.C ((M' + 1 : ℕ) : ℂ) * (Polynomial.X - Polynomial.C z) ^ M' * G +
          (Polynomial.X - Polynomial.C z) ^ (M' + 1) * Polynomial.derivative G) := by
      refine dvd_add ?_ ?_
      · exact ⟨Polynomial.C ((M' + 1 : ℕ) : ℂ) * G, by ring⟩
      · exact ⟨(Polynomial.X - Polynomial.C z) * Polynomial.derivative G, by rw [pow_succ]; ring⟩
    exact ih M' _ (by omega) hdvd

private theorem sum_extBinom_descFactorial_mul_pow_eq_zero {d N r : ℕ} (hd : 1 ≤ d) (hr : r ≤ N)
    {z : ℂ} (hz : ∑ j ∈ range d, z ^ j = 0) :
    ∑ m ∈ range ((N + 1) * (d - 1) + 1),
      (extBinom (N + 1) m d : ℂ) * ((m.descFactorial r : ℕ) : ℂ) * z ^ m = 0 := by
  set Q : Polynomial ℂ := ∑ j ∈ range d, Polynomial.X ^ j
  have hQz : Q.eval z = 0 := by
    rw [show Q = ∑ j ∈ range d, Polynomial.X ^ j from rfl, eval_finset_sum']
    simpa using hz
  have hdvdQ : Polynomial.X - Polynomial.C z ∣ Q := Polynomial.dvd_iff_isRoot.2 hQz
  have hdvdF : (Polynomial.X - Polynomial.C z) ^ (N + 1) ∣ Q ^ (N + 1) :=
    pow_dvd_pow_of_dvd hdvdQ (N + 1)
  have hderiv0 : ((Polynomial.derivative^[r]) (Q ^ (N + 1))).eval z = 0 :=
    iterate_derivative_eval_eq_zero_of_pow_dvd z r (N + 1) (Q ^ (N + 1)) (by omega) hdvdF
  have hiter_sum : ∀ (k : ℕ) (s : Finset ℕ) (f : ℕ → Polynomial ℂ),
      (Polynomial.derivative (R := ℂ))^[k] (∑ m ∈ s, f m) =
        ∑ m ∈ s, (Polynomial.derivative (R := ℂ))^[k] (f m) := by
    intro k s f
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [Function.iterate_succ_apply']
  have hiter_C_mul : ∀ (k : ℕ) (c : ℂ) (P : Polynomial ℂ),
      (Polynomial.derivative (R := ℂ))^[k] (Polynomial.C c * P) =
        Polynomial.C c * (Polynomial.derivative (R := ℂ))^[k] P := by
    intro k c P
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
        Function.iterate_succ_apply']
  have hgen := extBinom_generating (R := ℂ) hd (N + 1)
  rw [← hgen, hiter_sum] at hderiv0
  have hmul : z ^ r * (∑ m ∈ range ((N + 1) * (d - 1) + 1),
      ((Polynomial.derivative (R := ℂ))^[r]
        (Polynomial.C (extBinom (N + 1) m d : ℂ) * Polynomial.X ^ m))).eval z = 0 := by
    rw [hderiv0, mul_zero]
  rw [eval_finset_sum', Finset.mul_sum] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hiter_C_mul, iterate_derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hmr : r ≤ m
  · have : z ^ r * z ^ (m - r) = z ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hmr]
    calc (extBinom (N + 1) m d : ℂ) * ((m.descFactorial r : ℕ) : ℂ) * z ^ m
        = (extBinom (N + 1) m d : ℂ) * ((m.descFactorial r : ℕ) : ℂ) *
            (z ^ r * z ^ (m - r)) := by rw [this]
      _ = z ^ r * ((extBinom (N + 1) m d : ℂ) * (((m.descFactorial r : ℕ) : ℂ) * z ^ (m - r))) :=
          by ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]
    simp

/-- **Polynomial-weighted root-of-unity sum vanishes up to degree `N`** (generalizing
`Fock.sum_neg_one_pow_choose_eval` to arbitrary `d ≥ 1`): for any `z : ℂ` with
`∑_{j < d} z^j = 0` and any polynomial `P` of degree at most `N`,
`∑_m binom(N+1, m)_d P(m) z^m = 0`. -/
theorem sum_extBinom_eval_mul_pow_eq_zero {d N : ℕ} (hd : 1 ≤ d)
    {z : ℂ} (hz : ∑ j ∈ range d, z ^ j = 0) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ N) :
    ∑ m ∈ range ((N + 1) * (d - 1) + 1),
      (extBinom (N + 1) m d : ℂ) * P.eval (m : ℂ) * z ^ m = 0 := by
  -- Strong induction on the degree bound `k` of `P`.
  suffices ∀ k ≤ N, ∀ Q : Polynomial ℂ, Q.natDegree ≤ k →
      ∑ m ∈ range ((N + 1) * (d - 1) + 1),
        (extBinom (N + 1) m d : ℂ) * Q.eval (m : ℂ) * z ^ m = 0 from
    this P.natDegree hdeg P le_rfl
  intro k
  induction k with
  | zero =>
    intro _ Q hQ
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)]
    have h0 := sum_extBinom_descFactorial_mul_pow_eq_zero hd (Nat.zero_le N) hz
    have hsum : ∑ m ∈ range ((N + 1) * (d - 1) + 1),
        (extBinom (N + 1) m d : ℂ) * (Polynomial.C (Q.coeff 0)).eval (m : ℂ) * z ^ m =
        Q.coeff 0 * ∑ m ∈ range ((N + 1) * (d - 1) + 1),
          (extBinom (N + 1) m d : ℂ) * ((m.descFactorial 0 : ℕ) : ℂ) * z ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by simp; ring
    rw [hsum, h0, mul_zero]
  | succ k ih =>
    intro hk Q hQ
    by_cases hlt : Q.natDegree ≤ k
    · exact ih (by omega) Q hlt
    · have hdegQ : Q.natDegree = k + 1 := by omega
      set R : Polynomial ℂ := Q - Polynomial.C Q.leadingCoeff * descPochhammer ℂ (k + 1)
      have hRdeg : R.natDegree ≤ k := by
        have hmon := monic_descPochhammer (R := ℂ) (k + 1)
        have hdpdeg : (descPochhammer ℂ (k + 1)).natDegree = k + 1 :=
          descPochhammer_natDegree ℂ (k + 1)
        have hQne : Q ≠ 0 := by
          intro h0; subst h0; simp at hdegQ
        have hlcne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQne
        have hdeg_term : (Polynomial.C Q.leadingCoeff * descPochhammer ℂ (k + 1)).natDegree =
            k + 1 := by
          rw [Polynomial.natDegree_C_mul hlcne, hdpdeg]
        by_cases hR0 : R = 0
        · simp [hR0]
        · have hRlt : R.natDegree < k + 1 := by
            have hle : R.natDegree ≤ k + 1 :=
              (Polynomial.natDegree_sub_le _ _).trans (by omega)
            refine lt_of_le_of_ne hle fun heq => ?_
            have hcoeff : R.coeff (k + 1) = 0 := by
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
              have h1 : Q.coeff (k + 1) = Q.leadingCoeff := by
                rw [← hdegQ]; rfl
              have h2 : (descPochhammer ℂ (k + 1)).coeff (k + 1) = 1 := by
                calc (descPochhammer ℂ (k + 1)).coeff (k + 1)
                    = (descPochhammer ℂ (k + 1)).coeff (descPochhammer ℂ (k + 1)).natDegree := by
                        rw [hdpdeg]
                  _ = 1 := hmon.leadingCoeff
              rw [h1, h2, mul_one, sub_self]
            exact Polynomial.leadingCoeff_ne_zero.2 hR0
              (by rw [Polynomial.leadingCoeff, heq]; exact hcoeff)
          omega
      have hRsum := ih (by omega) R hRdeg
      have hDsum := sum_extBinom_descFactorial_mul_pow_eq_zero hd hk hz
      have hdecomp : ∑ m ∈ range ((N + 1) * (d - 1) + 1),
          (extBinom (N + 1) m d : ℂ) * Q.eval (m : ℂ) * z ^ m =
          (∑ m ∈ range ((N + 1) * (d - 1) + 1),
            (extBinom (N + 1) m d : ℂ) * R.eval (m : ℂ) * z ^ m) +
          Q.leadingCoeff * (∑ m ∈ range ((N + 1) * (d - 1) + 1),
            (extBinom (N + 1) m d : ℂ) * ((m.descFactorial (k + 1) : ℕ) : ℂ) * z ^ m) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          descPochhammer_eval_eq_descFactorial]
        ring
      rw [hdecomp, hRsum, hDsum, mul_zero, add_zero]

/-- **Equal residue-class polynomial sums modulo `d`** (generalizing
`Fock.sum_even_choose_eval_eq_sum_odd` to arbitrary `d ≥ 1`, Appendix C, eqs. (C5)–(C7)):
for every real polynomial `P` of degree at most `N` and every residue class `μ : Fin d`,
`∑_{m ≡ μ (mod d)} binom(N+1, m)_d P(m) = (1/d) ∑_m binom(N+1, m)_d P(m)`. -/
theorem sum_extBinom_mod_eval_eq {d N : ℕ} (hd : 1 ≤ d) (μ : Fin d)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ N) :
    ∑ m ∈ range ((N + 1) * (d - 1) + 1),
      (if m % d = (μ : ℕ) then (extBinom (N + 1) m d : ℝ) * P.eval (m : ℝ) else 0) =
      (∑ m ∈ range ((N + 1) * (d - 1) + 1), (extBinom (N + 1) m d : ℝ) * P.eval (m : ℝ)) / d := by
  have hd0 : d ≠ 0 := by omega
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  rw [eq_div_iff hdR]
  -- Lift the identity to `ℂ` and apply discrete Fourier orthogonality with `w = e^{2πi/d}`.
  apply Complex.ofReal_injective
  push_cast
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hw : IsPrimitiveRoot w d := Complex.isPrimitiveRoot_exp d hd0
  set Pc : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
  have hPc_deg : Pc.natDegree ≤ N := Polynomial.natDegree_map_le.trans hdeg
  have hPc_eval : ∀ m : ℕ, Pc.eval (m : ℂ) = ((P.eval (m : ℝ) : ℝ) : ℂ) := by
    intro m
    have := Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := P) (x := (m : ℝ))
    simpa [Pc] using this
  -- Indicator of `m % d = μ` via `∑_{k < d} w^{k (m + d - μ)}`.
  have hind : ∀ m : ℕ,
      (∑ k ∈ range d, w ^ (k * (m + (d - (μ : ℕ))))) =
        if m % d = (μ : ℕ) then (d : ℂ) else 0 := by
    intro m
    have hpow : ∀ k : ℕ, w ^ (k * (m + (d - (μ : ℕ)))) = (w ^ (m + (d - (μ : ℕ)))) ^ k :=
      fun k => by rw [mul_comm, pow_mul]
    simp_rw [hpow]
    by_cases hmod : m % d = (μ : ℕ)
    · rw [ite_eq_left hmod]
      have hdvd : d ∣ (m + (d - (μ : ℕ))) := by
        have h1 : d * (m / d) + m % d = m := Nat.div_add_mod m d
        refine ⟨m / d + 1, ?_⟩
        have hlt := μ.isLt
        rw [mul_add, mul_one]
        omega
      obtain ⟨t, ht⟩ := hdvd
      have hw1 : w ^ (m + (d - (μ : ℕ))) = 1 := by
        rw [ht, pow_mul, hw.pow_eq_one, one_pow]
      simp [hw1]
    · rw [ite_eq_right hmod]
      have hndvd : ¬ d ∣ (m + (d - (μ : ℕ))) := by
        rintro ⟨q, hq⟩
        have h1 : d * (m / d) + m % d = m := Nat.div_add_mod m d
        have hlt := μ.isLt
        have hmlt : m % d < d := Nat.mod_lt m (by omega)
        have hlt1 : d * (m / d) < d * q := by omega
        have hlt2 : d * q < d * (m / d + 2) := by rw [mul_add]; omega
        have hqge : m / d < q := Nat.lt_of_mul_lt_mul_left hlt1
        have hqlt : q < m / d + 2 := Nat.lt_of_mul_lt_mul_left hlt2
        have hqeq : q = m / d + 1 := by omega
        rw [hqeq, mul_add, mul_one] at hq
        omega
      have hne : w ^ (m + (d - (μ : ℕ))) ≠ 1 := fun h => hndvd (hw.dvd_of_pow_eq_one _ h)
      have hgeom : (∑ k ∈ range d, (w ^ (m + (d - (μ : ℕ)))) ^ k) *
          (w ^ (m + (d - (μ : ℕ))) - 1) = 0 := by
        rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow, sub_self]
      exact (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hne)
  -- Express LHS * d as a double sum over `k < d` and `m`.
  have hLHS : (∑ m ∈ range ((N + 1) * (d - 1) + 1),
      (if m % d = (μ : ℕ) then (extBinom (N + 1) m d : ℂ) * ((P.eval (m : ℝ) : ℝ) : ℂ)
        else 0)) * (d : ℂ) =
      ∑ k ∈ range d, w ^ (k * (d - (μ : ℕ))) *
        ∑ m ∈ range ((N + 1) * (d - 1) + 1),
          (extBinom (N + 1) m d : ℂ) * Pc.eval (m : ℂ) * (w ^ k) ^ m := by
    rw [Finset.sum_mul]
    calc ∑ m ∈ range ((N + 1) * (d - 1) + 1),
          (if m % d = (μ : ℕ) then (extBinom (N + 1) m d : ℂ) * ((P.eval (m : ℝ) : ℝ) : ℂ)
            else 0) * (d : ℂ)
        = ∑ m ∈ range ((N + 1) * (d - 1) + 1),
            (extBinom (N + 1) m d : ℂ) * Pc.eval (m : ℂ) *
              (∑ k ∈ range d, w ^ (k * (m + (d - (μ : ℕ))))) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hind m, hPc_eval m]
          split_ifs <;> simp
      _ = ∑ m ∈ range ((N + 1) * (d - 1) + 1), ∑ k ∈ range d,
            w ^ (k * (d - (μ : ℕ))) *
              ((extBinom (N + 1) m d : ℂ) * Pc.eval (m : ℂ) * (w ^ k) ^ m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_add, pow_add, ← pow_mul]
          ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  -- Simplify cast of LHS to match `hLHS`.
  have hcast : (∑ m ∈ range ((N + 1) * (d - 1) + 1),
      ((if m % d = (μ : ℕ) then (extBinom (N + 1) m d : ℝ) * P.eval (m : ℝ) else 0 : ℝ) : ℂ)) *
      (d : ℂ) =
      (∑ m ∈ range ((N + 1) * (d - 1) + 1),
        (if m % d = (μ : ℕ) then (extBinom (N + 1) m d : ℂ) * ((P.eval (m : ℝ) : ℝ) : ℂ)
          else 0)) * (d : ℂ) := by
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  rw [hcast, hLHS]
  -- Only `k = 0` survives in the sum over `k ∈ range d`.
  rw [Finset.sum_eq_single 0]
  · simp only [zero_mul, pow_zero, one_pow, mul_one, one_mul]
    refine Finset.sum_congr rfl fun m _ => by rw [hPc_eval]
  · intro k hk hk0
    have hklt : k < d := Finset.mem_range.1 hk
    have hndvd : ¬ d ∣ k := fun hdvd => by
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hne : w ^ k ≠ 1 := fun h => hndvd (hw.dvd_of_pow_eq_one k h)
    have hgeom : (∑ j ∈ range d, (w ^ k) ^ j) * (w ^ k - 1) = 0 := by
      rw [geom_sum_mul, ← pow_mul, mul_comm k d, pow_mul, hw.pow_eq_one, one_pow, sub_self]
    have hz : ∑ j ∈ range d, (w ^ k) ^ j = 0 :=
      (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hne)
    rw [sum_extBinom_eval_mul_pow_eq_zero hd hz Pc hPc_deg, mul_zero]
  · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0

/-! ### Closed-form first and second moments of the extended binomial distribution -/

/-- `∑_m m · binom(n, m)_d = d^n · n (d - 1) / 2`. -/
theorem sum_mul_extBinom {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∑ m ∈ range (n * (d - 1) + 1), (m : ℝ) * (extBinom n m d : ℝ) =
      (d : ℝ) ^ n * (n : ℝ) * ((d : ℝ) - 1) / 2 := by
  have hgen := congrArg Polynomial.derivative (extBinom_generating (R := ℝ) hd n)
  have heval := congrArg (Polynomial.eval (1 : ℝ)) hgen
  rw [map_sum, eval_finset_sum'] at heval
  have hLHS : ∑ m ∈ range (n * (d - 1) + 1),
      (Polynomial.derivative (Polynomial.C (extBinom n m d : ℝ) * Polynomial.X ^ m)).eval 1 =
      ∑ m ∈ range (n * (d - 1) + 1), (m : ℝ) * (extBinom n m d : ℝ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    simp [mul_comm]
  set Q : Polynomial ℝ := ∑ j ∈ range d, Polynomial.X ^ j
  have hQ1 : Q.eval 1 = (d : ℝ) := by
    rw [show Q = ∑ j ∈ range d, Polynomial.X ^ j from rfl, eval_finset_sum']
    simp
  have hQ'1 : (Polynomial.derivative Q).eval 1 = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    rw [map_sum, eval_finset_sum']
    have hsum : ∑ j ∈ range d, (Polynomial.derivative ((Polynomial.X : Polynomial ℝ) ^ j)).eval 1 =
        ((∑ j ∈ range d, j : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [Polynomial.derivative_X_pow]; simp
    rw [hsum, Finset.sum_range_id]
    have hcast : ((d * (d - 1) / 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
      have hdvd : 2 ∣ d * (d - 1) := by
        rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · refine ⟨(2 * k + 1) * k, ?_⟩
          simp only [Nat.add_sub_cancel]; ring
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
      norm_num
    exact hcast
  rw [hLHS, Polynomial.derivative_pow, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, hQ1, hQ'1] at heval
  cases n with
  | zero => simp at heval ⊢
  | succ n =>
    simp only [Nat.add_sub_cancel] at heval
    rw [heval, pow_succ]
    ring

/-- `∑_m m (m - 1) · binom(n, m)_d = d^n · (n(n-1)((d-1)/2)^2 + n(d-1)(d-2)/3)`. -/
theorem sum_mul_sub_one_extBinom {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∑ m ∈ range (n * (d - 1) + 1), (m : ℝ) * ((m : ℝ) - 1) * (extBinom n m d : ℝ) =
      (d : ℝ) ^ n * ((n : ℝ) * ((n : ℝ) - 1) * (((d : ℝ) - 1) / 2) ^ 2 +
        (n : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 3) := by
  have hgen := congrArg (fun P => Polynomial.derivative (Polynomial.derivative P))
    (extBinom_generating (R := ℝ) hd n)
  have heval := congrArg (Polynomial.eval (1 : ℝ)) hgen
  rw [map_sum, map_sum, eval_finset_sum'] at heval
  have hLHS : ∑ m ∈ range (n * (d - 1) + 1),
      (Polynomial.derivative (Polynomial.derivative
        (Polynomial.C (extBinom n m d : ℝ) * Polynomial.X ^ m))).eval 1 =
      ∑ m ∈ range (n * (d - 1) + 1), (m : ℝ) * ((m : ℝ) - 1) * (extBinom n m d : ℝ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
      push_cast
      ring
  set Q : Polynomial ℝ := ∑ j ∈ range d, Polynomial.X ^ j
  have hQ1 : Q.eval 1 = (d : ℝ) := by
    rw [show Q = ∑ j ∈ range d, Polynomial.X ^ j from rfl, eval_finset_sum']
    simp
  have hQ'1 : (Polynomial.derivative Q).eval 1 = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    rw [map_sum, eval_finset_sum']
    have hsum : ∑ j ∈ range d, (Polynomial.derivative ((Polynomial.X : Polynomial ℝ) ^ j)).eval 1 =
        ((∑ j ∈ range d, j : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [Polynomial.derivative_X_pow]; simp
    rw [hsum, Finset.sum_range_id]
    have hdvd : 2 ∣ d * (d - 1) := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · refine ⟨(2 * k + 1) * k, ?_⟩
        simp only [Nat.add_sub_cancel]; ring
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
    norm_num
  have hQ''1 : (Polynomial.derivative (Polynomial.derivative Q)).eval 1 =
      (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 3 := by
    rw [map_sum, map_sum, eval_finset_sum']
    have hsum : ∑ j ∈ range d,
        (Polynomial.derivative (Polynomial.derivative ((Polynomial.X : Polynomial ℝ) ^ j))).eval 1 =
        ∑ j ∈ range d, (j : ℝ) * ((j : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X_pow]
      cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
        push_cast
        ring
    rw [hsum]
    have hsum_id : ∀ D : ℕ, ∑ j ∈ range D, (j : ℝ) * ((j : ℝ) - 1) =
        (D : ℝ) * ((D : ℝ) - 1) * ((D : ℝ) - 2) / 3 := by
      intro D
      induction D with
      | zero => simp
      | succ D ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    exact hsum_id d
  rw [hLHS, Polynomial.derivative_pow, Polynomial.derivative_mul, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_pow] at heval
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, hQ1, hQ'1, hQ''1] at heval
  cases n with
  | zero => simp at heval ⊢
  | succ n =>
    cases n with
    | zero =>
      rw [heval]
      simp [pow_one]
      ring
    | succ n =>
      rw [heval]
      simp only [Nat.add_sub_cancel]
      rw [show (d : ℝ) ^ (n + 1 + 1) = (d : ℝ) ^ n * (d : ℝ) * (d : ℝ) by ring,
        show (d : ℝ) ^ (n + 1) = (d : ℝ) ^ n * (d : ℝ) by ring]
      push_cast
      ring

/-! ## Part 4: Qudit binomial codes (Section II.A, eq. (9); Appendix C, eqs. (C5)–(C8)) -/

namespace BinomialQudit

variable (d N S : ℕ)

/-- The dimension `(N+1)(d-1)(S+1) + 1` of the truncated Fock space holding the qudit binomial
code. For `d = 2` this coincides with `Fock.Binomial.dim N S`. -/
abbrev dim : ℕ := (N + 1) * (d - 1) * (S + 1) + 1

/-- The amplitude of the qudit binomial codeword `|W_μ⟩` at photon number `n`
(arXiv:1602.00008v3, eq. (9)). -/
noncomputable def amp (μ n : ℕ) : ℝ :=
  if (S + 1) ∣ n ∧ n / (S + 1) ≤ (N + 1) * (d - 1) ∧ (n / (S + 1)) % d = μ then
    Real.sqrt ((extBinom (N + 1) (n / (S + 1)) d : ℝ) / (d : ℝ) ^ N)
  else 0

/-- The qudit binomial codeword `|W_μ⟩` for `μ : Fin d` (arXiv:1602.00008v3, eq. (9)). -/
noncomputable def word (μ : Fin d) : Fin (dim d N S) → ℂ := fun m => (amp d N S μ m : ℂ)

/-- The qudit binomial code space spanned by `{|W_μ⟩ : μ < d}`. -/
noncomputable def code : QCode (Fin (dim d N S)) := Submodule.span ℂ (Set.range (word d N S))

/-- For `d = 2`, the qudit binomial amplitudes coincide identically with `Fock.Binomial.amp`. -/
theorem amp_two_eq (μ n : ℕ) : amp 2 N S μ n = Binomial.amp N S μ n := by
  simp only [amp, Binomial.amp, show 2 - 1 = 1 by rfl, mul_one, extBinom_two]
  norm_cast

/-- For `d = 2`, the qudit binomial codewords coincide with `Fock.Binomial.word`. -/
theorem word_two_eq (μ : Fin 2) (m : Fin (dim 2 N S)) :
    word 2 N S μ m = Binomial.word N S μ ⟨m.val, by simpa [dim, Binomial.dim] using m.isLt⟩ := by
  simp [word, Binomial.word, amp_two_eq]

theorem amp_eq_zero_of_le {μ n : ℕ} (hn : dim d N S ≤ n) : amp d N S μ n = 0 := by
  rw [amp, ite_eq_right]
  rintro ⟨⟨q, rfl⟩, hq, -⟩
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos S)] at hq
  have : (S + 1) * q ≤ (N + 1) * (d - 1) * (S + 1) := by nlinarith
  change (N + 1) * (d - 1) * (S + 1) + 1 ≤ _ at hn
  omega

/-- Sums over the photon numbers of the qudit code reduce to sums over `p = n / (S + 1)`. -/
theorem sum_range_dvd (g : ℕ → ℝ) :
    ∑ n ∈ range (dim d N S),
      (if (S + 1) ∣ n ∧ n / (S + 1) ≤ (N + 1) * (d - 1) then g (n / (S + 1)) else 0) =
      ∑ p ∈ range ((N + 1) * (d - 1) + 1), g p := by
  rw [← Finset.sum_filter]
  have himg : (range (dim d N S)).filter
      (fun n => (S + 1) ∣ n ∧ n / (S + 1) ≤ (N + 1) * (d - 1)) =
      (range ((N + 1) * (d - 1) + 1)).image (fun p => p * (S + 1)) := by
    ext n
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, hq⟩
      rw [Nat.mul_div_cancel_left _ (Nat.succ_pos S)] at hq
      exact ⟨q, by omega, by ring⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, ⟨p, by ring⟩, ?_⟩
      · have : p * (S + 1) ≤ (N + 1) * (d - 1) * (S + 1) := Nat.mul_le_mul_right _ (by omega)
        change p * (S + 1) < (N + 1) * (d - 1) * (S + 1) + 1
        omega
      · rw [Nat.mul_div_cancel _ (Nat.succ_pos S)]; omega
  rw [himg, Finset.sum_image]
  · exact Finset.sum_congr rfl fun p _ => by rw [Nat.mul_div_cancel _ (Nat.succ_pos S)]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos S) h

/-- Weighted sum of `|⟨n|W_μ⟩|²` reduces to a residue-class sum of extended binomial
coefficients. -/
theorem sum_mul_amp_sq (g : ℕ → ℝ) (μ : Fin d) :
    ∑ n ∈ range (dim d N S), g n * (amp d N S μ n * amp d N S μ n) =
      (∑ p ∈ range ((N + 1) * (d - 1) + 1),
        if p % d = (μ : ℕ) then (extBinom (N + 1) p d : ℝ) * g (p * (S + 1)) else 0) /
        (d : ℝ) ^ N := by
  have hmul : ∀ n, g n * (amp d N S μ n * amp d N S μ n) =
      if (S + 1) ∣ n ∧ n / (S + 1) ≤ (N + 1) * (d - 1) then
        (if (n / (S + 1)) % d = (μ : ℕ) then
          (extBinom (N + 1) (n / (S + 1)) d : ℝ) * g (n / (S + 1) * (S + 1)) / (d : ℝ) ^ N
        else 0)
      else 0 := by
    intro n
    unfold amp
    by_cases h : (S + 1) ∣ n ∧ n / (S + 1) ≤ (N + 1) * (d - 1)
    · rw [ite_eq_left h, Nat.div_mul_cancel h.1]
      by_cases hp : (n / (S + 1)) % d = (μ : ℕ)
      · rw [ite_eq_left ⟨h.1, h.2, hp⟩, ite_eq_left hp, Real.mul_self_sqrt (by positivity)]
        ring
      · rw [ite_eq_right (by tauto), ite_eq_right hp, mul_zero, mul_zero]
    · rw [ite_eq_right (by tauto), ite_eq_right h, mul_zero, mul_zero]
  simp_rw [hmul]
  rw [sum_range_dvd d N S (fun p => if p % d = (μ : ℕ) then
    (extBinom (N + 1) p d : ℝ) * g (p * (S + 1)) / (d : ℝ) ^ N else 0), Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp

/-- Every qudit binomial codeword `|W_μ⟩` has unit norm (for `d ≥ 1`). -/
theorem word_norm {d : ℕ} (hd : 1 ≤ d) (N S : ℕ) (μ : Fin d) :
    star (word d N S μ) ⬝ᵥ word d N S μ = 1 := by
  rw [dotProduct]
  have hreal : ∑ m : Fin (dim d N S), star (word d N S μ) m * word d N S μ m =
      ((∑ n ∈ range (dim d N S), (1 : ℝ) * (amp d N S μ n * amp d N S μ n) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [word, Complex.conj_ofReal]
  rw [hreal, sum_mul_amp_sq]
  have hmod := sum_extBinom_mod_eval_eq (N := N) hd μ (1 : Polynomial ℝ) (by simp)
  simp only [Polynomial.eval_one, mul_one] at hmod ⊢
  rw [hmod]
  have hsum : ∑ m ∈ range ((N + 1) * (d - 1) + 1), (extBinom (N + 1) m d : ℝ) =
      (d : ℝ) ^ (N + 1) := by
    exact_mod_cast sum_extBinom hd (N + 1)
  rw [hsum]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hval : (d : ℝ) ^ (N + 1) / (d : ℝ) / (d : ℝ) ^ N = 1 := by
    rw [pow_succ]
    field_simp
  rw [hval, Complex.ofReal_one]

/-- The qudit binomial code packaged as a `Fock.SpacedCode d (dim d N S) S`. -/
noncomputable def spacedCode {d : ℕ} (hd : 1 ≤ d) (N S : ℕ) :
    SpacedCode d (dim d N S) S where
  word := word d N S
  supp μ m h := by
    simp only [word, amp, ne_eq, Complex.ofReal_eq_zero, ite_eq_right_iff, not_forall] at h
    obtain ⟨⟨h1, -, h3⟩, -⟩ := h
    exact ⟨h1, h3⟩
  norm := word_norm hd N S

theorem spacedCode_ext {d : ℕ} (hd : 1 ≤ d) (N S : ℕ) (μ : Fin d) (n : ℕ) :
    (spacedCode hd N S).ext μ n = ((amp d N S μ n : ℝ) : ℂ) := by
  by_cases hn : n < dim d N S
  · simp [SpacedCode.ext, hn, spacedCode, word]
  · rw [(spacedCode hd N S).ext_eq_zero_of_le μ (by omega), amp_eq_zero_of_le d N S (by omega),
      Complex.ofReal_zero]

/-- **Orthonormality of the qudit binomial codewords** (arXiv:1602.00008v3, eq. (9)). -/
theorem word_orthonormal {d : ℕ} (hd : 1 ≤ d) (N S : ℕ) (μ ν : Fin d) :
    star (word d N S μ) ⬝ᵥ word d N S ν = if μ = ν then 1 else 0 :=
  (spacedCode hd N S).word_orthonormal μ ν

/-- **Equal photon-number moments up to order `N`** (arXiv:1602.00008v3, Appendix C,
eqs. (C5)–(C7)): for `k ≤ N`, every qudit codeword `|W_μ⟩` has the same `k`-th moment
`⟨W_μ| n̂^k |W_μ⟩`, equal to `(S+1)^k / d^{N+1} ∑_p binom(N+1, p)_d p^k`. -/
theorem powMoment_eq_avg {d : ℕ} (hd : 1 ≤ d) (N S k : ℕ) (hk : k ≤ N) (μ : Fin d) :
    (spacedCode hd N S).powMoment μ k =
      ((S : ℝ) + 1) ^ k *
        (∑ p ∈ range ((N + 1) * (d - 1) + 1), (extBinom (N + 1) p d : ℝ) * (p : ℝ) ^ k) /
        (d : ℝ) ^ (N + 1) := by
  have h1 : (spacedCode hd N S).powMoment μ k =
      ∑ n ∈ range (dim d N S), (n : ℝ) ^ k * (amp d N S μ n * amp d N S μ n) := by
    rw [SpacedCode.powMoment]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [spacedCode_ext, Complex.normSq_ofReal]
  rw [h1, sum_mul_amp_sq]
  have hmod := sum_extBinom_mod_eval_eq hd μ
    ((Polynomial.C ((S : ℝ) + 1) * Polynomial.X) ^ k)
    ((Polynomial.natDegree_pow_le).trans (by
      calc k * (Polynomial.C ((S : ℝ) + 1) * Polynomial.X).natDegree ≤ k * 1 :=
            Nat.mul_le_mul_left _ ((Polynomial.natDegree_C_mul_le _ _).trans
              Polynomial.natDegree_X_le)
        _ ≤ N := by omega))
  have heval : ∀ p : ℕ, ((Polynomial.C ((S : ℝ) + 1) * Polynomial.X) ^ k).eval (p : ℝ) =
      ((p * (S + 1) : ℕ) : ℝ) ^ k := by
    intro p
    simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    push_cast
    ring
  simp_rw [heval] at hmod
  rw [hmod]
  have hfactor : ∑ m ∈ range ((N + 1) * (d - 1) + 1),
      (extBinom (N + 1) m d : ℝ) * ((m * (S + 1) : ℕ) : ℝ) ^ k =
      ((S : ℝ) + 1) ^ k *
        ∑ m ∈ range ((N + 1) * (d - 1) + 1), (extBinom (N + 1) m d : ℝ) * (m : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.cast_mul, mul_pow, Nat.cast_add, Nat.cast_one]
    ring
  rw [hfactor, div_div, ← pow_succ']

/-- All `d` qudit codewords have equal power moments `⟨n̂^k⟩` for `k ≤ N` (eqs. (C5)–(C7)). -/
theorem powMoment_eq {d : ℕ} (hd : 1 ≤ d) (N S k : ℕ) (hk : k ≤ N) (μ ν : Fin d) :
    (spacedCode hd N S).powMoment μ k = (spacedCode hd N S).powMoment ν k := by
  rw [powMoment_eq_avg hd N S k hk μ, powMoment_eq_avg hd N S k hk ν]

/-- **Mean photon number `α₁` of the qudit binomial code** (arXiv:1602.00008v3, Appendix C,
eq. (C8)): for `N ≥ 1`, every codeword has mean photon number
`⟨W_μ| n̂ |W_μ⟩ = (N + 1)(S + 1)(d - 1) / 2`. -/
theorem mean_photon {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : 1 ≤ N) (S : ℕ) (μ : Fin d) :
    (spacedCode hd N S).powMoment μ 1 = ((N : ℝ) + 1) * ((S : ℝ) + 1) * ((d : ℝ) - 1) / 2 := by
  rw [powMoment_eq_avg hd N S 1 hN μ]
  have hsum : ∑ p ∈ range ((N + 1) * (d - 1) + 1), (extBinom (N + 1) p d : ℝ) * (p : ℝ) ^ 1 =
      (d : ℝ) ^ (N + 1) * ((N : ℝ) + 1) * ((d : ℝ) - 1) / 2 := by
    have h := sum_mul_extBinom hd (N + 1)
    push_cast at h
    rw [← h]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsum, pow_one]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp

/-- **Second photon-number moment of the qudit binomial code** (arXiv:1602.00008v3, Appendix C,
eq. (C8)): for `N ≥ 2`, every codeword has
`⟨W_μ| n̂² |W_μ⟩ = (S + 1)² · (((N + 1)(d - 1)/2)² + (N + 1)(d² - 1)/12)`. -/
theorem second_powMoment {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : 2 ≤ N) (S : ℕ) (μ : Fin d) :
    (spacedCode hd N S).powMoment μ 2 =
      ((S : ℝ) + 1) ^ 2 *
        ((((N : ℝ) + 1) * ((d : ℝ) - 1) / 2) ^ 2 + ((N : ℝ) + 1) * ((d : ℝ) ^ 2 - 1) / 12) := by
  rw [powMoment_eq_avg hd N S 2 hN μ]
  have h1 := sum_mul_extBinom hd (N + 1)
  have h2 := sum_mul_sub_one_extBinom hd (N + 1)
  have hsq : ∑ p ∈ range ((N + 1) * (d - 1) + 1), (extBinom (N + 1) p d : ℝ) * (p : ℝ) ^ 2 =
      (∑ p ∈ range ((N + 1) * (d - 1) + 1), (p : ℝ) * ((p : ℝ) - 1) * (extBinom (N + 1) p d : ℝ)) +
      (∑ p ∈ range ((N + 1) * (d - 1) + 1), (p : ℝ) * (extBinom (N + 1) p d : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsq, h1, h2]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  push_cast
  field_simp
  ring

/-- **Qudit binomial codes correct photon loss and dephasing** (arXiv:1602.00008v3, eq. (9),
Appendix C): for `L ≤ S` and `L + 2M ≤ N`, the `d`-dimensional binomial code corrects every error
`n̂^r a^ℓ` with `ℓ ≤ L` and `r ≤ M`. -/
theorem corrects_lossDeph {d : ℕ} (hd : 1 ≤ d) (N S L M : ℕ)
    (hLS : L ≤ S) (hN : L + 2 * M ≤ N) :
    QCode.Corrects (code d N S)
      {E | ∃ ℓ r, ℓ ≤ L ∧ r ≤ M ∧ E = lossDephOp (dim d N S) ℓ r} :=
  (spacedCode hd N S).corrects_loss_dephasing_of_powMoment hLS fun k hk μ ν =>
    powMoment_eq hd N S k (by omega) μ ν

/-- **Qudit binomial codes correct photon loss** (arXiv:1602.00008v3, eq. (9), Appendix C): for
`L ≤ min(N, S)`, the `d`-dimensional binomial code corrects `{a^ℓ : ℓ ≤ L}`. -/
theorem corrects_loss {d : ℕ} (hd : 1 ≤ d) (N S L : ℕ) (hLS : L ≤ S) (hLN : L ≤ N) :
    QCode.Corrects (code d N S) {E | ∃ ℓ ≤ L, E = lossOp (dim d N S) ℓ} := by
  refine (corrects_lossDeph hd N S L 0 hLS (by omega)).mono ?_
  rintro E ⟨ℓ, hℓ, rfl⟩
  exact ⟨ℓ, 0, hℓ, le_rfl, by simp [lossDephOp]⟩

/-- The qudit binomial code detects `1 ≤ ℓ ≤ S` photon losses. -/
theorem detects_loss {d : ℕ} (hd : 1 ≤ d) (N S ℓ : ℕ) (h1 : 1 ≤ ℓ) (hS : ℓ ≤ S) :
    lossOp (dim d N S) ℓ ∈ QCode.detectable (code d N S) :=
  (spacedCode hd N S).detects_loss h1 hS

/-- Equal factorial moments `⟨W_μ| (a†)^ℓ a^ℓ |W_μ⟩` for `ℓ ≤ min(N, S)` (eq. (C7)). -/
theorem moment_eq {d : ℕ} (hd : 1 ≤ d) (N S ℓ : ℕ) (hLS : ℓ ≤ S) (hLN : ℓ ≤ N) (μ ν : Fin d) :
    (spacedCode hd N S).moment μ ℓ = (spacedCode hd N S).moment ν ℓ :=
  ((spacedCode hd N S).corrects_loss_iff hLS).1 (corrects_loss hd N S ℓ hLS hLN) ℓ le_rfl μ ν

/-- The second factorial moment `⟨W_μ| (a†)² a² |W_μ⟩ = ⟨n̂²⟩ - ⟨n̂⟩`. -/
theorem second_moment {d : ℕ} (hd : 1 ≤ d) (N S : ℕ) (μ : Fin d) :
    (spacedCode hd N S).moment μ 2 =
      (spacedCode hd N S).powMoment μ 2 - (spacedCode hd N S).powMoment μ 1 := by
  rw [SpacedCode.moment, SpacedCode.powMoment, SpacedCode.powMoment, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hdesc : ((n.descFactorial 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.add_sub_cancel]
      push_cast
      ring
  rw [hdesc]
  ring

/-- The rotation `R(2π/(S+1))` stabilizes every qudit binomial codeword. -/
theorem rotOp_mulVec_word_spacing {d : ℕ} (hd : 1 ≤ d) (N S : ℕ) (μ : Fin d) :
    rotOp (dim d N S) (2 * Real.pi / (S + 1 : ℕ)) *ᵥ word d N S μ = word d N S μ :=
  (spacedCode hd N S).rotOp_mulVec_word_spacing μ

/-- The rotation `R(2π/(d(S+1)))` acts as the qudit logical clock operator `Z`. -/
theorem rotOp_mulVec_word_logical {d : ℕ} (hd : 1 ≤ d) (N S : ℕ) (μ : Fin d) :
    rotOp (dim d N S) (2 * Real.pi / (d * (S + 1) : ℕ)) *ᵥ word d N S μ =
      Complex.exp (((2 * Real.pi / d : ℝ) : ℂ) * ((μ : ℕ) : ℂ) * Complex.I) •
        word d N S μ :=
  (spacedCode hd N S).rotOp_mulVec_word_logical μ

end BinomialQudit

end Fock
