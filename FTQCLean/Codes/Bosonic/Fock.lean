/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A truncated Fock space, photon loss, and a binomial identity

The state space of one bosonic mode with at most `D - 1` photons is `Fin D → ℂ`, with the Fock
basis `|0⟩, …, |D - 1⟩`. The annihilation operator `a |n⟩ = √n |n - 1⟩` maps this space to
itself, and so do its powers: loss of `ℓ` photons, `a^ℓ |n⟩ = √(n (n-1) ⋯ (n-ℓ+1)) |n - ℓ⟩`.
Photon loss is the dominant error of bosonic codes; the Kraus operators of the amplitude-damping
channel are `a^ℓ` times a function of the number operator (Michael, Silveri, Brierley, Albert,
Salmilehto, Jiang, Girvin, *New class of quantum error-correcting codes for a bosonic mode*,
arXiv:1602.00008v3, §III, eq. (15)).

We also prove the identity behind the binomial codes: for a polynomial `f` of degree at most `N`,
`∑_{p even} C(N+1, p) f(p) = ∑_{p odd} C(N+1, p) f(p)` (arXiv:1602.00008v3, Appendix B), in the
general form `Fock.sum_even_choose_eval_eq_sum_odd` and in the special case
`f(p) = (p (S+1))(p (S+1) - 1) ⋯ (p (S+1) - ℓ + 1)` with `ℓ ≤ N`.

The number operator `n̂ |n⟩ = n |n⟩` generates dephasing, the other error of bosonic codes
(arXiv:1602.00008v3, §I).

## Main definitions

* `Fock.lossOp D ℓ`: the matrix of `a^ℓ` on the truncated Fock space.
* `Fock.annihilation D`: the annihilation operator `a`.
* `Fock.gainOp D g`, `Fock.creation D`: the matrices of `(a†)^g` and `a†`, the adjoints of
  `a^g` and `a`.
* `Fock.numOp D`: the number operator `n̂`.

## Main statements

* `Fock.annihilation_pow`: `a^ℓ = lossOp D ℓ`.
* `Fock.lossOp_mulVec_apply`: `(a^ℓ ψ) m = √(desc(m + ℓ, ℓ)) ψ (m + ℓ)`.
* `Fock.gainOp_mulVec_apply`: `((a†)^g ψ) m = √(desc(m, g)) ψ (m - g)`.
* `Fock.sum_even_choose_eval_eq_sum_odd`: the parity identity for polynomials of degree `≤ N`.
* `Fock.sum_even_choose_descFactorial_eq_sum_odd`: its case for descending factorials.
-/

open Finset Matrix

namespace Fock

/-! ## The binomial identity -/

/-- The `(N+1)`-st forward difference of a real polynomial of degree at most `N` vanishes:
`∑_p (-1)^p C(N+1, p) P(p) = 0`. -/
theorem sum_neg_one_pow_choose_eval (N : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ N) :
    ∑ p ∈ range (N + 2), (-1 : ℝ) ^ p * ((N + 1).choose p : ℝ) * P.eval (p : ℝ) = 0 := by
  have hzero := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (show P.natDegree < N + 1 by omega)) 0
  rw [fwdDiff_iter_eq_sum_shift] at hzero
  simp only [zero_add, nsmul_eq_mul, mul_one, Pi.zero_apply, zsmul_eq_mul] at hzero
  -- `(-1)^(N+1-p) = (-1)^(N+1) (-1)^p` on the range
  have hsum : ∑ p ∈ range (N + 2), (-1 : ℝ) ^ p * ((N + 1).choose p : ℝ) * P.eval (p : ℝ) =
      (-1 : ℝ) ^ (N + 1) * ∑ p ∈ range (N + 1 + 1),
        (((-1 : ℤ) ^ (N + 1 - p) * ((N + 1).choose p : ℤ) : ℤ) : ℝ) * P.eval (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p ≤ N + 1 := by rw [Finset.mem_range] at hp; omega
    push_cast
    have : (-1 : ℝ) ^ (N + 1) * (-1) ^ (N + 1 - p) = (-1) ^ p := by
      rw [← pow_add]
      have : N + 1 + (N + 1 - p) = p + 2 * (N + 1 - p) := by omega
      rw [this, pow_add, pow_mul]
      simp
    calc (-1 : ℝ) ^ p * ((N + 1).choose p : ℝ) * P.eval (p : ℝ)
        = ((-1 : ℝ) ^ (N + 1) * (-1) ^ (N + 1 - p)) * ((N + 1).choose p : ℝ) *
            P.eval (p : ℝ) := by rw [this]
      _ = _ := by ring
  rw [hsum, hzero, mul_zero]

/-- **Parity identity.** For a real polynomial `P` of degree at most `N`, the sums of
`C(N+1, p) P(p)` over even and over odd `p` agree. -/
theorem sum_even_choose_eval_eq_sum_odd (N : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ N) :
    ∑ p ∈ range (N + 2), (if p % 2 = 0 then ((N + 1).choose p : ℝ) * P.eval (p : ℝ) else 0) =
    ∑ p ∈ range (N + 2), (if p % 2 = 1 then ((N + 1).choose p : ℝ) * P.eval (p : ℝ) else 0) := by
  have h := sum_neg_one_pow_choose_eval N P hdeg
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun p _ => ?_).trans h
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · rw [ite_eq_left hp, ite_eq_right (by omega), sub_zero,
      Even.neg_one_pow (Nat.even_iff.2 hp), one_mul]
  · rw [ite_eq_right (by omega), ite_eq_left hp, zero_sub, Odd.neg_one_pow (Nat.odd_iff.2 hp)]
    ring

/-- The polynomial `p ↦ desc(p (S+1), ℓ)`, of degree `ℓ`. -/
theorem natDegree_descPochhammer_comp_le (S ℓ : ℕ) :
    ((descPochhammer ℝ ℓ).comp (Polynomial.C ((S : ℝ) + 1) * Polynomial.X)).natDegree ≤ ℓ := by
  have h1 := Polynomial.natDegree_comp_le (p := descPochhammer ℝ ℓ)
    (q := Polynomial.C ((S : ℝ) + 1) * Polynomial.X)
  have h2 : (Polynomial.C ((S : ℝ) + 1) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  rw [descPochhammer_natDegree ℝ ℓ] at h1
  exact h1.trans (by simpa using Nat.mul_le_mul_left ℓ h2)

theorem eval_descPochhammer_comp (S ℓ p : ℕ) :
    ((descPochhammer ℝ ℓ).comp (Polynomial.C ((S : ℝ) + 1) * Polynomial.X)).eval (p : ℝ) =
      ((p * (S + 1)).descFactorial ℓ : ℝ) := by
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [← descPochhammer_eval_eq_descFactorial ℝ]
  push_cast
  ring_nf

/-- For `ℓ ≤ N`, the alternating sum `∑_p (-1)^p C(N+1, p) desc(p (S+1), ℓ)` vanishes: an
`(N+1)`-st forward difference of a polynomial of degree `ℓ`. -/
theorem sum_neg_one_pow_choose_descFactorial (N S ℓ : ℕ) (hℓ : ℓ ≤ N) :
    ∑ p ∈ range (N + 2), (-1 : ℝ) ^ p * ((N + 1).choose p : ℝ) *
      ((p * (S + 1)).descFactorial ℓ : ℝ) = 0 := by
  simpa only [eval_descPochhammer_comp] using
    sum_neg_one_pow_choose_eval N _ ((natDegree_descPochhammer_comp_le S ℓ).trans hℓ)

/-- **Binomial identity.** For `ℓ ≤ N`, the sums of `C(N+1, p) desc(p (S+1), ℓ)` over even and
over odd `p` agree (arXiv:1602.00008v3, Appendix B). -/
theorem sum_even_choose_descFactorial_eq_sum_odd (N S ℓ : ℕ) (hℓ : ℓ ≤ N) :
    ∑ p ∈ range (N + 2), (if p % 2 = 0 then ((N + 1).choose p : ℝ) *
      ((p * (S + 1)).descFactorial ℓ : ℝ) else 0) =
    ∑ p ∈ range (N + 2), (if p % 2 = 1 then ((N + 1).choose p : ℝ) *
      ((p * (S + 1)).descFactorial ℓ : ℝ) else 0) := by
  have h := sum_neg_one_pow_choose_descFactorial N S ℓ hℓ
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun p _ => ?_).trans h
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · rw [ite_eq_left hp, ite_eq_right (by omega), sub_zero,
      Even.neg_one_pow (Nat.even_iff.2 hp), one_mul]
  · rw [ite_eq_right (by omega), ite_eq_left hp, zero_sub, Odd.neg_one_pow (Nat.odd_iff.2 hp)]
    ring

/-! ## Photon loss on the truncated Fock space -/

/-- The matrix of `a^ℓ` on the Fock space with at most `D - 1` photons:
`a^ℓ |n⟩ = √(n (n-1) ⋯ (n-ℓ+1)) |n - ℓ⟩`. -/
noncomputable def lossOp (D ℓ : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  fun m n => if (m : ℕ) + ℓ = n then ((Real.sqrt ((n : ℕ).descFactorial ℓ) : ℝ) : ℂ) else 0

/-- The annihilation operator `a |n⟩ = √n |n - 1⟩`. -/
noncomputable def annihilation (D : ℕ) : Matrix (Fin D) (Fin D) ℂ := lossOp D 1

theorem lossOp_zero (D : ℕ) : lossOp D 0 = 1 := by
  ext m n
  simp only [lossOp, add_zero, Nat.descFactorial_zero, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, Matrix.one_apply, Fin.val_inj]

theorem lossOp_succ (D ℓ : ℕ) : lossOp D (ℓ + 1) = lossOp D ℓ * annihilation D := by
  ext m n
  rw [Matrix.mul_apply]
  by_cases h : (m : ℕ) + (ℓ + 1) = n
  · -- the only term is `k = n - 1`
    have hk : (n : ℕ) - 1 < D := by omega
    obtain ⟨k, hkn⟩ : ∃ k, (n : ℕ) = k + 1 := ⟨(n : ℕ) - 1, by omega⟩
    have hnat : (n : ℕ).descFactorial (ℓ + 1) = ((n : ℕ) - 1).descFactorial ℓ *
        (n : ℕ).descFactorial 1 := by
      rw [hkn, Nat.succ_descFactorial_succ, Nat.descFactorial_one, Nat.add_sub_cancel, mul_comm]
    have hreal : (((n : ℕ).descFactorial (ℓ + 1) : ℕ) : ℝ) =
        (((n : ℕ) - 1).descFactorial ℓ : ℝ) * ((n : ℕ).descFactorial 1 : ℝ) := by
      exact_mod_cast hnat
    rw [Finset.sum_eq_single ⟨(n : ℕ) - 1, hk⟩]
    · simp only [lossOp, annihilation]
      rw [ite_eq_left h, ite_eq_left (show (m : ℕ) + ℓ = (n : ℕ) - 1 by omega),
        ite_eq_left (show (n : ℕ) - 1 + 1 = n by omega), hreal,
        Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
    · intro k' _ hkne
      simp only [lossOp, annihilation]
      rw [ite_eq_right, zero_mul]
      intro h1
      exact hkne (Fin.ext (by simp only; omega))
    · simp
  · rw [show lossOp D (ℓ + 1) m n = 0 from ite_eq_right h]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    simp only [lossOp, annihilation]
    by_cases h1 : (m : ℕ) + ℓ = k
    · rw [ite_eq_right (show ¬ ((k : ℕ) + 1 = n) by omega), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- `a^ℓ` is the loss of `ℓ` photons. -/
theorem annihilation_pow (D ℓ : ℕ) : annihilation D ^ ℓ = lossOp D ℓ := by
  induction ℓ with
  | zero => rw [pow_zero, lossOp_zero]
  | succ ℓ ih => rw [pow_succ, ih, lossOp_succ]

/-- The action of `a^ℓ` on a state given by a function on photon numbers that vanishes above
`D - 1`: `(a^ℓ ψ) m = √(desc(m + ℓ, ℓ)) ψ (m + ℓ)`. -/
theorem lossOp_mulVec_apply (D ℓ : ℕ) (f : ℕ → ℂ) (hf : ∀ n, D ≤ n → f n = 0) (m : Fin D) :
    (lossOp D ℓ *ᵥ fun n => f n) m =
      ((Real.sqrt (((m : ℕ) + ℓ).descFactorial ℓ) : ℝ) : ℂ) * f ((m : ℕ) + ℓ) := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hm : (m : ℕ) + ℓ < D
  · rw [Finset.sum_eq_single ⟨(m : ℕ) + ℓ, hm⟩]
    · simp [lossOp]
    · intro k _ hk
      simp only [lossOp]
      rw [ite_eq_right, zero_mul]
      intro h; exact hk (Fin.ext h.symm)
    · simp
  · rw [hf _ (by omega), mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [lossOp]
    rw [ite_eq_right, zero_mul]
    intro h; have := k.isLt; omega

/-! ## Photon gain -/

/-- The matrix of `(a†)^g`, the adjoint of `a^g`, on the truncated Fock space: it maps `|n⟩` to
`√((n+1) ⋯ (n+g)) |n + g⟩` when `n + g < D` and to `0` otherwise. -/
noncomputable def gainOp (D g : ℕ) : Matrix (Fin D) (Fin D) ℂ := (lossOp D g)ᴴ

/-- The creation operator `a†` on the truncated Fock space. -/
noncomputable def creation (D : ℕ) : Matrix (Fin D) (Fin D) ℂ := (annihilation D)ᴴ

theorem creation_pow (D g : ℕ) : creation D ^ g = gainOp D g := by
  rw [creation, gainOp, ← annihilation_pow, Matrix.conjTranspose_pow]

theorem gainOp_zero (D : ℕ) : gainOp D 0 = 1 := by
  rw [gainOp, lossOp_zero, Matrix.conjTranspose_one]

theorem gainOp_apply (D g : ℕ) (m n : Fin D) :
    gainOp D g m n =
      if (n : ℕ) + g = m then ((Real.sqrt ((m : ℕ).descFactorial g) : ℝ) : ℂ) else 0 := by
  rw [gainOp, Matrix.conjTranspose_apply, lossOp]
  split_ifs <;> simp [Complex.conj_ofReal]

/-- The action of `(a†)^g`: `((a†)^g ψ) m = √(desc(m, g)) ψ (m - g)`, which is `0` for `m < g`. -/
theorem gainOp_mulVec_apply (D g : ℕ) (f : ℕ → ℂ) (m : Fin D) :
    (gainOp D g *ᵥ fun n => f n) m =
      ((Real.sqrt ((m : ℕ).descFactorial g) : ℝ) : ℂ) * f ((m : ℕ) - g) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [gainOp_apply]
  by_cases hm : g ≤ (m : ℕ)
  · rw [Finset.sum_eq_single ⟨(m : ℕ) - g, by omega⟩]
    · rw [ite_eq_left (by simp; omega)]
    · intro k _ hk
      rw [ite_eq_right, zero_mul]
      intro h; exact hk (Fin.ext (by simp; omega))
    · simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]
    simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right, zero_mul]
    intro h; omega

/-! ## Dephasing -/

/-- The number operator `n̂ |n⟩ = n |n⟩` on the truncated Fock space. -/
noncomputable def numOp (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.diagonal fun m => ((m : ℕ) : ℂ)

theorem numOp_pow (D d : ℕ) :
    numOp D ^ d = Matrix.diagonal fun m : Fin D => ((m : ℕ) : ℂ) ^ d := by
  rw [numOp, Matrix.diagonal_pow]
  rfl

/-- `(n̂^d A ψ) m = m^d (A ψ) m`. -/
theorem numOp_pow_mul_mulVec_apply (D d : ℕ) (A : Matrix (Fin D) (Fin D) ℂ) (v : Fin D → ℂ)
    (m : Fin D) : ((numOp D ^ d * A) *ᵥ v) m = ((m : ℕ) : ℂ) ^ d * (A *ᵥ v) m := by
  rw [← Matrix.mulVec_mulVec, numOp_pow, Matrix.mulVec_diagonal]

end Fock
