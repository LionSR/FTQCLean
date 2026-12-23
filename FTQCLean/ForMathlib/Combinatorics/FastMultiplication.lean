/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.NoncommRing

/-!
# Fast multiplication: Karatsuba and Strassen

* `Karatsuba.kara_eq`: Karatsuba's recursive algorithm multiplies polynomials correctly. At
  level `k + 1` it splits `p = p₁ X^m + p₀` (`m = 2ᵏ`) and uses the three products `p₀ q₀`,
  `p₁ q₁`, `(p₀ + p₁)(q₀ + q₁)`; `Karatsuba.mults` shows `3ᵏ` base multiplications suffice
  (versus `4ᵏ`), i.e. `n^{log₂ 3}` for `n = 2ᵏ`.
* `Strassen.strassen_eq`: Strassen's recursive algorithm multiplies `2ᵏ × 2ᵏ` matrices over any
  (noncommutative) ring correctly with seven block products per level, hence `7ᵏ = n^{log₂ 7}`
  base multiplications (`Strassen.mults`). The key identity, valid in every ring, is
  `Strassen.seven`.
-/

namespace Karatsuba

open Polynomial

variable {R : Type*} [CommRing R]

/-- Karatsuba's algorithm, recursing `k` levels. -/
noncomputable def kara : ℕ → R[X] → R[X] → R[X]
  | 0, p, q => p * q
  | k + 1, p, q =>
    let m := 2 ^ k
    let p₀ := p %ₘ X ^ m
    let p₁ := p /ₘ X ^ m
    let q₀ := q %ₘ X ^ m
    let q₁ := q /ₘ X ^ m
    let z₀ := kara k p₀ q₀
    let z₂ := kara k p₁ q₁
    let z₁ := kara k (p₀ + p₁) (q₀ + q₁) - z₂ - z₀
    z₂ * X ^ (2 * m) + z₁ * X ^ m + z₀

/-- **Karatsuba's algorithm is correct.** -/
theorem kara_eq : ∀ (k : ℕ) (p q : R[X]), kara k p q = p * q
  | 0, p, q => rfl
  | k + 1, p, q => by
    simp only [kara, kara_eq k]
    have hp := modByMonic_add_div p ((X : R[X]) ^ 2 ^ k)
    have hq := modByMonic_add_div q ((X : R[X]) ^ 2 ^ k)
    set m := 2 ^ k
    conv_rhs => rw [← hp, ← hq]
    rw [two_mul, pow_add]
    ring

/-- Number of base multiplications used by `kara k`. -/
def mults : ℕ → ℕ
  | 0 => 1
  | k + 1 => 3 * mults k

theorem mults_eq (k : ℕ) : mults k = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mults, ih, pow_succ, mul_comm]

end Karatsuba

namespace Strassen

/-- **Strassen's seven-product identity**, valid in every ring: with
`m₁ = (a₁₁ + a₂₂)(b₁₁ + b₂₂)`, `m₂ = (a₂₁ + a₂₂) b₁₁`, `m₃ = a₁₁ (b₁₂ - b₂₂)`,
`m₄ = a₂₂ (b₂₁ - b₁₁)`, `m₅ = (a₁₁ + a₁₂) b₂₂`, `m₆ = (a₂₁ - a₁₁)(b₁₁ + b₁₂)` and
`m₇ = (a₁₂ - a₂₂)(b₂₁ + b₂₂)`, the four entries of the product are recovered additively. -/
theorem seven {R : Type*} [Ring R] (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : R) :
    (a₁₁ + a₂₂) * (b₁₁ + b₂₂) + a₂₂ * (b₂₁ - b₁₁) - (a₁₁ + a₁₂) * b₂₂ +
        (a₁₂ - a₂₂) * (b₂₁ + b₂₂) = a₁₁ * b₁₁ + a₁₂ * b₂₁ ∧
      a₁₁ * (b₁₂ - b₂₂) + (a₁₁ + a₁₂) * b₂₂ = a₁₁ * b₁₂ + a₁₂ * b₂₂ ∧
      (a₂₁ + a₂₂) * b₁₁ + a₂₂ * (b₂₁ - b₁₁) = a₂₁ * b₁₁ + a₂₂ * b₂₁ ∧
      (a₁₁ + a₂₂) * (b₁₁ + b₂₂) - (a₂₁ + a₂₂) * b₁₁ + a₁₁ * (b₁₂ - b₂₂) +
        (a₂₁ - a₁₁) * (b₁₁ + b₁₂) = a₂₁ * b₁₂ + a₂₂ * b₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring

/-- Index type of size `2ᵏ`, built so that level `k + 1` splits into two copies of level `k`. -/
def Idx : ℕ → Type
  | 0 => Unit
  | k + 1 => Idx k ⊕ Idx k

instance instFintypeIdx : (k : ℕ) → Fintype (Idx k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeSum _ _ (instFintypeIdx k) (instFintypeIdx k)

instance instDecEqIdx : (k : ℕ) → DecidableEq (Idx k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => @instDecidableEqSum _ _ (instDecEqIdx k) (instDecEqIdx k)

theorem card_idx (k : ℕ) : Fintype.card (Idx k) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Idx k ⊕ Idx k) = _
    rw [Fintype.card_sum, ih, pow_succ, mul_two]

open Matrix

variable {α : Type*} [Ring α]

/-- Strassen's algorithm on `2ᵏ × 2ᵏ` matrices. -/
def strassen : (k : ℕ) → Matrix (Idx k) (Idx k) α → Matrix (Idx k) (Idx k) α →
    Matrix (Idx k) (Idx k) α
  | 0, A, B => A * B
  | k + 1, A, B =>
    let A' : Matrix (Idx k ⊕ Idx k) (Idx k ⊕ Idx k) α := A
    let B' : Matrix (Idx k ⊕ Idx k) (Idx k ⊕ Idx k) α := B
    let a₁₁ := A'.toBlocks₁₁
    let a₁₂ := A'.toBlocks₁₂
    let a₂₁ := A'.toBlocks₂₁
    let a₂₂ := A'.toBlocks₂₂
    let b₁₁ := B'.toBlocks₁₁
    let b₁₂ := B'.toBlocks₁₂
    let b₂₁ := B'.toBlocks₂₁
    let b₂₂ := B'.toBlocks₂₂
    let m₁ := strassen k (a₁₁ + a₂₂) (b₁₁ + b₂₂)
    let m₂ := strassen k (a₂₁ + a₂₂) b₁₁
    let m₃ := strassen k a₁₁ (b₁₂ - b₂₂)
    let m₄ := strassen k a₂₂ (b₂₁ - b₁₁)
    let m₅ := strassen k (a₁₁ + a₁₂) b₂₂
    let m₆ := strassen k (a₂₁ - a₁₁) (b₁₁ + b₁₂)
    let m₇ := strassen k (a₁₂ - a₂₂) (b₂₁ + b₂₂)
    (fromBlocks (m₁ + m₄ - m₅ + m₇) (m₃ + m₅) (m₂ + m₄) (m₁ - m₂ + m₃ + m₆) :
      Matrix (Idx k ⊕ Idx k) (Idx k ⊕ Idx k) α)

theorem strassen_succ (k : ℕ) (A B : Matrix (Idx k ⊕ Idx k) (Idx k ⊕ Idx k) α) :
    strassen (k + 1) A B =
      fromBlocks
        (strassen k (A.toBlocks₁₁ + A.toBlocks₂₂) (B.toBlocks₁₁ + B.toBlocks₂₂) +
          strassen k A.toBlocks₂₂ (B.toBlocks₂₁ - B.toBlocks₁₁) -
          strassen k (A.toBlocks₁₁ + A.toBlocks₁₂) B.toBlocks₂₂ +
          strassen k (A.toBlocks₁₂ - A.toBlocks₂₂) (B.toBlocks₂₁ + B.toBlocks₂₂))
        (strassen k A.toBlocks₁₁ (B.toBlocks₁₂ - B.toBlocks₂₂) +
          strassen k (A.toBlocks₁₁ + A.toBlocks₁₂) B.toBlocks₂₂)
        (strassen k (A.toBlocks₂₁ + A.toBlocks₂₂) B.toBlocks₁₁ +
          strassen k A.toBlocks₂₂ (B.toBlocks₂₁ - B.toBlocks₁₁))
        (strassen k (A.toBlocks₁₁ + A.toBlocks₂₂) (B.toBlocks₁₁ + B.toBlocks₂₂) -
          strassen k (A.toBlocks₂₁ + A.toBlocks₂₂) B.toBlocks₁₁ +
          strassen k A.toBlocks₁₁ (B.toBlocks₁₂ - B.toBlocks₂₂) +
          strassen k (A.toBlocks₂₁ - A.toBlocks₁₁) (B.toBlocks₁₁ + B.toBlocks₁₂)) := rfl

/-- **Strassen's algorithm is correct.** -/
theorem strassen_eq : ∀ (k : ℕ) (A B : Matrix (Idx k) (Idx k) α), strassen k A B = A * B
  | 0, A, B => rfl
  | k + 1, A, B => by
    let A' : Matrix (Idx k ⊕ Idx k) (Idx k ⊕ Idx k) α := A
    let B' : Matrix (Idx k ⊕ Idx k) (Idx k ⊕ Idx k) α := B
    change strassen (k + 1) A' B' = A' * B'
    rw [strassen_succ]
    simp only [strassen_eq k]
    obtain ⟨h1, h2, h3, h4⟩ := seven A'.toBlocks₁₁ A'.toBlocks₁₂ A'.toBlocks₂₁ A'.toBlocks₂₂
      B'.toBlocks₁₁ B'.toBlocks₁₂ B'.toBlocks₂₁ B'.toBlocks₂₂
    rw [h1, h2, h3, h4]
    conv_rhs => rw [← fromBlocks_toBlocks A', ← fromBlocks_toBlocks B', fromBlocks_multiply]

/-- Number of base multiplications used by `strassen k`. -/
def mults : ℕ → ℕ
  | 0 => 1
  | k + 1 => 7 * mults k

theorem mults_eq (k : ℕ) : mults k = 7 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mults, ih, pow_succ, mul_comm]

end Strassen
