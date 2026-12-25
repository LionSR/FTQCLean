import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.FourierSyndrome
import Mathlib.Tactic.FinCases

open scoped Matrix
open Matrix FTQCLean.AharonovBenOr

namespace AharonovBenOrFourierSyndromeTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev Word := Fin 2 → ZMod 5
private abbrev Joint := Bool × Word

private def word (x y : ZMod 5) : Word := fun i => if i = 0 then x else y
private def weight : Fin 2 → (ZMod 5)ˣ := fun i =>
  if i = 0 then Units.mk0 2 (by decide) else Units.mk0 3 (by decide)

/- Positive Fourier exponents give the inverse-weighted negative shift,
with different multipliers on the two coordinates. -/
example : weightedFourierPhaseShift 5 weight (word 1 1) = word 2 3 := by
  funext i
  fin_cases i
  · change (-1 : ZMod 5) / 2 = 2
    apply (div_eq_iff (by decide)).mpr
    decide
  · change (-1 : ZMod 5) / 3 = 3
    apply (div_eq_iff (by decide)).mpr
    decide

private def diagonalCode : AddSubgroup Word where
  carrier := {x | x 0 = x 1}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change x 0 = x 1 at hx
    change y 0 = y 1 at hy
    change x 0 + y 0 = x 1 + y 1
    rw [hx, hy]
  neg_mem' {x} hx := by
    change x 0 = x 1 at hx
    change -x 0 = -x 1
    rw [hx]

private def leftIndex : Joint := (false, word 0 1)
private def rightIndex : Joint := (true, word 2 3)

private noncomputable def rotatedCrossTerm : Matrix Joint Joint ℂ :=
  Matrix.single leftIndex rightIndex 1

private noncomputable def U : Matrix Joint Joint ℂ :=
  referenceWeightedFourier weight

private noncomputable def inputCrossTerm : Matrix Joint Joint ℂ :=
  Uᴴ * rotatedCrossTerm * U

private theorem returns_rotatedCrossTerm :
    U * inputCrossTerm * Uᴴ = rotatedCrossTerm := by
  have hU : U * Uᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (referenceWeightedFourier_unitary weight)
  calc
    _ = (U * Uᴴ) * rotatedCrossTerm * (U * Uᴴ) := by
      simp only [inputCrossTerm, Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]

private theorem shifted_support (a b : Joint) (h : (U * inputCrossTerm * Uᴴ) a b ≠ 0) :
    a.2 - word 0 1 ∈ diagonalCode ∧ b.2 - word 0 1 ∈ diagonalCode := by
  rw [returns_rotatedCrossTerm] at h
  have ha : a = leftIndex := by
    by_contra hn
    exact h (by simp [rotatedCrossTerm, Matrix.single, Ne.symm hn])
  have hb : b = rightIndex := by
    by_contra hn
    exact h (by simp [rotatedCrossTerm, Matrix.single, Ne.symm hn])
  subst a
  subst b
  change (0 - 0 : ZMod 5) = 1 - 1 ∧ (2 - 0 : ZMod 5) = 3 - 1
  decide

/- A branch preserves joint coherence through the forward and inverse
Fourier layers, with the inherited unnormalized weight. -/
example :
    fourierSyndromeBranch weight diagonalCode (word 1 2) * inputCrossTerm *
      (fourierSyndromeBranch weight diagonalCode (word 1 2))ᴴ =
        (Nat.card diagonalCode : ℂ)⁻¹ • inputCrossTerm := by
  rw [fourierSyndromeBranch_on_coset weight diagonalCode (word 0 1) _ _ shifted_support]
  have h : word 1 2 - word 0 1 ∈ diagonalCode := by
    change (1 - 0 : ZMod 5) = 2 - 1
    decide
  exact ite_eq_left h

example :
    fourierSyndromeBranch weight diagonalCode (word 1 1) * inputCrossTerm *
      (fourierSyndromeBranch weight diagonalCode (word 1 1))ᴴ = 0 := by
  rw [fourierSyndromeBranch_on_coset weight diagonalCode (word 0 1) _ _ shifted_support]
  have h : word 1 1 - word 0 1 ∉ diagonalCode := by
    change (1 - 0 : ZMod 5) ≠ 1 - 1
    decide
  exact ite_eq_right h

end AharonovBenOrFourierSyndromeTests
