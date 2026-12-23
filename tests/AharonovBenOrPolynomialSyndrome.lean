import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialSyndromeCircuit

open scoped Matrix
open Matrix FTQCLean.AharonovBenOr

namespace AharonovBenOrPolynomialSyndromeTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev Word := Fin 2 → ZMod 5

private def word (a b : ZMod 5) : Word := fun i => if i = 0 then a else b

private def diagonalCode : AddSubgroup Word where
  carrier := {x | x 0 = x 1}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a 0 = a 1 at ha
    change b 0 = b 1 at hb
    change a 0 + b 0 = a 1 + b 1
    rw [ha, hb]
  neg_mem' {a} ha := by
    change a 0 = a 1 at ha
    change -a 0 = -a 1
    rw [ha]

/- Two simultaneous SUMs, including modular wraparound on the second
coordinate. This uses the evaluated QICLean operator. -/
example :
    (syndromeSumCircuit (I := Fin 2) 5).op
      ((syndromeWordBasis 5).symm (word 1 2, word 4 1))
      ((syndromeWordBasis 5).symm (word 1 2, word 3 4)) = 1 := by
  rw [syndromeSumCircuit_op, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [FTQCLean.ReversibleArithmetic.forwardMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    Equiv.symm_apply_eq, FTQCLean.ReversibleArithmetic.controlledAdd_apply, id_eq]
  have h : word 4 1 = word 3 4 + word 1 2 := by decide
  simp [h]

private def dataWord : Bool × Word → Word := Prod.snd

private def leftIndex : Bool × Word := (false, word 0 1)
private def rightIndex : Bool × Word := (true, word 2 3)

private noncomputable def crossTerm : Matrix (Bool × Word) (Bool × Word) ℂ :=
  Matrix.single leftIndex rightIndex 1

/- The two basis pairs disagree on both reference and data. Their
off-diagonal matrix unit survives a consistent record. -/
example :
    (syndromeBranch dataWord diagonalCode (word 1 2) * crossTerm *
      (syndromeBranch dataWord diagonalCode (word 1 2))ᴴ) leftIndex rightIndex =
      (Nat.card diagonalCode : ℂ)⁻¹ := by
  rw [syndromeBranch_conjugation_apply]
  have h : word 1 2 - dataWord leftIndex ∈ diagonalCode ∧
      word 1 2 - dataWord rightIndex ∈ diagonalCode := by
    change (1 - 0 : ZMod 5) = 2 - 1 ∧ (1 - 2 : ZMod 5) = 2 - 3
    decide
  rw [ite_eq_left h]
  simp [crossTerm]

/- A report outside the shifted coset has a zero branch, even on the
joint reference/data cross term. -/
example :
    (syndromeBranch dataWord diagonalCode (word 1 1) * crossTerm *
      (syndromeBranch dataWord diagonalCode (word 1 1))ᴴ) leftIndex rightIndex = 0 := by
  rw [syndromeBranch_conjugation_apply]
  have h : ¬ (word 1 1 - dataWord leftIndex ∈ diagonalCode ∧
      word 1 1 - dataWord rightIndex ∈ diagonalCode) := by
    change ¬ ((1 - 0 : ZMod 5) = 1 - 1 ∧ (1 - 2 : ZMod 5) = 1 - 3)
    decide
  exact ite_eq_right h

end AharonovBenOrPolynomialSyndromeTests
