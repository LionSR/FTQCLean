/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.SumcheckPolynomial
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Arithmetization of CNF formulas and an interactive proof for #SAT

A CNF formula `φ` over variables `Fin n` is turned into a polynomial `P_φ` that agrees with
`φ` on Boolean inputs (Lund–Fortnow–Karloff–Nisan):
* literal `x_i ↦ X_i`, literal `¬x_i ↦ 1 - X_i`;
* clause `ℓ₁ ∨ ⋯ ∨ ℓ_k ↦ 1 - ∏ (1 - ℓ_j)`;
* formula `C₁ ∧ ⋯ ∧ C_m ↦ ∏ C_j`.

Each individual degree of `P_φ` is at most the total number `L` of literals.  Summing over the
Boolean cube gives the number of satisfying assignments.

## Main results

* `eval_cnfPoly`: `P_φ(x) = [φ(x)]` on Boolean points.
* `sum_cnfPoly`: `∑_{x ∈ {0,1}^n} P_φ(x) = #SAT(φ)`.
* `degreeOf_cnfPoly_le`: individual degrees are at most `L`.
* `sharpSAT_sound`: a prover claiming a wrong count is caught except on at most
  `n · L · |F|^{n-1}` of the `|F|^n` challenge sequences (probability `≤ nL/|F|`).
* `sharpSAT_complete`: the honest prover always convinces the verifier.
-/

open Finset

namespace Sumcheck

variable {n : ℕ}

/-- A literal: a variable and a polarity (`true` = positive). -/
abbrev Lit (n : ℕ) := Fin n × Bool

/-- Truth value of a literal. -/
def litVal (x : Fin n → Bool) (ℓ : Lit n) : Bool := x ℓ.1 == ℓ.2

/-- Truth value of a clause (a disjunction). -/
def clauseVal (x : Fin n → Bool) (C : List (Lit n)) : Bool := C.any (litVal x)

/-- Truth value of a CNF formula (a conjunction of clauses). -/
def cnfVal (x : Fin n → Bool) (φ : List (List (Lit n))) : Bool := φ.all (clauseVal x)

/-- The number of satisfying assignments. -/
def numSat (φ : List (List (Lit n))) : ℕ :=
  (univ.filter fun x : Fin n → Bool => cnfVal x φ = true).card

/-- Total number of literal occurrences. -/
def size (φ : List (List (Lit n))) : ℕ := (φ.map List.length).sum

variable {F : Type*} [Field F]

/-- Arithmetized literal. -/
noncomputable def litPoly (ℓ : Lit n) : MvPolynomial (Fin n) F :=
  if ℓ.2 then MvPolynomial.X ℓ.1 else 1 - MvPolynomial.X ℓ.1

/-- `∏ (1 - ℓ_j)`: vanishes exactly when the clause is satisfied. -/
noncomputable def clauseMiss (C : List (Lit n)) : MvPolynomial (Fin n) F :=
  (C.map fun ℓ => 1 - litPoly ℓ).prod

/-- Arithmetized clause. -/
noncomputable def clausePoly (C : List (Lit n)) : MvPolynomial (Fin n) F := 1 - clauseMiss C

/-- Arithmetized CNF formula. -/
noncomputable def cnfPoly (φ : List (List (Lit n))) : MvPolynomial (Fin n) F :=
  (φ.map clausePoly).prod

/-- The Boolean point `x ∈ {0,1}^n ⊆ F^n`. -/
def pt (x : Fin n → Bool) : Fin n → F := fun i => if x i then 1 else 0

theorem eval_litPoly (x : Fin n → Bool) (ℓ : Lit n) :
    MvPolynomial.eval (pt x) (litPoly (F := F) ℓ) = if litVal x ℓ then 1 else 0 := by
  obtain ⟨i, b⟩ := ℓ
  cases b <;> cases hx : x i <;> simp [litPoly, litVal, pt, hx]

theorem eval_clauseMiss (x : Fin n → Bool) (C : List (Lit n)) :
    MvPolynomial.eval (pt x) (clauseMiss (F := F) C) = if clauseVal x C then 0 else 1 := by
  induction C with
  | nil => simp [clauseMiss, clauseVal]
  | cons ℓ C ih =>
    have h : clauseMiss (F := F) (ℓ :: C) = (1 - litPoly ℓ) * clauseMiss C := by
      simp [clauseMiss]
    rw [h, map_mul, ih, map_sub, map_one, eval_litPoly]
    simp only [clauseVal, List.any_cons] at ih ⊢
    by_cases h1 : litVal x ℓ = true <;> by_cases h2 : C.any (litVal x) = true <;> simp [h1, h2]

theorem eval_clausePoly (x : Fin n → Bool) (C : List (Lit n)) :
    MvPolynomial.eval (pt x) (clausePoly (F := F) C) = if clauseVal x C then 1 else 0 := by
  rw [clausePoly, map_sub, map_one, eval_clauseMiss]
  cases clauseVal x C <;> simp

/-- **Arithmetization is exact on Boolean points.** -/
theorem eval_cnfPoly (x : Fin n → Bool) (φ : List (List (Lit n))) :
    MvPolynomial.eval (pt x) (cnfPoly (F := F) φ) = if cnfVal x φ then 1 else 0 := by
  induction φ with
  | nil => simp [cnfPoly, cnfVal]
  | cons C φ ih =>
    have h : cnfPoly (F := F) (C :: φ) = clausePoly C * cnfPoly φ := by simp [cnfPoly]
    rw [h, map_mul, ih, eval_clausePoly]
    simp only [cnfVal, List.all_cons]
    by_cases h1 : clauseVal x C = true <;> by_cases h2 : φ.all (clauseVal x) = true <;>
      simp [h1, h2]

/-- **Counting by summation.**  `∑_{x ∈ {0,1}^n} P_φ(x) = #SAT(φ)`. -/
theorem sum_cnfPoly (φ : List (List (Lit n))) :
    ∑ x : Fin n → Bool, MvPolynomial.eval (pt x) (cnfPoly (F := F) φ) = (numSat φ : F) := by
  simp only [eval_cnfPoly, numSat]
  rw [sum_boole]

theorem degreeOf_litPoly_le (ℓ : Lit n) (i : Fin n) :
    (litPoly (F := F) ℓ).degreeOf i ≤ 1 := by
  classical
  have hX : (MvPolynomial.X (R := F) ℓ.1).degreeOf i ≤ 1 := by
    rw [MvPolynomial.degreeOf_X]; split_ifs <;> omega
  unfold litPoly
  split_ifs
  · exact hX
  · refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ hX)
    rw [MvPolynomial.degreeOf_one]; omega

theorem degreeOf_listProd_le (i : Fin n) (l : List (MvPolynomial (Fin n) F)) :
    l.prod.degreeOf i ≤ (l.map (MvPolynomial.degreeOf i)).sum := by
  induction l with
  | nil => simp [MvPolynomial.degreeOf_one]
  | cons p l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega)

theorem degreeOf_clausePoly_le (C : List (Lit n)) (i : Fin n) :
    (clausePoly (F := F) C).degreeOf i ≤ C.length := by
  unfold clausePoly clauseMiss
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le (by simp [MvPolynomial.degreeOf_one])
    ((degreeOf_listProd_le _ _).trans ?_))
  induction C with
  | nil => simp
  | cons ℓ C ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : (1 - litPoly (F := F) ℓ).degreeOf i ≤ 1 :=
      (MvPolynomial.degreeOf_sub_le _ _ _).trans
        (max_le (by simp [MvPolynomial.degreeOf_one]) (degreeOf_litPoly_le ℓ i))
    omega

/-- Individual degrees of `P_φ` are bounded by the formula size. -/
theorem degreeOf_cnfPoly_le (φ : List (List (Lit n))) (i : Fin n) :
    (cnfPoly (F := F) φ).degreeOf i ≤ size φ := by
  unfold cnfPoly size
  refine (degreeOf_listProd_le _ _).trans ?_
  induction φ with
  | nil => simp
  | cons C φ ih =>
    simp only [List.map_cons, List.sum_cons]
    have := degreeOf_clausePoly_le (F := F) C i
    omega

/-- **Soundness of the #SAT protocol.**  If the prover claims a value `c` different from the
true number of satisfying assignments (in `F`), then for every prover strategy at most
`n · L · |F|^{n-1}` of the `|F|^n` challenge sequences are accepted, `L = size φ`. -/
theorem sharpSAT_sound [Fintype F] (φ : List (List (Lit n))) (P : List F → Polynomial F)
    {c : F} (hc : c ≠ (numSat φ : F)) :
    count P (fun l => V n (cnfPoly φ) l.reverse) (size φ) n [] c * Fintype.card F ≤
      n * size φ * Fintype.card F ^ n := by
  refine sound_poly (cnfPoly φ) (degreeOf_cnfPoly_le φ) P ?_
  rw [← sum_cnfPoly (F := F) φ] at hc
  exact hc

/-- **Completeness of the #SAT protocol.** -/
theorem sharpSAT_complete (φ : List (List (Lit n))) (rs : List F) (hrs : rs.length = n) :
    Acc (fun l => R n (cnfPoly φ) l.reverse) (fun l => V n (cnfPoly φ) l.reverse) (size φ) []
      (numSat φ : F) rs := by
  rw [← sum_cnfPoly (F := F) φ]
  exact complete_poly (cnfPoly φ) (degreeOf_cnfPoly_le φ) rs hrs

end Sumcheck
