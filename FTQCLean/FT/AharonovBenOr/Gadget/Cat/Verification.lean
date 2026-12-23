/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.FourierSyndromeCat

/-!
# Constant-word verification before the syndrome Fourier

The accepted operation is the diagonal equality projector. A coherent
difference record realizes this projector at its zero record without
revealing the common word coordinate. This is a specification at the
verification cut, not the paper's noisy comparator circuit.
-/

open Matrix BigOperators
open QuditPauli
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr

variable {I : Type} [Fintype I] (p : ℕ) [Fact p.Prime]

/-- Words on which every pair of legs agrees. -/
def CatConstant (x : I → ZMod p) : Prop :=
  ∀ i j, x i = x j

omit [Fintype I] in
theorem catConstant_shiftLine (u : I → ZMod p) (a : ZMod p) :
    CatConstant p (catShiftLine p u a) ↔ CatConstant p u := by
  constructor
  · intro h i j
    exact add_left_cancel (h i j)
  · intro h i j
    exact congrArg (a + ·) (h i j)

/-- Comparison tape against a distinguished leg. The tape depends only
on differences, not on the common coordinate of the input word. -/
def catCompareWord (j : I) (x : I → ZMod p) : I → ZMod p :=
  fun i => x i - x j

omit [Fintype I] in
theorem catCompareWord_eq_zero_iff (j : I) (x : I → ZMod p) :
    catCompareWord p j x = 0 ↔ CatConstant p x := by
  constructor
  · intro h i k
    have h' (l : I) : x l = x j := sub_eq_zero.mp (congrFun h l)
    exact (h' i).trans (h' k).symm
  · intro h
    funext i
    exact sub_eq_zero.mpr (h i j)

/-- The reversible equality-record operation, including the old scratch
word. Specializing that word to zero gives the fresh tape implementation. -/
def catComparePerm (j : I) :
    ((I → ZMod p) × (I → ZMod p)) ≃ ((I → ZMod p) × (I → ZMod p)) where
  toFun x := (x.1, x.2 + catCompareWord p j x.1)
  invFun x := (x.1, x.2 - catCompareWord p j x.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

/-- The selected tape slice of coherent comparison on an arbitrary cat
vector. Taking a slice for analysis does not measure the word itself. -/
noncomputable def catCompareLeaf [DecidableEq I] (j : I)
    (r : I → ZMod p) (ψ : (I → ZMod p) → ℂ) : (I → ZMod p) → ℂ :=
  fun x => ((forwardMatrix (catComparePerm p j)) *ᵥ
    (fun z => if z.2 = 0 then ψ z.1 else 0)) (x, r)

theorem catCompareLeaf_apply [DecidableEq I] (j : I)
    (r : I → ZMod p) (ψ : (I → ZMod p) → ℂ) (x : I → ZMod p) :
    catCompareLeaf p j r ψ x = if r = catCompareWord p j x then ψ x else 0 := by
  rw [catCompareLeaf, forwardMatrix_mulVec]
  change (if r - catCompareWord p j x = 0 then ψ x else 0) = _
  simp only [sub_eq_zero]


omit [Fintype I] in
theorem catCompareWord_shiftLine (j : I) (u : I → ZMod p) (a : ZMod p) :
    catCompareWord p j (catShiftLine p u a) = catCompareWord p j u := by
  funext i
  change (a + u i) - (a + u j) = u i - u j
  abel

/-- Each translated constant line has only one coherent equality tape.
This also gives the nonzero (rejected) tape branches without separating
components of the cat along its constant coordinate. -/
theorem catCompareLeaf_preFourierSyndromeCat [DecidableEq I] (j : I)
    (r u v : I → ZMod p) :
    catCompareLeaf p j r (preFourierSyndromeCat p u v) =
      if r = catCompareWord p j u then preFourierSyndromeCat p u v else 0 := by
  classical
  funext x
  rw [catCompareLeaf_apply]
  by_cases hx : ∃ t : ZMod p, x = catShiftLine p u t
  · obtain ⟨t, ht⟩ := hx
    simp only [ht, catCompareWord_shiftLine]
    split <;> rfl
  · have hnot (a : ZMod p) : x ≠ catShiftLine p u a := fun h => hx ⟨a, h⟩
    have hz : preFourierSyndromeCat p u v x = 0 := by
      simp [preFourierSyndromeCat, hnot]
    by_cases hr : r = catCompareWord p j u <;> simp [hr, hz]

/-- Summing the raw comparison slices recovers the input vector. This is
a coherent amplitude identity, not an instruction to erase the tape
from a mixed record by adding amplitudes. -/
theorem sum_catCompareLeaf [DecidableEq I] (j : I) (ψ : (I → ZMod p) → ℂ) :
    ∑ r : I → ZMod p, catCompareLeaf p j r ψ = ψ := by
  classical
  funext x
  simp [Finset.sum_apply, catCompareLeaf_apply]


/-- Comparison retains the full cross Gram when its report is kept as
part of the output. In particular the accepted branch does not model
the complete trace-preserving comparison by itself. -/
theorem sum_catCompareLeaf_cross [DecidableEq I] (j : I)
    (ψ φ : (I → ZMod p) → ℂ) :
    (∑ r : I → ZMod p, ∑ x : I → ZMod p,
      star (catCompareLeaf p j r ψ x) * catCompareLeaf p j r φ x) =
        ∑ x : I → ZMod p, star (ψ x) * φ x := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [catCompareLeaf_apply]
  calc
    _ = ∑ r : I → ZMod p, if r = catCompareWord p j x then star (ψ x) * φ x else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r = catCompareWord p j x <;> simp [hr]
    _ = _ := by simp

open scoped Classical in
/-- The basis-diagonal accepted projection at the verification cut. -/
noncomputable def catAccept (ψ : (I → ZMod p) → ℂ) : (I → ZMod p) → ℂ :=
  fun x => if CatConstant p x then ψ x else 0

theorem catCompareLeaf_zero [DecidableEq I] (j : I) (ψ : (I → ZMod p) → ℂ) :
    catCompareLeaf p j 0 ψ = catAccept p ψ := by
  funext x
  rw [catCompareLeaf_apply, catAccept]
  have h : (0 : I → ZMod p) = catCompareWord p j x ↔ CatConstant p x :=
    (eq_comm (a := (0 : I → ZMod p))).trans (catCompareWord_eq_zero_iff p j x)
  by_cases hc : CatConstant p x
  · rw [ite_eq_left (h.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (mt h.mp hc), ite_eq_right hc]

omit [Fintype I] [Fact (Nat.Prime p)] in
theorem catAccept_idem (ψ : (I → ZMod p) → ℂ) :
    catAccept p (catAccept p ψ) = catAccept p ψ := by
  funext x
  by_cases hx : CatConstant p x <;> simp [catAccept, hx]

omit [Fintype I] [Fact (Nat.Prime p)] in
theorem catAccept_smul (c : ℂ) (ψ : (I → ZMod p) → ℂ) :
    catAccept p (c • ψ) = c • catAccept p ψ := by
  funext x
  by_cases hx : CatConstant p x <;> simp [catAccept, hx]

open scoped Classical in
/-- The accepted cut either passes the entire Pauli history or kills it.
It never separates different values of the original cat coordinate. -/
theorem catAccept_preFourierSyndromeCat (u v : I → ZMod p) :
    catAccept p (preFourierSyndromeCat p u v) =
      if CatConstant p u then preFourierSyndromeCat p u v else 0 := by
  classical
  by_cases hu : CatConstant p u
  · rw [ite_eq_left hu]
    funext x
    by_cases hx : CatConstant p x
    · simp [catAccept, hx]
    · have hnot (a : ZMod p) : x ≠ catShiftLine p u a := by
        intro he
        apply hx
        rw [he]
        exact (catConstant_shiftLine p u a).mpr hu
      simp [catAccept, hx, preFourierSyndromeCat, hnot]
  · rw [ite_eq_right hu]
    funext x
    by_cases hx : CatConstant p x
    · have hnot (a : ZMod p) : x ≠ catShiftLine p u a := by
        intro he
        apply hu
        apply (catConstant_shiftLine p u a).mp
        rwa [← he]
      simp [catAccept, hx, preFourierSyndromeCat, hnot]
    · simp [catAccept, hx]

/-- A common translation is not rejected. Reindexing the constant-line
sum gives the exact phase from evaluating the fault on the old word. -/
theorem preFourierSyndromeCat_commonShift (c : ZMod p) (v : I → ZMod p) :
    preFourierSyndromeCat p (fun _ : I => c) v =
      phaseChar p (-c * ∑ i : I, v i) • preFourierSyndromeCat p 0 v := by
  classical
  funext x
  simp only [preFourierSyndromeCat, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight (-c))]
  apply Finset.sum_congr rfl
  intro a _
  have hx :
      catShiftLine p (fun _ : I => c) ((Equiv.addRight (-c)) a) =
        catShiftLine p (0 : I → ZMod p) a := by
    funext i
    change a + -c + c = a + 0
    simp [add_assoc]
  rw [hx, mul_ite, mul_zero]
  congr 1
  rw [show (∑ i : I, v i) * ((Equiv.addRight (-c)) a) =
      (-c * ∑ i : I, v i) + (∑ i : I, v i) * a by
    change _ * (a + -c) = _
    ring, AddChar.map_add_eq_mul]
  have hsum : (∑ i : I, -c * v i) = -c * ∑ i : I, v i := by
    rw [Finset.mul_sum]
  rw [hsum]
  ring

/-- Raw zero comparison for a common shift, retaining the relative
phase between accepted Pauli histories. -/
theorem catCompareLeaf_commonShift [DecidableEq I] (j : I) (c : ZMod p)
    (v : I → ZMod p) :
    catCompareLeaf p j 0 (preFourierSyndromeCat p (fun _ : I => c) v) =
      phaseChar p (-c * ∑ i : I, v i) • preFourierSyndromeCat p 0 v := by
  rw [catCompareLeaf_zero, catAccept_preFourierSyndromeCat,
    ite_eq_left (show CatConstant p (fun _ : I => c) from fun _ _ => rfl),
    preFourierSyndromeCat_commonShift]


/-- Uniform translations remain an exact scalar through the physical
Fourier, with the original phase fault still shifting its syndrome. -/
theorem catWordFourier_mulVec_accepted_commonShift [DecidableEq I] (j : I)
    (c : ZMod p) (v : I → ZMod p) :
    catWordFourier p *ᵥ
        catCompareLeaf p j 0 (preFourierSyndromeCat p (fun _ : I => c) v) =
      phaseChar p (-c * ∑ i : I, v i) •
        (catWordFourier p *ᵥ preFourierSyndromeCat p 0 v) := by
  rw [catCompareLeaf_commonShift, Matrix.mulVec_smul]

/-- At the zero comparison tape a nonuniform translation has no
amplitude at any subsequent Fourier word, not just at a valid report. -/
theorem catWordFourier_mulVec_rejected [DecidableEq I] (j : I)
    (u v : I → ZMod p) (hu : ¬CatConstant p u) :
    catWordFourier p *ᵥ catCompareLeaf p j 0 (preFourierSyndromeCat p u v) = 0 := by
  rw [catCompareLeaf_zero, catAccept_preFourierSyndromeCat, ite_eq_right hu,
    Matrix.mulVec_zero]

end FTQCLean.AharonovBenOr
