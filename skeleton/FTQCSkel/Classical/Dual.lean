/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Classical.Linear
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Dual codes

The dual of a code depends on a form on words, and several forms are in use. Each gives its
own named construction; none of them is "the" dual by default except the Euclidean one, which
is the dual of the book's Chapter 4.

* `LinearCode.dual C`: the Euclidean dual, orthogonal complement for `∑ i, x i * y i`.
* `LinearCode.hermitianDual σ C`: the Hermitian dual with respect to a field automorphism
  `σ`, orthogonal complement for `∑ i, σ (x i) * y i`.
* `LinearCode.dualWith b C`: for an `F`-bilinear form `b` on the alphabet `L` and an
  `F`-linear code `C` in `ι → L`, the orthogonal complement for `∑ i, b (x i) (y i)`. Trace
  forms give the duals of additive codes: the trace-Hermitian dual over the field of four
  elements is `dualWith GF4.traceHerm`.

The symplectic dual lives with the symplectic space and is not defined here.

Source: Gottesman, Section 4.3 (Definition 4.11 and the facts stated after it), Section 4.4.1
(Definition 4.12) and Section 5.2.4 for the Hermitian and trace forms.

## Main definitions

* `LinearCode.wordForm`, `LinearCode.dualWith`, `LinearCode.dual`, `LinearCode.hermitianDual`.
* `LinearCode.IsWeaklySelfDual`, `LinearCode.IsSelfDual` (Definition 4.11).

## Main statements

* `LinearCode.finrank_dual_add_finrank`, `LinearCode.dual_dual`.
* `LinearCode.dual_ofGenerator`, `LinearCode.dual_ofCheck`: a generator matrix of a code is a
  parity-check matrix of its dual and conversely.
-/

open Finset Function Module Matrix

open LinearMap (BilinForm)

namespace LinearCode

/-! ### The dual with respect to a form on the alphabet -/

section DualWith

variable {F L ι : Type*} [Field F] [AddCommGroup L] [Module F L] [Fintype ι]

/-- The form on words obtained by summing a bilinear form of the alphabet over the
coordinates: `(x, y) ↦ ∑ i, b (x i) (y i)`. -/
def wordForm (b : BilinForm F L) : BilinForm F (ι → L) :=
  LinearMap.mk₂ F (fun x y => ∑ i, b (x i) (y i))
    (fun x x' y => by simp [sum_add_distrib])
    (fun a x y => by simp [mul_sum])
    (fun x y y' => by simp [sum_add_distrib])
    (fun a x y => by simp [mul_sum])

@[simp]
theorem wordForm_apply (b : BilinForm F L) (x y : ι → L) :
    wordForm b x y = ∑ i, b (x i) (y i) :=
  rfl

/-- The dual of an `F`-linear code over the alphabet `L` with respect to the bilinear form `b`
of the alphabet: the words orthogonal to every codeword for `∑ i, b (x i) (y i)`. -/
def dualWith (b : BilinForm F L) (C : Submodule F (ι → L)) : Submodule F (ι → L) :=
  (wordForm b).orthogonal C

theorem mem_dualWith {b : BilinForm F L} {C : Submodule F (ι → L)} {y : ι → L} :
    y ∈ dualWith b C ↔ ∀ x ∈ C, ∑ i, b (x i) (y i) = 0 :=
  Iff.rfl

theorem dualWith_anti (b : BilinForm F L) {C D : Submodule F (ι → L)} (h : C ≤ D) :
    dualWith b D ≤ dualWith b C :=
  LinearMap.BilinForm.orthogonal_le h

-- SKEL unit=classical.linear size=S route=test against words with one nonzero entry
/-- The form on words is nondegenerate when the form on the alphabet is (used for the duals
of Gottesman, Definition 4.11, p. 68, and Section 5.2.3, p. 83). -/
theorem wordForm_nondegenerate {b : BilinForm F L} (hb : b.Nondegenerate) :
    (wordForm b : BilinForm F (ι → L)).Nondegenerate := by
  sorry

-- SKEL unit=classical.linear size=S route=BilinForm.finrank_orthogonal, wordForm_nondegenerate
/-- The dimensions of a code and of its dual with respect to a nondegenerate form add up to
the dimension of the space of words (Gottesman, text after Definition 4.11, p. 68, for the
dot product; Section 5.2.3, p. 83, for the trace-Hermitian form on additive codes). -/
theorem finrank_dualWith_add_finrank [Module.Finite F L] {b : BilinForm F L}
    (hb : b.Nondegenerate) (C : Submodule F (ι → L)) :
    finrank F (dualWith b C) + finrank F C = Fintype.card ι * finrank F L := by
  sorry

-- SKEL unit=classical.linear size=S route=BilinForm.orthogonal_orthogonal, wordForm_nondegenerate
/-- The double dual with respect to a nondegenerate reflexive form is the code itself
(Gottesman, text after Definition 4.11, p. 68, for the dot product). -/
theorem dualWith_dualWith [Module.Finite F L] {b : BilinForm F L} (hb : b.Nondegenerate)
    (hrefl : b.IsRefl) (C : Submodule F (ι → L)) : dualWith b (dualWith b C) = C := by
  sorry

end DualWith

variable {K ι κ : Type*} [Field K] [Fintype ι]

/-! ### The Euclidean dual -/

/-- The dual code: the words `y` with `∑ i, x i * y i = 0` for every codeword `x`
(Gottesman, Definition 4.11, p. 68, and Definition 4.12, p. 70). No conjugation is involved,
whatever the field. -/
def dual (C : LinearCode K ι) : LinearCode K ι :=
  dualWith (LinearMap.mul K K) C

theorem mem_dual {C : LinearCode K ι} {y : ι → K} : y ∈ C.dual ↔ ∀ x ∈ C, x ⬝ᵥ y = 0 :=
  Iff.rfl

theorem dual_anti {C D : LinearCode K ι} (h : C ≤ D) : D.dual ≤ C.dual :=
  dualWith_anti _ h

theorem wordForm_mul_isRefl : (wordForm (LinearMap.mul K K) : BilinForm K (ι → K)).IsRefl :=
  fun x y h => by
    simp only [wordForm_apply, LinearMap.mul_apply'] at h ⊢
    rw [← h]
    exact sum_congr rfl fun i _ => mul_comm _ _

theorem wordForm_mul_nondegenerate :
    (wordForm (LinearMap.mul K K) : BilinForm K (ι → K)).Nondegenerate := by
  classical
  have hrefl : LinearMap.IsRefl (wordForm (LinearMap.mul K K) : BilinForm K (ι → K)) :=
    wordForm_mul_isRefl
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).2 fun x hx => ?_
  exact dotProduct_eq_zero_iff.1 fun y => hx y

/-- The dual of a code of length `n` and dimension `k` has dimension `n - k`
(Gottesman, text after Definition 4.11, p. 68). -/
theorem finrank_dual_add_finrank (C : LinearCode K ι) :
    finrank K C.dual + finrank K C = Fintype.card ι := by
  have h := LinearMap.BilinForm.finrank_orthogonal wordForm_mul_nondegenerate C
  have h1 := Submodule.finrank_le C
  rw [Module.finrank_fintype_fun_eq_card] at h h1
  have h2 : finrank K C.dual = Fintype.card ι - finrank K C := h
  omega

/-- The dual of the dual code is the code (Gottesman, text after Definition 4.11, p. 68). -/
@[simp]
theorem dual_dual (C : LinearCode K ι) : C.dual.dual = C :=
  LinearMap.BilinForm.orthogonal_orthogonal wordForm_mul_nondegenerate wordForm_mul_isRefl C

/-- A generator matrix of a code is a parity-check matrix of its dual
(Gottesman, text after Definition 4.11, p. 68). -/
theorem dual_ofGenerator (G : Matrix κ ι K) : (ofGenerator G).dual = ofCheck G := by
  ext y
  rw [mem_dual, mem_ofCheck]
  constructor
  · intro h
    ext i
    exact h _ (row_mem_ofGenerator G i)
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact congrFun h i
    | zero => simp
    | add x x' _ _ hx hx' => rw [add_dotProduct, hx, hx', add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- A parity-check matrix of a code is a generator matrix of its dual
(Gottesman, text after Definition 4.11, p. 68). -/
theorem dual_ofCheck (H : Matrix κ ι K) : (ofCheck H).dual = ofGenerator H := by
  rw [← dual_ofGenerator, dual_dual]

/-- A code is weakly self-dual if it is contained in its dual
(Gottesman, Definition 4.11, p. 68). -/
def IsWeaklySelfDual (C : LinearCode K ι) : Prop :=
  C ≤ C.dual

/-- A code is self-dual if it is equal to its dual (Gottesman, Definition 4.11, p. 68). -/
def IsSelfDual (C : LinearCode K ι) : Prop :=
  C.dual = C

theorem IsSelfDual.isWeaklySelfDual {C : LinearCode K ι} (h : IsSelfDual C) :
    IsWeaklySelfDual C :=
  le_of_eq h.symm

/-- A code is weakly self-dual if and only if any two codewords are orthogonal. -/
theorem isWeaklySelfDual_iff {C : LinearCode K ι} :
    IsWeaklySelfDual C ↔ ∀ x ∈ C, ∀ y ∈ C, x ⬝ᵥ y = 0 :=
  ⟨fun h x hx _ hy => h hy x hx, fun h _ hy x hx => h x hx _ hy⟩

/-- A self-dual code of length `n` has dimension `n / 2`. -/
theorem IsSelfDual.two_mul_finrank {C : LinearCode K ι} (h : IsSelfDual C) :
    2 * finrank K C = Fintype.card ι := by
  have h1 := finrank_dual_add_finrank C
  rw [h] at h1
  omega

/-! ### The Hermitian dual -/

/-- The Hermitian dual of a linear code with respect to the field automorphism `σ`: the words
`y` with `∑ i, σ (x i) * y i = 0` for every codeword `x`. Over the field of four elements,
with `σ` the conjugation, this is the dual of Gottesman, Section 5.2.4. -/
def hermitianDual (σ : K →+* K) (C : LinearCode K ι) : LinearCode K ι where
  carrier := {y | ∀ x ∈ C, ∑ i, σ (x i) * y i = 0}
  add_mem' := fun {y y'} hy hy' x hx => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hy x hx, hy' x hx, add_zero]
  zero_mem' := fun x _ => by simp
  smul_mem' := fun a y hy x hx => by
    have h : ∑ i, σ (x i) * (a • y) i = a * ∑ i, σ (x i) * y i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp [mul_left_comm]
    rw [h, hy x hx, mul_zero]

theorem mem_hermitianDual {σ : K →+* K} {C : LinearCode K ι} {y : ι → K} :
    y ∈ hermitianDual σ C ↔ ∀ x ∈ C, ∑ i, σ (x i) * y i = 0 :=
  Iff.rfl

-- SKEL unit=classical.linear size=S route=the Hermitian dual is the Euclidean dual of σ(C)
/-- The dimensions of a code and of its Hermitian dual add up to the length
(used for Gottesman, Proposition 5.3, p. 83). -/
theorem finrank_hermitianDual_add_finrank {σ : K →+* K} (hσ : Bijective σ)
    (C : LinearCode K ι) :
    finrank K (hermitianDual σ C) + finrank K C = Fintype.card ι := by
  sorry

-- SKEL unit=classical.linear size=S route=C ≤ double dual by symmetry up to σ, then dimensions
/-- The Hermitian double dual with respect to an involution is the code itself
(used for Gottesman, Proposition 5.3, p. 83). -/
theorem hermitianDual_hermitianDual {σ : K →+* K} (hσ : ∀ a, σ (σ a) = a)
    (C : LinearCode K ι) : hermitianDual σ (hermitianDual σ C) = C := by
  sorry

end LinearCode
