/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Symplectic.Basic
import FTQCLean.ForMathlib.Symplectic.Counting
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Symplectic families and symplectic bases

A *symplectic family* for a bilinear form `B` is a pair of families `x z : κ → V` with
`B (x i) (x j) = 0`, `B (z i) (z j) = 0` and `B (z i) (x j) = 1` if `i = j` and `0` otherwise.
For an alternating form the other mixed values follow: `B (x i) (z j) = -1` if `i = j` and `0`
otherwise. The orientation is chosen so that, for the standard form `z · x' - x · z'` on
`ι ⊕ ι → K`, the coordinate vectors form a symplectic family, and so that the Gram matrix of a
symplectic basis indexed by `κ ⊕ κ` (first the `x i`, then the `z i`) is Mathlib's `Matrix.J`.

In the stabilizer formalism `z` holds the vectors of a commuting family (stabilizer generators,
logical `Z` operators) and `x` their partners.

Source: Gottesman, Section 3.4.3 (the constructions in the proofs of Lemma 3.15, Proposition 3.16
and Theorem 3.11), Section 6.1.2, Section 8.1.

## Main definitions

* `LinearMap.BilinForm.IsSymplecticFamily`: the predicate on a pair of families.
* `LinearMap.BilinForm.IsSymplecticFamily.basis`: a symplectic family with `2 |κ| = dim V` as a
  basis indexed by `κ ⊕ κ`.

## Main statements

* `LinearMap.BilinForm.IsSymplecticFamily.linearIndependent`: a symplectic family of an
  alternating form is linearly independent.
* `LinearMap.BilinForm.exists_isSymplecticFamily_basis`: an alternating nondegenerate form on a
  finite-dimensional space has a symplectic basis; in particular the dimension is even.
* `LinearMap.BilinForm.IsSymplecticFamily.exists_extend_isotropic`: a symplectic family together
  with an independent isotropic family orthogonal to it can be completed by partners.
* `LinearMap.BilinForm.IsSymplecticFamily.exists_extend_basis`: a symplectic family extends to a
  symplectic basis.
* `LinearMap.BilinForm.exists_isometry_apply_eq`: the isometries of an alternating nondegenerate
  form act transitively on the nonzero vectors.
-/

open Module
open LinearMap (BilinForm)

universe u

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}
  {κ μ : Type*}

/-- A pair of families `x z : κ → V` is a symplectic family for `B` when `B` vanishes on pairs of
`x`'s and on pairs of `z`'s, and `B (z i) (x j)` is `1` for `i = j` and `0` otherwise. -/
structure IsSymplecticFamily (B : BilinForm K V) (x z : κ → V) : Prop where
  /-- The form vanishes on pairs of `x`'s. -/
  apply_x_x : ∀ i j, B (x i) (x j) = 0
  /-- The form vanishes on pairs of `z`'s. -/
  apply_z_z : ∀ i j, B (z i) (z j) = 0
  /-- A `z` and its partner `x` pair to one. -/
  apply_z_x_self : ∀ i, B (z i) (x i) = 1
  /-- A `z` and an `x` with different indices are orthogonal. -/
  apply_z_x_of_ne : ∀ i j, i ≠ j → B (z i) (x j) = 0

/-- A family with a biorthogonal family of linear functionals, `f i (v j) = δ_ij`, is linearly
independent. -/
theorem linearIndependent_of_biorthogonal {ι : Type*} [DecidableEq ι] {v : ι → V}
    (f : ι → Module.Dual K V) (hf : ∀ i j, f i (v j) = if i = j then 1 else 0) :
    LinearIndependent K v := by
  refine linearIndependent_iff'.2 fun s g hg i hi => ?_
  have := congrArg (f i) hg
  simpa [map_sum, hf, Finset.sum_ite_eq, hi] using this

/-- A vector in the span of a family with a biorthogonal family of linear functionals, on which
all these functionals vanish, is zero. -/
theorem eq_zero_of_mem_span_of_biorthogonal {ι : Type*} [DecidableEq ι] {v : ι → V}
    (f : ι → Module.Dual K V) (hf : ∀ i j, f i (v j) = if i = j then 1 else 0) {y : V}
    (hy : y ∈ Submodule.span K (Set.range v)) (h0 : ∀ i, f i y = 0) : y = 0 := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  have hc : c = 0 := by
    ext i
    have := h0 i
    simp only [Finsupp.sum, map_sum, map_smul, hf, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finsupp.mem_support_iff] at this
    simpa using this
  simp [hc]

/-- An independent family `g` and a family `v` are independent together if some functionals
biorthogonal to `v` vanish on `g`. -/
theorem linearIndependent_sumElim_of_biorthogonal {ι : Type*} [DecidableEq ι] {v : ι → V}
    (f : ι → Module.Dual K V) (hf : ∀ i j, f i (v j) = if i = j then 1 else 0) {g : μ → V}
    (hg : LinearIndependent K g) (hfg : ∀ i k, f i (g k) = 0) :
    LinearIndependent K (Sum.elim g v) := by
  refine hg.sum_type (linearIndependent_of_biorthogonal f hf) (Submodule.disjoint_def.2
    fun y hy hy' =>
    eq_zero_of_mem_span_of_biorthogonal f hf hy' fun i => ?_)
  have : Submodule.span K (Set.range g) ≤ LinearMap.ker (f i) :=
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hfg i k)
  exact this hy

namespace IsSymplecticFamily

variable {x z : κ → V}

/-- Vectors that pair with each other as the vectors of a symplectic family do form a symplectic
family. -/
theorem of_apply_eq {V' : Type*} [AddCommGroup V'] [Module K V'] {B' : BilinForm K V'}
    {x' z' : κ → V'} (h : B.IsSymplecticFamily x z) (hx : ∀ i j, B' (x' i) (x' j) = B (x i) (x j))
    (hz : ∀ i j, B' (z' i) (z' j) = B (z i) (z j))
    (hzx : ∀ i j, B' (z' i) (x' j) = B (z i) (x j)) : B'.IsSymplecticFamily x' z' where
  apply_x_x i j := (hx i j).trans (h.apply_x_x i j)
  apply_z_z i j := (hz i j).trans (h.apply_z_z i j)
  apply_z_x_self i := (hzx i i).trans (h.apply_z_x_self i)
  apply_z_x_of_ne i j hij := (hzx i j).trans (h.apply_z_x_of_ne i j hij)

/-- In a symplectic family of an alternating form, `B (x i) (z i) = -1`. -/
theorem apply_x_z_self (h : B.IsSymplecticFamily x z) (hA : B.IsAlt) (i : κ) :
    B (x i) (z i) = -1 := by
  rw [← hA.neg_eq, h.apply_z_x_self]

/-- In a symplectic family of an alternating form, `B (x i) (z j) = 0` for `i ≠ j`. -/
theorem apply_x_z_of_ne (h : B.IsSymplecticFamily x z) (hA : B.IsAlt) {i j : κ} (hij : i ≠ j) :
    B (x i) (z j) = 0 := by
  rw [← hA.neg_eq, h.apply_z_x_of_ne j i hij.symm, neg_zero]

/-- The mixed values `B (z i) (x j)` of a symplectic family, as a Kronecker delta. -/
theorem apply_z_x [DecidableEq κ] (h : B.IsSymplecticFamily x z) (i j : κ) :
    B (z i) (x j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · exact hij ▸ h.apply_z_x_self i
  · exact h.apply_z_x_of_ne i j hij

/-- The mixed values `B (x i) (z j)` of a symplectic family of an alternating form, as minus a
Kronecker delta. -/
theorem apply_x_z [DecidableEq κ] (h : B.IsSymplecticFamily x z) (hA : B.IsAlt) (i j : κ) :
    B (x i) (z j) = if i = j then -1 else 0 := by
  rw [← hA.neg_eq, h.apply_z_x, eq_comm]
  split_ifs <;> simp_all

/-- The functionals biorthogonal to a symplectic family of an alternating form: pairing on the
left with `z i` for the slot of `x i`, and with `-x i` for the slot of `z i`. -/
def dualFamily (B : BilinForm K V) (x z : κ → V) : κ ⊕ κ → Module.Dual K V :=
  Sum.elim (fun i => B (z i)) (fun i => -B (x i))

/-- The functionals `dualFamily` are biorthogonal to a symplectic family of an alternating
form. -/
theorem dualFamily_apply [DecidableEq κ] (h : B.IsSymplecticFamily x z) (hA : B.IsAlt)
    (a b : κ ⊕ κ) :
    dualFamily B x z a (Sum.elim x z b) = if a = b then 1 else 0 := by
  rcases a with i | i <;> rcases b with j | j <;>
    simp [dualFamily, h.apply_z_x, h.apply_z_z, h.apply_x_x, h.apply_x_z hA, apply_ite]

/-- A symplectic family restricts along any injective map of indices. -/
theorem comp (h : B.IsSymplecticFamily x z) {f : μ → κ} (hf : Function.Injective f) :
    B.IsSymplecticFamily (x ∘ f) (z ∘ f) where
  apply_x_x _ _ := h.apply_x_x _ _
  apply_z_z _ _ := h.apply_z_z _ _
  apply_z_x_self _ := h.apply_z_x_self _
  apply_z_x_of_ne _ _ hij := h.apply_z_x_of_ne _ _ (hf.ne hij)

/-- A symplectic family of an alternating form is linearly independent: the `x`'s and the `z`'s
together, indexed by `κ ⊕ κ`. -/
theorem linearIndependent (h : B.IsSymplecticFamily x z) (hA : B.IsAlt) :
    LinearIndependent K (Sum.elim x z) := by
  classical
  exact linearIndependent_of_biorthogonal _ (h.dualFamily_apply hA)

/-- A symplectic family of an alternating form on a finite-dimensional space has at most half
the dimension many pairs. -/
theorem two_mul_card_le [FiniteDimensional K V] [Fintype κ] (h : B.IsSymplecticFamily x z)
    (hA : B.IsAlt) : 2 * Fintype.card κ ≤ finrank K V := by
  have := (h.linearIndependent hA).fintype_card_le_finrank
  rwa [Fintype.card_sum, ← two_mul] at this

/-- A symplectic family of an alternating form with `2 |κ| = dim V`, as a basis indexed by
`κ ⊕ κ`: first the `x i`, then the `z i`. -/
noncomputable def basis [FiniteDimensional K V] [Fintype κ] (h : B.IsSymplecticFamily x z)
    (hA : B.IsAlt) (hcard : finrank K V = 2 * Fintype.card κ) : Basis (κ ⊕ κ) K V :=
  basisOfLinearIndependentOfCardEqFinrank' _ (h.linearIndependent hA)
    (by rw [Fintype.card_sum, hcard, two_mul])

@[simp]
theorem basis_inl [FiniteDimensional K V] [Fintype κ] (h : B.IsSymplecticFamily x z)
    (hA : B.IsAlt) (hcard : finrank K V = 2 * Fintype.card κ) (i : κ) :
    h.basis hA hcard (Sum.inl i) = x i := by
  simp [basis]

@[simp]
theorem basis_inr [FiniteDimensional K V] [Fintype κ] (h : B.IsSymplecticFamily x z)
    (hA : B.IsAlt) (hcard : finrank K V = 2 * Fintype.card κ) (i : κ) :
    h.basis hA hcard (Sum.inr i) = z i := by
  simp [basis]

/-- The Gram matrix of a symplectic basis is Mathlib's `Matrix.J`. -/
theorem toMatrix_basis [FiniteDimensional K V] [Fintype κ] [DecidableEq κ]
    (h : B.IsSymplecticFamily x z) (hA : B.IsAlt) (hcard : finrank K V = 2 * Fintype.card κ) :
    BilinForm.toMatrix (h.basis hA hcard) B = Matrix.J κ K := by
  ext (i | i) (j | j) <;>
    simp [BilinForm.toMatrix_apply, Matrix.J, Matrix.one_apply, h.apply_x_x, h.apply_z_z,
      h.apply_z_x, h.apply_x_z hA, apply_ite]

/-- Completion by partners. Let `(x, z)` be a symplectic family of an alternating nondegenerate
form on a finite-dimensional space, and let `u` be a linearly independent family of pairwise
orthogonal vectors, all orthogonal to every `x i` and `z i`. Then there are partners `w` such
that `(x, w)` and `(z, u)` together form a symplectic family indexed by `κ ⊕ μ`. This is the
linear algebra behind completing stabilizer generators and logical operators to a full set of
canonical generators (Gottesman, proofs of Proposition 3.16 and Theorem 3.11, p. 58). -/
theorem exists_extend_isotropic [FiniteDimensional K V] (hB : B.Nondegenerate) (hA : B.IsAlt)
    (h : B.IsSymplecticFamily x z) (u : μ → V) (hu : LinearIndependent K u)
    (huu : ∀ i j, B (u i) (u j) = 0) (hux : ∀ i j, B (u i) (x j) = 0)
    (huz : ∀ i j, B (u i) (z j) = 0) :
    ∃ w : μ → V, B.IsSymplecticFamily (Sum.elim x w) (Sum.elim z u) := by
  classical
  have hxu : ∀ j k, B (x j) (u k) = 0 := fun j k => by rw [← hA.neg_eq, hux, neg_zero]
  have hzu : ∀ j k, B (z j) (u k) = 0 := fun j k => by rw [← hA.neg_eq, huz, neg_zero]
  have hv : LinearIndependent K (Sum.elim (Sum.elim x z) u) := by
    refine (h.linearIndependent hA).sum_type hu (Submodule.disjoint_def.2 fun y hy hyu => ?_)
    refine eq_zero_of_mem_span_of_biorthogonal _ (h.dualFamily_apply hA) hy fun a => ?_
    have hle : Submodule.span K (Set.range u) ≤ LinearMap.ker (dualFamily B x z a) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rcases a with i | i <;> simp [dualFamily, hxu, hzu]
    exact hle hyu
  choose w₀ hw₀ using fun i => exists_forall_apply_eq hB _ hv
    (Sum.elim 0 fun j => if j = i then (1 : K) else 0)
  have hxw₀ : ∀ j i, B (x j) (w₀ i) = 0 := fun j i => by simpa using hw₀ i (.inl (.inl j))
  have hzw₀ : ∀ j i, B (z j) (w₀ i) = 0 := fun j i => by simpa using hw₀ i (.inl (.inr j))
  have huw₀ : ∀ j i, B (u j) (w₀ i) = if j = i then 1 else 0 := fun j i => by
    simpa using hw₀ i (.inr j)
  have : Finite μ := hu.finite
  have : Fintype μ := Fintype.ofFinite μ
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin μ
  let : LinearOrder μ := LinearOrder.lift' e e.injective
  let c : μ → μ → K := fun i k => if i < k then B (w₀ i) (w₀ k) else 0
  let w : μ → V := fun i => w₀ i - ∑ k, c i k • u k
  have hpw : ∀ p, (∀ k, B p (u k) = 0) → ∀ i, B p (w i) = B p (w₀ i) := fun p hp i => by
    simp [w, hp]
  have hwq : ∀ i q, B (w i) q = B (w₀ i) q - ∑ k, c i k * B (u k) q := fun i q => by
    simp [w]
  have hqw : ∀ q j, B q (w j) = B q (w₀ j) - ∑ k, c j k * B q (u k) := fun q j => by
    simp [w]
  have hwu : ∀ i k, B (w i) (u k) = -(if k = i then 1 else 0) := fun i k => by
    rw [hwq, ← hA.neg_eq (u k), huw₀]
    simp [huu]
  have hww : ∀ i j, B (w i) (w j) = B (w₀ i) (w₀ j) - c i j + c j i := fun i j => by
    rw [hqw, hwq i (w₀ j)]
    simp [hwu, huw₀]
  refine ⟨w, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (i | i) (j | j)
    · exact h.apply_x_x i j
    · simpa [hpw _ (hxu i)] using hxw₀ i j
    · simp [hwq, hux, ← hA.neg_eq (x j), hxw₀]
    · rcases lt_trichotomy i j with hij | rfl | hij
      · simp [hww, c, hij, hij.not_gt]
      · simp [hww, c, hA.self_eq_zero]
      · simp [hww, c, hij, hij.not_gt, ← hA.neg_eq (w₀ j)]
  · rintro (i | i) (j | j)
    · exact h.apply_z_z i j
    · exact hzu i j
    · exact huz i j
    · exact huu i j
  · rintro (i | i)
    · exact h.apply_z_x_self i
    · simpa [hpw _ (huu i)] using huw₀ i i
  · rintro (i | i) (j | j) hij
    · exact h.apply_z_x_of_ne i j (by simpa using hij)
    · simpa [hpw _ (hzu i)] using hzw₀ i j
    · exact hux i j
    · simpa [hpw _ (huu i), huw₀] using hij

/-- The induction behind `exists_extend_basis`, on the number `n = dim V - 2 |ι|`: a symplectic
family of an alternating nondegenerate form extends to a symplectic basis. -/
theorem exists_extend_basis_aux [FiniteDimensional K V] (hB : B.Nondegenerate) (hA : B.IsAlt)
    (n : ℕ) : ∀ {ι : Type u} [Fintype ι] (x z : ι → V), B.IsSymplecticFamily x z →
      finrank K V - 2 * Fintype.card ι = n →
      ∃ (m : ℕ) (x' z' : Fin m → V), B.IsSymplecticFamily (Sum.elim x x') (Sum.elim z z') ∧
        finrank K V = 2 * (Fintype.card ι + m) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ x z h hn
  rcases (h.two_mul_card_le hA).lt_or_eq with hlt | heq
  · let L : V →ₗ[K] (ι ⊕ ι → K) := LinearMap.pi (dualFamily B x z)
    have hker : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have h1 := LinearMap.finrank_range_add_finrank_ker L
      have h2 := Submodule.finrank_le (LinearMap.range L)
      rw [hbot, finrank_bot] at h1
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h2
      omega
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hy' : ∀ a, dualFamily B x z a y = 0 := fun a => congrFun (LinearMap.mem_ker.1 hy) a
    have hzy : ∀ i, B (z i) y = 0 := fun i => hy' (.inl i)
    have hxy : ∀ i, B (x i) y = 0 := fun i => neg_eq_zero.1 (hy' (.inr i))
    obtain ⟨w, hw⟩ := h.exists_extend_isotropic hB hA (fun _ : Unit => y)
      (linearIndependent_unique_iff.2 hy0) (fun _ _ => hA.self_eq_zero y)
      (fun _ j => by rw [← hA.neg_eq, hxy, neg_zero])
      (fun _ j => by rw [← hA.neg_eq, hzy, neg_zero])
    obtain ⟨m, x', z', h', hcard⟩ :=
      ih _ (by simp only [Fintype.card_sum, Fintype.card_unit]; omega) _ _ hw rfl
    let g : Fin (m + 1) ≃ Unit ⊕ Fin m :=
      (finSuccEquiv m).trans ((Equiv.optionEquivSumPUnit (Fin m)).trans (Equiv.sumComm _ _))
    let f : ι ⊕ Fin (m + 1) ≃ (ι ⊕ Unit) ⊕ Fin m :=
      (Equiv.sumCongr (Equiv.refl ι) g).trans (Equiv.sumAssoc ι Unit (Fin m)).symm
    refine ⟨m + 1, fun j => Sum.elim (Sum.elim x w) x' (f (.inr j)),
      fun j => Sum.elim (Sum.elim z fun _ => y) z' (f (.inr j)), ?_, ?_⟩
    · convert h'.comp f.injective using 1 <;> funext a <;> rcases a with i | j <;> rfl
    · simp only [Fintype.card_sum, Fintype.card_unit] at hcard
      omega
  · refine ⟨0, Fin.elim0, Fin.elim0, ?_, by simp only [add_zero]; omega⟩
    have hf : Function.Injective (Sum.elim (fun i => i) Fin.elim0 : ι ⊕ Fin 0 → ι) := by
      rintro (i | i) (j | j) hij
      · exact congrArg Sum.inl hij
      all_goals exact Fin.elim0 ‹Fin 0›
    convert h.comp hf using 1 <;> funext a <;> rcases a with i | j
    all_goals first | rfl | exact Fin.elim0 j

/-- A symplectic family of an alternating nondegenerate form on a finite-dimensional space
extends to a symplectic basis: there are `m` further pairs with `dim V = 2 (|κ| + m)`. -/
theorem exists_extend_basis [FiniteDimensional K V] [Fintype κ] (hB : B.Nondegenerate)
    (hA : B.IsAlt) (h : B.IsSymplecticFamily x z) :
    ∃ (m : ℕ) (x' z' : Fin m → V), B.IsSymplecticFamily (Sum.elim x x') (Sum.elim z z') ∧
      finrank K V = 2 * (Fintype.card κ + m) :=
  exists_extend_basis_aux hB hA _ x z h rfl

end IsSymplecticFamily

/-- An alternating nondegenerate form on a finite-dimensional space has a symplectic basis. -/
theorem exists_isSymplecticFamily_basis [FiniteDimensional K V] (hB : B.Nondegenerate)
    (hA : B.IsAlt) :
    ∃ (n : ℕ) (x z : Fin n → V), B.IsSymplecticFamily x z ∧ finrank K V = 2 * n := by
  have h₀ : B.IsSymplecticFamily (Empty.elim : Empty → V) Empty.elim :=
    ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩
  obtain ⟨m, x', z', h', hcard⟩ := h₀.exists_extend_basis hB hA
  exact ⟨m, x', z', h'.comp Sum.inr_injective, by simpa using hcard⟩

/-- A finite-dimensional space with an alternating nondegenerate form has even dimension. -/
theorem IsAlt.even_finrank_of_nondegenerate [FiniteDimensional K V] (hA : B.IsAlt)
    (hB : B.Nondegenerate) : Even (finrank K V) := by
  obtain ⟨n, -, -, -, hn⟩ := exists_isSymplecticFamily_basis hB hA
  exact ⟨n, by omega⟩

/-- The isometries of a nondegenerate alternating form on a finite-dimensional space act
transitively on the nonzero vectors (Gottesman, proof of Theorem 7.1, p. 110: "for any two
errors `E, F ≠ I` there exists some Clifford group element `U` with `U(E) = F`"). -/
theorem exists_isometry_apply_eq [FiniteDimensional K V] (hB : B.Nondegenerate) (hA : B.IsAlt)
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ f : V ≃ₗ[K] V, (∀ a b, B (f a) (f b) = B a b) ∧ f v = w := by
  classical
  have mkFam : ∀ u : V, u ≠ 0 →
      ∃ x : V, B.IsSymplecticFamily (fun _ : Unit => x) (fun _ : Unit => u) := by
    intro u hu
    obtain ⟨x, hx⟩ := exists_forall_apply_eq hB (fun _ : Unit => u)
      (linearIndependent_unique_iff.2 hu) (fun _ => (1 : K))
    exact ⟨x, ⟨fun _ _ => hA x, fun _ _ => hA u, fun _ => hx (), fun _ _ h => absurd rfl h⟩⟩
  obtain ⟨x, hx⟩ := mkFam v hv
  obtain ⟨y, hy⟩ := mkFam w hw
  obtain ⟨m, x', z', hfv, hcard_v⟩ := hx.exists_extend_basis hB hA
  obtain ⟨m', y', w', hfw, hcard_w⟩ := hy.exists_extend_basis hB hA
  have hm : m' = m := by omega
  subst hm
  have hcard : finrank K V = 2 * Fintype.card (Unit ⊕ Fin m') := by
    simpa [Fintype.card_sum] using hcard_v
  let bv := hfv.basis hA hcard
  let bw := hfw.basis hA hcard
  let f : V ≃ₗ[K] V := bv.equiv bw (Equiv.refl _)
  have hbasis : ∀ i j, B (bw i) (bw j) = B (bv i) (bv j) := by
    rintro (i | i) (j | j)
    · simp [bv, bw, hfv.apply_x_x, hfw.apply_x_x]
    · simp [bv, bw, hfv.apply_x_z hA, hfw.apply_x_z hA]
    · simp [bv, bw, hfv.apply_z_x, hfw.apply_z_x]
    · simp [bv, bw, hfv.apply_z_z, hfw.apply_z_z]
  refine ⟨f, fun a b => ?_, ?_⟩
  · rw [← bv.sum_repr a, ← bv.sum_repr b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      f, Module.Basis.equiv_apply, Equiv.refl_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [hbasis j i]
  · have hv' : v = bv (Sum.inr (Sum.inl ())) := by simp [bv]
    have hw' : w = bw (Sum.inr (Sum.inl ())) := by simp [bw]
    rw [hv', hw']
    simp [f]

end LinearMap.BilinForm
