/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Standard form of an alternating form over the integers

A nondegenerate alternating form on a free `ℤ`-module of finite rank has a basis of pairs `x i, z i`
with `B (x i) (z i) = D i > 0` and all other values zero, where each `D i` divides the next one
(elementary divisors of alternating forms). For matrices: a nonsingular alternating integer matrix
is `U⁻¹ (J₂ ⊗ D) U⁻ᵀ` with `U` unimodular, and `D` is unique if it is a divisor chain. Without the
chain condition `D` is not unique (`GKP.exists_unimodular_standardForm`).

## Main statements

* `LinearMap.BilinForm.exists_isStandardFamily`: existence, by splitting off a pair with the least
  positive value.
* `Matrix.exists_mul_mul_transpose_eq_altDiagonal`: existence for matrices.
* `Matrix.altDiagonal_unique`: uniqueness, by counting the solutions of `(J₂ ⊗ D) v = 0` mod `m`.
-/

open Module

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M]

/-- A standard family of an alternating integer form: pairs `x i, z i` that generate the module,
with `B (x i) (z i) = D i > 0`, all other values zero, and `D i ∣ D j` for `i ≤ j`. -/
structure IsStandardFamily (B : BilinForm ℤ M) {n : ℕ} (D : Fin n → ℕ) (x z : Fin n → M) :
    Prop where
  apply_x_x : ∀ i j, B (x i) (x j) = 0
  apply_z_z : ∀ i j, B (z i) (z j) = 0
  apply_x_z : ∀ i j, B (x i) (z j) = if i = j then (D i : ℤ) else 0
  span_eq : Submodule.span ℤ (Set.range x ∪ Set.range z) = ⊤
  pos : ∀ i, 0 < D i
  dvd : ∀ i j, i ≤ j → D i ∣ D j

section Minimal

variable {B : BilinForm ℤ M} {d : ℤ}

/-- If `d` is the least positive value of the form, a pair with value `d` divides every value of
its first vector. -/
theorem dvd_apply_of_minimal (hd : 0 < d) (hmin : ∀ x y, 0 < B x y → d ≤ B x y) {e f : M}
    (hef : B e f = d) (y : M) : d ∣ B e y := by
  have h : B e (y - (B e y / d) • f) = B e y % d := by
    rw [map_sub, map_smul, hef, smul_eq_mul, Int.emod_def, mul_comm]
  have h0 := Int.emod_nonneg (B e y) hd.ne'
  have h1 := Int.emod_lt_of_pos (B e y) hd
  refine Int.dvd_of_emod_eq_zero ?_
  by_contra hne
  have := hmin e _ (h ▸ lt_of_le_of_ne h0 (Ne.symm hne))
  omega

end Minimal

/-- **Standard form of a nondegenerate alternating form over `ℤ`** (elementary divisors for
alternating forms). -/
theorem exists_isStandardFamily : ∀ (k : ℕ) (M : Type*) [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (B : BilinForm ℤ M), finrank ℤ M = k → B.IsAlt →
    (∀ x, (∀ y, B x y = 0) → x = 0) →
    ∃ (n : ℕ) (D : Fin n → ℕ) (x z : Fin n → M), B.IsStandardFamily D x z := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro M _ _ _ B hk hB hnd
  by_cases hM : Subsingleton M
  · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, Subsingleton.elim _ _, fun i => i.elim0, fun i => i.elim0⟩
  have hneg : ∀ x y, B x y = -B y x := fun x y => (hB.neg_eq y x).symm
  have hee : ∀ x, B x x = 0 := hB
  -- a pair `e, f` with the least positive value `d`
  obtain ⟨d, hd0, e, f, hef, hmin⟩ : ∃ d : ℕ, 0 < d ∧ ∃ e f, B e f = d ∧
      ∀ x y, 0 < B x y → (d : ℤ) ≤ B x y := by
    classical
    have hex : ∃ m : ℕ, 0 < m ∧ ∃ x y, B x y = m := by
      rw [not_subsingleton_iff_nontrivial] at hM
      obtain ⟨x, hx⟩ := exists_ne (0 : M)
      obtain ⟨y, hy⟩ : ∃ y, B x y ≠ 0 := by
        by_contra! h
        exact hx (hnd x h)
      exact ⟨_, Int.natAbs_pos.2 hy, (B x y).sign • x, y, by simp⟩
    obtain ⟨h0, e, f, h⟩ := Nat.find_spec hex
    refine ⟨_, h0, e, f, h, fun x y hxy => ?_⟩
    have := Nat.find_min' hex (m := (B x y).toNat) ⟨by omega, x, y, by omega⟩
    omega
  have hd : (0 : ℤ) < d := by exact_mod_cast hd0
  have hdvd1 : ∀ y, (d : ℤ) ∣ B e y := dvd_apply_of_minimal hd hmin hef
  have hdvd2 : ∀ y, (d : ℤ) ∣ B f y :=
    dvd_apply_of_minimal hd hmin (f := -e) (by rw [map_neg, ← hneg, hef])
  -- the orthogonal complement of `e, f`, and the projection to it
  let N : Submodule ℤ M := LinearMap.ker (B e) ⊓ LinearMap.ker (B f)
  have hN : ∀ y ∈ N, B e y = 0 ∧ B f y = 0 ∧ B y e = 0 ∧ B y f = 0 := fun y hy => by
    have h : B e y = 0 ∧ B f y = 0 := by simpa [N] using hy
    simp [h, hneg y]
  have hdec : ∀ y, ∃ a b : ℤ, y + a • e + b • f ∈ N := fun y => by
    obtain ⟨a, ha⟩ := hdvd1 y
    obtain ⟨b, hb⟩ := hdvd2 y
    refine ⟨b, -a, ?_⟩
    simp only [N, Submodule.mem_inf, LinearMap.mem_ker, map_add, map_smul, hee, hef, hneg f e, ha,
      hb, smul_eq_mul]
    constructor <;> ring
  -- all values on the complement are divisible by `d`: replace `e` by `e + x`
  have hdvdN : ∀ x ∈ N, ∀ y ∈ N, (d : ℤ) ∣ B x y := fun x hx y hy => by
    simpa [(hN y hy).1] using
      dvd_apply_of_minimal hd hmin (e := e + x) (f := f) (by simp [(hN x hx).2.2.2, hef]) y
  have hrank : finrank ℤ N < k := by
    have h1 := (B e).finrank_range_add_finrank_ker
    have h2 : finrank ℤ N ≤ finrank ℤ (LinearMap.ker (B e)) := Submodule.finrank_mono inf_le_left
    have : Nontrivial (LinearMap.range (B e)) :=
      ⟨⟨B e f, f, rfl⟩, 0, fun h => hd.ne' (hef.symm.trans (congrArg Subtype.val h))⟩
    have h3 := finrank_pos (R := ℤ) (M := LinearMap.range (B e))
    omega
  obtain ⟨n, D, x, z, h⟩ := ih _ hrank N (B.restrict N) rfl (fun x => hB x) fun x hx =>
    Subtype.ext <| hnd x fun y => by
      obtain ⟨a, b, hy⟩ := hdec y
      have h1 : B x (y + a • e + b • f) = 0 := hx ⟨_, hy⟩
      simpa [(hN x x.property).2.2] using h1
  refine ⟨n + 1, Fin.cons d D, Fin.cons e fun i => x i, Fin.cons f fun i => z i, ?_, ?_, ?_, ?_,
    Fin.cases hd0 h.pos, ?_⟩
  · exact Fin.cases (Fin.cases (hee e) fun j => (hN _ (x j).property).1) fun i =>
      Fin.cases (hN _ (x i).property).2.2.1 (h.apply_x_x i)
  · exact Fin.cases (Fin.cases (hee f) fun j => (hN _ (z j).property).2.1) fun i =>
      Fin.cases (hN _ (z i).property).2.2.2 (h.apply_z_z i)
  · refine Fin.cases (Fin.cases (by simpa using hef) fun j => ?_) fun i => Fin.cases ?_ fun j => ?_
    · simpa [(Fin.succ_ne_zero j).symm] using (hN _ (z j).property).1
    · simpa [Fin.succ_ne_zero i] using (hN _ (x i).property).2.2.2
    · simpa using h.apply_x_z i j
  · rw [eq_top_iff]
    intro y _
    set T := Submodule.span ℤ (Set.range (Fin.cons e fun i => (x i : M) : Fin (n + 1) → M) ∪
      Set.range (Fin.cons f fun i => (z i : M) : Fin (n + 1) → M))
    have heT : e ∈ T := Submodule.subset_span (Or.inl ⟨0, rfl⟩)
    have hfT : f ∈ T := Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    have hNT : N ≤ T := by
      rw [← N.range_subtype, ← Submodule.map_top, ← h.span_eq, Submodule.map_span,
        Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      · exact Submodule.subset_span (Or.inl ⟨i.succ, rfl⟩)
      · exact Submodule.subset_span (Or.inr ⟨i.succ, rfl⟩)
    obtain ⟨a, b, hy⟩ := hdec y
    exact (T.add_mem_iff_left (T.smul_mem a heT)).1
      ((T.add_mem_iff_left (T.smul_mem b hfT)).1 (hNT hy))
  · refine Fin.cases (Fin.cases (fun _ => dvd_rfl) fun j _ => ?_) fun i =>
      Fin.cases (fun h0 => absurd h0 (by simp)) fun j hij => h.dvd i j (Fin.succ_le_succ_iff.1 hij)
    have h1 := hdvdN _ (x j).property _ (z j).property
    rwa [show B (x j) (z j) = D j by simpa using h.apply_x_z j j, Int.natCast_dvd_natCast] at h1

namespace IsStandardFamily

variable {B : BilinForm ℤ M} {n : ℕ} {D : Fin n → ℕ} {x z : Fin n → M}

/-- The members of a standard family are linearly independent. -/
theorem linearIndependent (h : B.IsStandardFamily D x z) :
    LinearIndependent ℤ (Sum.elim x z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  have hD : ∀ i, (D i : ℤ) ≠ 0 := fun i => by exact_mod_cast (h.pos i).ne'
  rintro (i | i)
  · have := congrArg (fun v => B v (z i)) hc
    simp only [map_add, map_sum, map_zsmul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, h.apply_x_z, h.apply_z_z, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero, map_zero,
      LinearMap.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_right (hD i)
  · have := congrArg (fun v => B (x i) v) hc
    simp only [map_add, map_sum, map_zsmul, h.apply_x_z, h.apply_x_x, smul_eq_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, zero_add,
      map_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (hD i)

/-- A standard family as a basis. -/
noncomputable def basis (h : B.IsStandardFamily D x z) :
    Basis (Fin n ⊕ Fin n) ℤ M :=
  Basis.mk (h.linearIndependent) (by rw [Set.Sum.elim_range, h.span_eq])

theorem basis_apply (h : B.IsStandardFamily D x z) (i : Fin n ⊕ Fin n) :
    h.basis i = Sum.elim x z i := Basis.mk_apply _ _ _

end IsStandardFamily

end LinearMap.BilinForm

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `J₂ ⊗ D` of an alternating form with the pairs `i, i'` of value `D i`. -/
def altDiagonal (D : ι → ℤ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ :=
  fromBlocks 0 (diagonal D) (-diagonal D) 0

/-- **Existence of the standard form.** Every nonsingular alternating integer matrix `A` of size
`2n` has the form `U A Uᵀ = J₂ ⊗ D` for a unimodular `U` and positive integers `D` with
`D j ∣ D i` for `i ≤ j`. -/
theorem exists_mul_mul_transpose_eq_altDiagonal {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) (hA : Aᵀ = -A) (hdet : A.det ≠ 0) :
    ∃ (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) (D : Fin n → ℕ), IsUnit U.det ∧
      (∀ i, 0 < D i) ∧ (∀ i j, i ≤ j → D j ∣ D i) ∧
      U * A * Uᵀ = altDiagonal fun i => (D i : ℤ) := by
  let B : BilinForm ℤ (Fin n ⊕ Fin n → ℤ) := Matrix.toBilin' A
  have hBA : ∀ v w, B v w = v ⬝ᵥ A *ᵥ w := fun v w => Matrix.toBilin'_apply' A v w
  have hswap : ∀ v w, B v w = -B w v := fun v w => by
    rw [hBA, hBA, dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  have hB : B.IsAlt := fun v => by have := hswap v v; omega
  have hnd : ∀ v, (∀ w, B v w = 0) → v = 0 := fun v hv =>
    Matrix.eq_zero_of_mulVec_eq_zero hdet <| by
      funext i
      have := hv (Pi.single i 1)
      rwa [hswap, neg_eq_zero, hBA, single_one_dotProduct] at this
  obtain ⟨m, D, x, z, h⟩ := LinearMap.BilinForm.exists_isStandardFamily _ _ B rfl hB hnd
  have hmn : m = n := by
    have h1 := Module.finrank_eq_card_basis (h.basis)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h1
    omega
  subst hmn
  let e : Fin m ⊕ Fin m ≃ Fin m ⊕ Fin m := Equiv.sumCongr Fin.revPerm Fin.revPerm
  let b := (h.basis).reindex e.symm
  have hb : ∀ i, b i = Sum.elim x z (e i) := fun i => by
    rw [Basis.reindex_apply, Equiv.symm_symm, h.basis_apply]
  refine ⟨Matrix.of fun i => b i, fun i => D i.rev, ?_, fun i => h.pos _,
    fun i j hij => h.dvd _ _ (Fin.rev_le_rev.2 hij), ?_⟩
  · have h1 := (Pi.basisFun ℤ (Fin m ⊕ Fin m)).isUnit_det b
    rw [Basis.det_apply] at h1
    rwa [← det_transpose]
  · ext i j
    have h1 : (Matrix.of (fun i => b i) * A * (Matrix.of fun i => b i)ᵀ) i j = B (b i) (b j) := by
      rw [hBA, dotProduct_mulVec]
      rfl
    rw [h1, hb, hb]
    rcases i with i | i <;> rcases j with j | j
    · simpa [e, altDiagonal] using h.apply_x_x _ _
    · simp [e, altDiagonal, h.apply_x_z, diagonal_apply]
    · rw [hswap]
      simp only [e, altDiagonal, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl,
        Sum.elim_inr, h.apply_x_z, fromBlocks_apply₂₁]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · simpa [e, altDiagonal] using h.apply_z_z _ _

/-! ### Uniqueness -/

/-- The number of solutions of `d a = 0` in `ℤ/m`. -/
theorem card_mul_eq_zero (m d : ℕ) [NeZero m] :
    Nat.card {a : ZMod m // (d : ZMod m) * a = 0} = m.gcd d := by
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod m) d
  rw [Nat.card_zmod] at h
  rw [← h]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, nsmul_eq_mul])

/-- The number of solutions of `(J₂ ⊗ D) v = 0` over `ℤ/m`. -/
theorem card_altDiagonal_mulVec_eq_zero (m : ℕ) [NeZero m] (D : ι → ℕ) :
    Nat.card {v : ι ⊕ ι → ZMod m //
      (altDiagonal fun i => (D i : ℤ)).map (Int.cast : ℤ → ZMod m) *ᵥ v = 0} =
      (∏ i, m.gcd (D i)) ^ 2 := by
  have h : ∀ v : ι ⊕ ι → ZMod m,
      (altDiagonal fun i => (D i : ℤ)).map (Int.cast : ℤ → ZMod m) *ᵥ v = 0 ↔
        ∀ i, ((Sum.elim D D i : ℕ) : ZMod m) * v i = 0 := by
    intro v
    have e : (altDiagonal fun i => (D i : ℤ)).map (Int.cast : ℤ → ZMod m) =
        fromBlocks 0 (diagonal fun i => (D i : ZMod m)) (-diagonal fun i => (D i : ZMod m)) 0 := by
      rw [altDiagonal, fromBlocks_map]
      congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [hij]
    rw [e, fromBlocks_mulVec, funext_iff, Sum.forall, Sum.forall, and_comm]
    simp [mulVec_diagonal]
  rw [Nat.card_congr (Equiv.subtypeEquivRight h),
    Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i (a : ZMod m) =>
      ((Sum.elim D D i : ℕ) : ZMod m) * a = 0)), Nat.card_pi, Fintype.prod_sum_type, sq]
  simp only [Sum.elim_inl, Sum.elim_inr, card_mul_eq_zero]

/-- A divisor chain of positive integers is determined by the products of the greatest common
divisors with all integers. -/
theorem eq_of_prod_gcd_eq : ∀ {n : ℕ} {D D' : Fin n → ℕ}, (∀ i, 0 < D i) → (∀ i, 0 < D' i) →
    (∀ i j, i ≤ j → D j ∣ D i) → (∀ i j, i ≤ j → D' j ∣ D' i) →
    (∀ m, 0 < m → ∏ i, m.gcd (D i) = ∏ i, m.gcd (D' i)) → D = D' := by
  intro n
  induction n with
  | zero => intros; exact Subsingleton.elim _ _
  | succ n ih =>
    have key : ∀ {D D' : Fin (n + 1) → ℕ}, (∀ i, 0 < D i) → (∀ i, 0 < D' i) →
        (∀ i j, i ≤ j → D j ∣ D i) → (∀ i j, i ≤ j → D' j ∣ D' i) →
        (∀ m, 0 < m → ∏ i, m.gcd (D i) = ∏ i, m.gcd (D' i)) → D' 0 ∣ D 0 := by
      intro D D' h h' hc hc' hp
      have h1 := hp _ (h 0)
      have h2 := hp _ (Nat.mul_pos (h 0) (h' 0))
      have e1 : ∀ i, (D 0).gcd (D i) = D i := fun i => Nat.gcd_eq_right (hc 0 i (Fin.zero_le i))
      have e2 : ∀ i, (D 0 * D' 0).gcd (D i) = D i := fun i =>
        Nat.gcd_eq_right ((hc 0 i (Fin.zero_le i)).mul_right _)
      have e3 : ∀ i, (D 0 * D' 0).gcd (D' i) = D' i := fun i =>
        Nat.gcd_eq_right ((hc' 0 i (Fin.zero_le i)).mul_left _)
      simp only [e1] at h1
      simp only [e2, e3] at h2
      rw [h2] at h1
      by_contra hn
      refine absurd h1 (Finset.prod_lt_prod₀ (fun i _ => Nat.gcd_pos_of_pos_left _ (h 0))
        (fun i _ => Nat.gcd_le_right _ (h' i)) ⟨0, Finset.mem_univ _, ?_⟩).ne'
      exact lt_of_le_of_ne (Nat.gcd_le_right _ (h' 0)) fun he => hn (he ▸ Nat.gcd_dvd_left _ _)
    intro D D' h h' hc hc' hp
    have h0 : D 0 = D' 0 := Nat.dvd_antisymm
      (key h' h hc' hc fun m hm => (hp m hm).symm) (key h h' hc hc' hp)
    have ht := ih (D := fun i => D i.succ) (D' := fun i => D' i.succ) (fun i => h _)
      (fun i => h' _) (fun i j hij => hc _ _ (Fin.succ_le_succ_iff.2 hij))
      (fun i j hij => hc' _ _ (Fin.succ_le_succ_iff.2 hij)) fun m hm => by
        have := hp m hm
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, h0] at this
        exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left _ hm) this
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

/-- **Uniqueness of the standard form.** If `U (J₂ ⊗ D) Uᵀ = J₂ ⊗ D'` for a unimodular `U` and
two divisor chains, then `D = D'`. -/
theorem altDiagonal_unique {n : ℕ} {D D' : Fin n → ℕ} (h : ∀ i, 0 < D i) (h' : ∀ i, 0 < D' i)
    (hc : ∀ i j, i ≤ j → D j ∣ D i) (hc' : ∀ i j, i ≤ j → D' j ∣ D' i)
    {U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ} (hU : IsUnit U.det)
    (hUD : U * altDiagonal (fun i => (D i : ℤ)) * Uᵀ = altDiagonal fun i => (D' i : ℤ)) :
    D = D' := by
  refine eq_of_prod_gcd_eq h h' hc hc' fun m hm => ?_
  have : NeZero m := ⟨hm.ne'⟩
  refine Nat.pow_left_injective two_ne_zero ?_
  simp only
  rw [← card_altDiagonal_mulVec_eq_zero, ← card_altDiagonal_mulVec_eq_zero]
  let f := Int.castRingHom (ZMod m)
  have hV : IsUnit (U.map f) := by
    rw [isUnit_iff_isUnit_det]
    have := hU.map f
    rwa [RingHom.map_det] at this
  have hVt : IsUnit (U.map f)ᵀ := (isUnit_transpose _).2 hV
  have hmap : (altDiagonal fun i => (D' i : ℤ)).map f =
      U.map f * (altDiagonal fun i => (D i : ℤ)).map f * (U.map f)ᵀ := by
    rw [← hUD, Matrix.map_mul, Matrix.map_mul, transpose_map]
  refine (Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (mulVec_injective_of_isUnit hVt)))
    fun v => ?_)).symm
  change (altDiagonal fun i => (D' i : ℤ)).map f *ᵥ v = 0 ↔
    (altDiagonal fun i => (D i : ℤ)).map f *ᵥ ((U.map f)ᵀ *ᵥ v) = 0
  rw [hmap, ← mulVec_mulVec, ← mulVec_mulVec]
  exact ⟨fun h0 => mulVec_injective_of_isUnit hV (by rw [h0, mulVec_zero]),
    fun h0 => by rw [h0, mulVec_zero]⟩

end Matrix
