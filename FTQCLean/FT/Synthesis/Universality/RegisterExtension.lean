/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Universality.TensorFactor

/-!
# Universality on larger registers

If a set of gates is projectively universal on some sites, then its placements on a larger register
are, together with the scalar phases (`Universal.extension`; Theorem 9 of Aharonov and Ben-Or).
Without the phases this can fail (`placements_not_dense`).
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.GateDensity

noncomputable section

section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

/-!
## Commutators of edges
-/

theorem chain_edge (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (z : ℂ) :
    edge i j z * edge j k 1 - edge j k 1 * edge i j z = edge i k z := by
  simp [edge, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne,
    hij, Ne.symm hij, hjk, Ne.symm hjk, hik, Ne.symm hik]

theorem bracket_poles (h : i ≠ j) :
    edge i j 1 * edge i j Complex.I - edge i j Complex.I * edge i j 1 =
      (2 : ℝ) • poles i j Complex.I := by
  simp [edge, poles, sub_mul, mul_sub, add_mul, mul_add,
    Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, h, Ne.symm h, two_smul, ← Matrix.single_neg]
  abel

/-!
## Density from off-diagonal edges and scalar phases

Commutators supply every diagonal difference, also in dimensions
where the available reversible gates only permute with even parity.
-/

theorem AllEdges.poles (he : AllEdges K) (i j : N) :
    GateDensity.poles i j Complex.I ∈ lieAlgebra K := by
  by_cases h : i = j
  · simp [h, GateDensity.poles]
  have hd := tangent_bracket (he i j h 1) (he i j h Complex.I)
  rw [bracket_poles h] at hd
  have hl := (lieAlgebra K).smul_mem (2 : ℝ)⁻¹ hd
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hl

theorem AllEdges.unit_diagonal (he : AllEdges K) (hg : AllPhases K)
    (i : N) :
    Matrix.single i i Complex.I ∈ lieAlgebra K := by
  let : Nonempty N := ⟨i⟩
  have hs : ∑ j, GateDensity.poles i j Complex.I ∈ lieAlgebra K :=
    Submodule.sum_mem _ fun j _ => he.poles i j
  have hu : ∑ j : N, Matrix.single j j Complex.I = Complex.I • (1 : Mat) := by
    rw [← Matrix.sum_single_one, Finset.smul_sum]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [GateDensity.poles, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, hu] at hs
  have hx := (lieAlgebra K).add_mem hs (scalar_tangent hg)
  rw [sub_add_cancel, ← Nat.cast_smul_eq_nsmul ℝ] at hx
  have hw := (lieAlgebra K).smul_mem (Fintype.card N : ℝ)⁻¹ hx
  rwa [smul_smul, inv_mul_cancel₀ (by positivity : (Fintype.card N : ℝ) ≠ 0), one_smul] at hw

theorem AllEdges.full (he : AllEdges K) (hg : AllPhases K)
    {X : Mat} (hx : Xᴴ = -X) :
    X ∈ lieAlgebra K := by
  have hd : diagonal X.diag ∈ lieAlgebra K := by
    rw [← Matrix.sum_single_eq_diagonal]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hs : star (X.diag i) = -X.diag i := congrArg (fun M : Mat => M i i) hx
    rw [imaginary hs, ← Matrix.smul_single]
    exact (lieAlgebra K).smul_mem _ (he.unit_diagonal hg i)
  have ht := (lieAlgebra K).add_mem (he.off hx) hd
  rwa [sub_add_cancel] at ht

theorem AllEdges.dense (he : AllEdges K) (hg : AllPhases K) :
    Dense (K : Set Un) :=
  dense_of_tangent (fun _ h => he.full hg h)

end

section

variable {I A C Q : Type}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype Q] [DecidableEq Q]

local notation "Wd" => I → Q
local notation "M₁" => Matrix (I → Q) (I → Q) ℂ
local notation "U₁" => Matrix.unitaryGroup (I → Q) ℂ
local notation "U₀" => Matrix.unitaryGroup (A → Q) ℂ

variable {K : Subgroup (Matrix.unitaryGroup (I → Q) ℂ)} {i j : I} {x y : I → Q}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

/-!
## Local directions in the product basis

An off-diagonal on a single site acts identically in every context.
A diagonal on two sites will distinguish those contexts.
-/

omit [Fintype I] [Fintype Q] [DecidableEq I] [DecidableEq Q] in
section

def Away (i : I) (x y : I → Q) : Prop := ∀ j, j ≠ i → x j = y j

theorem Away.reverse (h : Away i x y) : Away i y x :=
  fun j hj => (h j hj).symm

theorem Away.same (h : Away i x y) (he : x i = y i) : x = y := by
  classical
  ext j
  by_cases hj : j = i
  · rwa [hj]
  exact h j hj

end

omit [Fintype I] [Fintype Q] [DecidableEq I] in
section

def site (i : I) (a b : Q) (z : ℂ) : M₁ := by
  classical
  exact Matrix.of fun x y => if Away i x y then edge a b z (x i) (y i) else 0

theorem site_entry (i : I) (a b : Q) (z : ℂ) (x y : I → Q) [Decidable (Away i x y)] :
    site i a b z x y = if Away i x y then edge a b z (x i) (y i) else 0 := by
  unfold site
  split <;> simp_all

theorem site_skew (i : I) (a b : Q) (z : ℂ) : (site i a b z)ᴴ = -site i a b z := by
  classical
  have he : (edge a b z)ᴴ = -edge a b z := by
    simp [edge, Matrix.conjTranspose_single]
  ext x y
  rw [Matrix.conjTranspose_apply, site_entry, Matrix.neg_apply, site_entry]
  by_cases h : Away i x y
  · rw [ite_eq_left h, ite_eq_left h.reverse]
    exact congrArg (fun M : Matrix Q Q ℂ => M (x i) (y i)) he
  rw [ite_eq_right h, ite_eq_right (fun t => h t.reverse), star_zero, neg_zero]

end

def markPair (i j : I) (a b : Q) (x : I → Q) : ℂ :=
  if x i = a ∧ x j = b then Complex.I else 0

omit [Fintype Q] [DecidableEq I] in
theorem markPair_skew (i j : I) (a b : Q) :
    (diagonal (markPair i j a b))ᴴ = -diagonal (markPair i j a b) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_neg]
  congr 1
  funext x
  by_cases h : x i = a ∧ x j = b <;> simp [markPair, h]

/-!
## Selecting the context of one matrix edge

At each step an available two-site diagonal erases all surviving
contexts that disagree at one more spectator. The bracket also
rotates the selected entry by an explicitly compensated factor.
-/

structure SiteBasis (K : Subgroup U₁) : Prop where
  first : ∀ i a b z, site i a b z ∈ lieAlgebra K
  second : ∀ i j, j ≠ i → ∀ a b, diagonal (markPair i j a b) ∈ lieAlgebra K

def Agrees (S : Finset I) (i : I) (x y : I → Q) (M : M₁) : Prop :=
  ∀ u v : I → Q, M u v ≠ 0 →
    Away i u v ∧ ((x i = u i ∧ y i = v i) ∨ (y i = u i ∧ x i = v i)) ∧
      ∀ j ∈ S, u j = x j

omit [Fintype I] [Fintype Q] [DecidableEq I] in
theorem site_agrees (x y : I → Q) (i : I) (z : ℂ) :
    Agrees ∅ i x y (site i (x i) (y i) z) := by
  classical
  intro u v h
  rw [site_entry] at h
  split at h
  next ha =>
    refine ⟨ha, ?_, by simp⟩
    by_contra he
    rw [not_or] at he
    simp [edge, he.1, he.2] at h
  exact (h rfl).elim

theorem SiteBasis.restrict (h : SiteBasis K) (ha : Away i x y) (hne : x i ≠ y i)
    (S : Finset I) (hs : i ∉ S) (z : ℂ) :
    ∃ M ∈ lieAlgebra K, M x y = z ∧ Agrees S i x y M := by
  classical
  induction S using Finset.induction_on generalizing z with
  | empty =>
    refine ⟨_, h.first i (x i) (y i) z, ?_, site_agrees x y i z⟩
    rw [site_entry, ite_eq_left ha]
    simp [edge, hne]
  | @insert j S _ ih =>
    have hj : j ≠ i := by rintro rfl; simp at hs
    obtain ⟨M, hm, he, hv⟩ := ih (fun hi => hs (mem_insert_of_mem hi)) (-Complex.I * z)
    refine ⟨_, tangent_bracket (h.second i j hj (x i) (x j)) hm, ?_, ?_⟩
    · rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, he]
      simp [markPair, hne.symm, ← mul_assoc]
    intro u v huv
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at huv
    obtain ⟨ht, hw, hw'⟩ := hv u v (by intro e; simp [e] at huv)
    refine ⟨ht, hw, fun l hl => ?_⟩
    rcases mem_insert.mp hl with h₁ | hl
    · subst l
      by_contra h'
      have hv' : v j ≠ x j := by rwa [← ht j hj]
      simp [markPair, h', hv'] at huv
    exact hw' l hl

/-!
## Connectivity of the register basis

Two pure basis states differing in many symbols are joined by
single-symbol updates. Taking a bracket along the path gives
the entire complex off-diagonal plane for the two endpoints.
-/

theorem SiteBasis.adjacent (h : SiteBasis K) (ha : Away i x y)
    (hne : x ≠ y) (z : ℂ) : edge x y z ∈ lieAlgebra K := by
  obtain ⟨M, hm, he, hu⟩ := h.restrict ha (fun e => hne (ha.same e))
    (univ.erase i) (notMem_erase _ _) z
  have hm' : M = edge x y (M x y) := by
    apply edge_eq hne (mem_lieAlgebra_iff.mp hm).1
    intro u v hx hy
    by_contra hv
    obtain ⟨ht, hw, h₀⟩ := hu u v hv
    have e : Away i u x := fun j hj => h₀ j (mem_erase_of_ne_of_mem hj (mem_univ _))
    have e' : Away i v x := fun j hj => (ht j hj).symm.trans (e j hj)
    have d : Away i u y := fun j hj => (e j hj).trans (ha j hj)
    have d' : Away i v y := fun j hj => (e' j hj).trans (ha j hj)
    rcases hw with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
    · exact hx ⟨e.reverse.same hu', d'.reverse.same hv'⟩
    exact hy ⟨d.reverse.same hu', e'.reverse.same hv'⟩
  rw [he] at hm'
  exact hm' ▸ hm

theorem SiteBasis.connected (h : SiteBasis K) (S : Finset I)
    (ha : ∀ j ∉ S, x j = y j) (hne : x ≠ y) (z : ℂ) :
    edge x y z ∈ lieAlgebra K := by
  induction S using Finset.induction_on generalizing x z with
  | empty => exact (hne (funext fun j => ha j (notMem_empty _))).elim
  | @insert i S _ ih =>
    let w := Function.update x i (y i)
    have ht : Away i x w := by
      intro j hj
      simp [w, hj]
    have hs : ∀ j ∉ S, w j = y j := by
      intro j hj
      by_cases hji : j = i
      · simp [w, hji]
      exact (ht j hji).symm.trans (ha j (by simp [hji, hj]))
    by_cases hw : w = y
    · exact h.adjacent (hw ▸ ht) hne z
    by_cases hx : x = w
    · exact hx.symm ▸ ih hs hw z
    rw [← chain_edge hx hw hne]
    exact tangent_bracket (h.adjacent ht hx z) (ih hs hw 1)

theorem SiteBasis.edges (h : SiteBasis K) : AllEdges K :=
  fun _ _ hne z => h.connected univ (by simp) hne z

theorem SiteBasis.dense (h : SiteBasis K) (hp : AllPhases K) :
    Dense (K : Set U₁) := h.edges.dense hp

/-!
## Explicit placement of a gate on a subregister

The complement has the identity channel. Matrix entries are expressed
on the original product basis after routing.
-/

section

variable (e : I ≃ A ⊕ C)

def cut (Q : Type) (e : I ≃ A ⊕ C) : (I → Q) ≃ (A → Q) × (C → Q) :=
  (Equiv.arrowCongr e (Equiv.refl Q)).trans (Equiv.sumArrowEquivProdArrow A C Q)

omit [Fintype I] [Fintype A] [Fintype C] [Fintype Q] [DecidableEq I] [DecidableEq A]
  [DecidableEq C] [DecidableEq Q] in
theorem away_cut (a : A) (x y : I → Q) :
    Away (e.symm (.inl a)) x y ↔
      Away a (cut Q e x).1 (cut Q e y).1 ∧ (cut Q e x).2 = (cut Q e y).2 := by
  constructor
  · intro h
    exact ⟨fun b hb => h (e.symm (.inl b)) (e.symm.injective.ne (by simp [hb])),
      funext fun c => h (e.symm (.inr c)) (e.symm.injective.ne (by simp))⟩
  rintro ⟨h, h'⟩ k hk
  obtain ⟨b | c, rfl⟩ := e.symm.surjective k
  · exact h b (by rintro rfl; exact hk rfl)
  exact congrFun h' c

theorem factor_site (a : A) (b c : Q) (z : ℂ) :
    factor (cut Q e) (site a b c z) = site (e.symm (.inl a)) b c z := by
  classical
  ext x y
  rw [factor_entry, site_entry, site_entry]
  split_ifs <;> first | rfl | exfalso; grind [away_cut]

theorem factor_mark (a b : A) (r s : Q) :
    factor (cut Q e) (diagonal (markPair a b r s)) =
      diagonal (markPair (e.symm (.inl a)) (e.symm (.inl b)) r s) := by
  ext x y
  rw [factor_entry, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    rfl
  rw [ite_eq_right h]
  split
  next hc =>
    exact ite_eq_right (fun ha => h ((cut Q e).injective (Prod.ext ha hc)))
  rfl

end

/-!
## Projective universality on larger registers

Aharonov and Ben-Or, Section 6, Theorem 9 with the phase convention
of Definition 19. All placements are allowed and no ancillary
register is used to establish density on this enlarged space.
-/

section

def placements (I C : Type) [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (S : Set U₀) : Set (Matrix.unitaryGroup (I → Q) ℂ) :=
  {g | ∃ (e : I ≃ A ⊕ C) (h : U₀), h ∈ S ∧ located (cut Q e) h = g}

variable {S : Set (Matrix.unitaryGroup (A → Q) ℂ)}

theorem Universal.placed (hs : Universal S)
    (hh : placements I C S ⊆ (K : Set U₁)) (hp : AllPhases K)
    (e : I ≃ A ⊕ C) {X : Matrix (A → Q) (A → Q) ℂ} (hx : Xᴴ = -X) :
    factor (cut Q e) X ∈ lieAlgebra K :=
  hs.tangent _ hp (fun g hg => hh ⟨e, g, hg, rfl⟩) hx

theorem Universal.sites [Nontrivial A] (hs : Universal S) (r : I ≃ A ⊕ C)
    (hh : placements I C S ⊆ (K : Set U₁)) (hp : AllPhases K) : SiteBasis K := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  constructor
  · intro i u v z
    let e := r.trans (Equiv.swap (r i) (.inl a))
    have he : e.symm (.inl a) = i := e.symm_apply_eq.mpr (Equiv.swap_apply_left _ _).symm
    have h := hs.placed hh hp e (site_skew a u v z)
    rwa [factor_site, he] at h
  intro i j hji u v
  obtain ⟨π, ha, hb⟩ := ordered_pair (r.injective.ne hji.symm)
    (show (Sum.inl a : A ⊕ C) ≠ .inl b by simp [hab])
  let e := r.trans π
  have ei : e.symm (.inl a) = i := e.symm_apply_eq.mpr ha.symm
  have ej : e.symm (.inl b) = j := e.symm_apply_eq.mpr hb.symm
  have h := hs.placed hh hp e (markPair_skew a b u v)
  rwa [factor_mark, ei, ej] at h

theorem Universal.extension [Nontrivial A] (hs : Universal S) (r : I ≃ A ⊕ C) :
    Universal (placements I C S) := by
  constructor
  · rintro _ ⟨e, g, hg, rfl⟩
    exact ⟨e, g⁻¹, hs.inverse g hg, map_inv _ _⟩
  let H := Subgroup.closure (placements I C S ∪ ScalarSet (I → Q))
  have hp : AllPhases H := fun _ h => Subgroup.subset_closure (.inr h)
  have hh : placements I C S ⊆ (H : Set U₁) :=
    fun _ h => Subgroup.subset_closure (.inl h)
  exact (hs.sites r hh hp).dense hp

end

end

/-!
## Why Theorem 9 needs the scalar phases from Definition 19

Changing the local representatives preserves projective universality.
Every placement then has determinant one even on a larger register.
A sign change on exactly one basis state is outside the closure.
-/

section

variable {I A C Q : Type}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype Q] [DecidableEq Q]

local notation "Wd" => I → Q
local notation "M₁" => Matrix (I → Q) (I → Q) ℂ
local notation "U₁" => Matrix.unitaryGroup (I → Q) ℂ
local notation "U₀" => Matrix.unitaryGroup (A → Q) ℂ

variable {K : Subgroup (Matrix.unitaryGroup (I → Q) ℂ)} {i j : I} {x y : I → Q}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

variable [Nonempty Q] {S : Set (Matrix.unitaryGroup (A → Q) ℂ)}

theorem placed_det (g : U₁) (hg : g ∈ placements I C (representatives S)) :
    (g : M₁).det = 1 := by
  obtain ⟨e, u, hu, rfl⟩ := hg
  change (((u.val ⊗ₖ (1 : Matrix (C → Q) (C → Q) ℂ))).submatrix
    (cut Q e) (cut Q e)).det = _
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, representatives_det _ hu,
    Matrix.det_one, one_pow, one_pow, one_mul]

theorem placements_not_dense (I C : Type) [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (S : Set U₀) :
    ¬Dense (Subgroup.closure (placements I C (representatives S)) :
      Set (Matrix.unitaryGroup (I → Q) ℂ)) := by
  let J := Matrix.unitaryGroup (I → Q) ℂ
  let G := Subgroup.closure (placements I C (representatives S))
  have h (g : J) (hg : g ∈ G) : g.val.det = 1 := by
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact placed_det g hg
    | one => exact Matrix.det_one
    | mul a b _ _ ha hb => rw [Submonoid.coe_mul, Matrix.det_mul, ha, hb, one_mul]
    | inv a _ ha => rw [coe_inv', Matrix.det_conjTranspose, ha, star_one]
  have hc : IsClosed {g : J | g.val.det = 1} :=
    isClosed_eq continuous_subtypeVal.matrix_det continuous_const
  let i : I → Q := Classical.arbitrary _
  let V := axis i (-1) (by simp)
  intro hd
  have hv : V.val.det = 1 := closure_minimal (fun _ hg => h _ hg) hc (hd V)
  change (diagonal (mark i (-1))).det = 1 at hv
  rw [Matrix.det_diagonal, Finset.prod_eq_single i] at hv
  · norm_num [mark] at hv
  · intro j _ hj
    simp [mark, hj]
  simp

end

end

end FTQCLean.GateDensity
