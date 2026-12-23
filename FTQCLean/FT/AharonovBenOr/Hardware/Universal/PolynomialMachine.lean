/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.Compiler
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.RepeatedInput

/-!
# Universal synthesis on the polynomial machine

Projective universality on larger registers, and synthesis of arbitrary channels on the polynomial
machine over the field of 17 elements.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

/-!
## Commutators of tangent directions

Differentiating conjugation keeps the new direction inside the real
submodule. This proof works even if the generated subgroup is not closed.
-/

theorem tangent_bracket {X Y : Mat} (hx : X ∈ lieAlgebra K) (hy : Y ∈ lieAlgebra K) :
    X * Y - Y * X ∈ lieAlgebra K := by
  have _ : CompleteSpace Mat := FiniteDimensional.completeSpace ℂ Mat
  let u : Mat → ℝ → Mat := fun Z t => NormedSpace.exp (t • Z)
  have hu (Z : Mat) : HasDerivAt (u Z) Z 0 := by
    simpa [u, NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) Z 0
  let f : ℝ → Mat := fun t => u X t * Y * u (-X) t
  have hf : HasDerivAt f (X * Y - Y * X) 0 := by
    simpa [f, u, Pi.mul_def, NormedSpace.exp_zero, sub_eq_add_neg] using!
      ((hu X).mul_const Y).mul (hu (-X))
  have hm (t : ℝ) : f t ∈ lieAlgebra K := by
    obtain ⟨hs, h⟩ := mem_lieAlgebra_iff.mp hx
    obtain ⟨g, hg, e⟩ := h t
    have h' := conj_mem_lieAlgebra hg hy
    rw [e, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hs] at h'
    exact h'
  exact (lieAlgebra K).isClosed_of_finiteDimensional.mem_of_tendsto hf.tendsto_slope_zero
    (Filter.Eventually.of_forall fun t =>
      (lieAlgebra K).smul_mem _ ((lieAlgebra K).sub_mem (hm _) (hm _)))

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
    PolynomialDensity.poles i j Complex.I ∈ lieAlgebra K := by
  by_cases h : i = j
  · simp [h, PolynomialDensity.poles]
  have hd := tangent_bracket (he i j h 1) (he i j h Complex.I)
  rw [bracket_poles h] at hd
  have hl := (lieAlgebra K).smul_mem (2 : ℝ)⁻¹ hd
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hl

theorem AllEdges.unit_diagonal (he : AllEdges K) (hg : AllPhases K)
    (i : N) :
    Matrix.single i i Complex.I ∈ lieAlgebra K := by
  let : Nonempty N := ⟨i⟩
  have hs : ∑ j, PolynomialDensity.poles i j Complex.I ∈ lieAlgebra K :=
    Submodule.sum_mem _ fun j _ => he.poles i j
  have hu : ∑ j : N, Matrix.single j j Complex.I = Complex.I • (1 : Mat) := by
    rw [← Matrix.sum_single_one, Finset.smul_sum]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [PolynomialDensity.poles, Finset.sum_sub_distrib, Finset.sum_const,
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

end

end FTQCLean.AharonovBenOr.PolynomialDensity

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

section

open PolynomialDensity

/-!
## Native realization of the universal generators

The two directions of every generator have concrete programs,
including all waits, scratch allocation and final discards.
-/

section

variable {L : Layout (fieldPorts p) X} [Occupied L] [DecidableEq X]

def axisProgram (L : Layout Σp X) [Occupied L] (i : X) (b : κ) : Program G₁ L L :=
  selectPhase L (Equiv.swap (i, 0) (i, 1)) b

theorem axis_line (i : X) (b : κ) :
    (axisProgram L i b).Line (diagonal (mark i (QuditPauli.phaseChar p b))) := by
  unfold axisProgram
  convert select_phase_line L (Equiv.swap (i, 0) (i, 1)) b using 2
  funext x
  by_cases h : x = i
  · simp [digitPhase, mark, h]
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp [h])]
  simp [digitPhase, mark, h, AddChar.map_zero_eq_one]

theorem phase_star (i : X) (b : κ) :
    (diagonal (mark i (QuditPauli.phaseChar p b)))ᴴ =
      diagonal (mark i (QuditPauli.phaseChar p (-b))) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  by_cases hx : x = i <;> simp [mark, hx, GenPauli.star_addChar]

theorem forward_star (e : Equiv.Perm X) : (forwardMatrix e)ᴴ = forwardMatrix e.symm := by
  ext x y
  rw [Matrix.conjTranspose_apply, fwd, fwd]
  simp [Equiv.eq_symm_apply, eq_comm]

theorem field_fourier_time (a : κˣ) : (fourier a).time = 1 := rfl

theorem weighted_star (a : κˣ) : (weightedFourier p a)ᴴ = weightedFourier p (-a) := by
  ext x y
  rw [weightedFourier_adjoint_apply, weightedFourier_apply, Units.val_neg, neg_mul, mul_neg]

local instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

local notation "Q₁" => ZMod 17
local notation "G₁₇" => polynomialAlphabet 17
local notation "XQ" => X × ZMod 17
local notation "UQ" => Matrix.unitaryGroup (X × ZMod 17) ℂ
local notation "MQ" => Matrix (X × ZMod 17) (X × ZMod 17) ℂ

variable [Fintype X] (L : Layout (fieldPorts 17) X) [Occupied L]

local notation "Wide" => L.pair (cell 17)

theorem generator_line (v : UQ) (hv : v ∈ gates X) :
    ∃ P : Program G₁₇ Wide Wide, P.Line (v : MQ) := by
  rcases hv with (⟨e | i | t, rfl⟩ | ⟨e | i | t, rfl⟩)
  · exact ⟨_, reversible_line Wide e⟩
  · exact ⟨_, axis_line i (1 : Q₁)⟩
  · exact ⟨_, ((hold_exact L).par (fourier_matrix (p := 17) 1) (hold_time L)).line⟩
  · change ∃ P : Program G₁₇ Wide Wide, P.Line (forwardMatrix e)ᴴ
    rw [forward_star]
    exact ⟨_, reversible_line Wide e.symm⟩
  · change ∃ P : Program G₁₇ Wide Wide,
      P.Line (diagonal (mark i (QuditPauli.phaseChar 17 1)))ᴴ
    rw [phase_star]
    exact ⟨_, axis_line i (-1 : Q₁)⟩
  change ∃ P : Program G₁₇ Wide Wide,
    P.Line ((1 : Matrix X X ℂ) ⊗ₖ weightedFourier 17 1)ᴴ
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, weighted_star]
  have ht := (hold_time L).trans (field_fourier_time (p := 17) (-1)).symm
  exact ⟨_, ((hold_exact L).par (fourier_matrix (p := 17) (-1)) ht).line⟩

end

/-!
## Synthesis from the installed polynomial machinery

The required gate set is derived from the actual local alphabet,
including fresh preparations and trace. The extra digit is still
an exposed port at this stage.
-/

section

attribute [local instance] prime17

local notation "Q₁" => ZMod 17
local notation "G₁₇" => polynomialAlphabet 17
local notation "XQ" => X × ZMod 17
local notation "UQ" => Matrix.unitaryGroup (X × ZMod 17) ℂ
local notation "MQ" => Matrix (X × ZMod 17) (X × ZMod 17) ℂ

variable [Fintype X] [DecidableEq X] (L : Layout (fieldPorts 17) X) [Occupied L]

local notation "Wide" => L.pair (cell 17)

theorem extended_synthesis [Nontrivial X] : Program.Synthesis G₁₇ Wide := by
  have h : Program.Available G₁₇ Wide (insert 1 (gates X)) := by
    rintro v (rfl | hv)
    · exact ⟨hold Wide, (hold_exact Wide).line⟩
    exact generator_line L v hv
  exact h.synthesis gates_finite gates_universal

end

end

/-!
## The exact workspace release channel

The trace-preserving condition fixes the multiplicity of each
basis bra. This proof uses the implemented readout and therefore
also verifies the channel on off-diagonal inputs.
-/

section

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem sum_labels [Fintype I] (v : I → Y)
    (h : ∀ y, ∑ i, (if y = v i then (1 : ℂ) else 0) = 1) (f : Y → ℂ) :
    ∑ i, f (v i) = ∑ y, f y := by
  calc
    _ = ∑ i, ∑ y, (if y = v i then (1 : ℂ) else 0) * f y := by simp
    _ = ∑ y, (∑ i, (if y = v i then (1 : ℂ) else 0)) * f y := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [h, one_mul]

theorem trace_family (x : X) (K : KrausFamily (X × Y) X) (hk : K.IsTP)
    (h : ∀ i, ∃ y, K.op i = selectRow X y) :
    K.map = (KrausFamily.traceRight X Y).map := by
  choose v hv using h
  have he (i : K.Index) :
      K.op i = (basisInclusion (Function.Embedding.sectL X (v i)))ᴴ := by
    rw [hv]
    ext j ⟨k, l⟩
    simp [selectRow, Matrix.basisInclusion, Matrix.one_apply, eq_comm]
  have hc (y : Y) : ∑ i, (if y = v i then (1 : ℂ) else 0) = 1 := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect] at hk
    have hh := congrArg (fun A => A (x, y) (x, y)) hk
    simp only [Matrix.sum_apply, Matrix.one_apply_eq] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro i _
    by_cases hy : y = v i <;>
      simp [hv, selectRow, Matrix.mul_apply, hy, eq_comm]
  apply LinearMap.ext
  intro A
  rw [KrausFamily.map_traceRight, KrausFamily.map_apply]
  ext i j
  simp only [Matrix.sum_apply, he, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_basisInclusion_apply, Matrix.conjTranspose_basisInclusion_mul_apply,
    Matrix.partialTraceRight_apply]
  exact sum_labels v hc fun y => A (i, y) (j, y)

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  [Occupied L] [Occupied M]

theorem trace_channel :
    (release L M).channel.map = (KrausFamily.traceRight X Y).map :=
  trace_family (origin L) _ (release L M).channel_tp fun i =>
    release_matrix L M ((release L M).channel_act i)

omit [Fintype Y] in
theorem allocate_channel :
    (allocate L M).channel.map =
      (KrausFamily.embed (Function.Embedding.sectL X (origin M))).map := by
  let := Fintype.ofEquiv _ M.unpack
  let : Nonempty X := ⟨origin L⟩
  let e := Function.Embedding.sectL X (origin M)
  have hh : (allocate L M).Exact (basisInclusion e) := by
    intro A ha
    rw [allocate_matrix _ _ _ ha]
    ext x y
    rw [columnsOf, Matrix.of_apply, Matrix.basisInclusion, Matrix.submatrix_apply,
      Matrix.one_apply]
    rfl
  exact hh.line.channel (basisInclusion_isIsometry _)

end

/-!
## Fresh work even for a gate with no incoming register

For an empty data bus, route just the new work register. No
fictitious wait or nonempty input is needed.
-/

section

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y) [Occupied M]

theorem unique_empty [IsEmpty L.ports] (x : X) : origin L = x := by
  apply L.unpack.symm.injective
  exact funext fun i => isEmptyElim i

def vacant [IsEmpty L.ports] : Wiring L ∅ₚ where
  ports := ⟨fun x => Empty.elim x, fun i => isEmptyElim i, fun x => Empty.elim x,
    fun i => isEmptyElim i⟩
  basis := ⟨fun _ => (), fun _ => origin L, unique_empty L, fun _ => rfl⟩
  law _ i := Empty.elim i

def skipVacant [IsEmpty L.ports] : Wiring (L.pair M) M :=
  ((vacant L).pair (Wiring.refl M)).trans (Wiring.addLeft M).symm

def reserve : Program G₁ L (L.pair M) := by
  classical
  exact if h : Nonempty L.ports then
    letI : Occupied L := ⟨h⟩
    allocate L M
  else
    letI : IsEmpty L.ports := not_nonempty_iff.mp h
    (load M).route (vacant L) (skipVacant L M)

def returnWork : Program G₁ (L.pair M) L := by
  classical
  exact if h : Nonempty L.ports then
    letI : Occupied L := ⟨h⟩
    release L M
  else
    letI : IsEmpty L.ports := not_nonempty_iff.mp h
    (unload M).route (skipVacant L M) (vacant L)

variable [DecidableEq X] [DecidableEq Y]

theorem reserve_exact :
    (reserve L M).Exact (columnsOf fun x => (x, origin M)) := by
  rw [reserve]
  split
  · rename_i h
    let : Occupied L := ⟨h⟩
    exact allocate_matrix L M
  rename_i h
  let : IsEmpty L.ports := not_nonempty_iff.mp h
  intro A ha
  rw [(load_exact M).route _ _ _ ha]
  ext ⟨x, y⟩ z
  change (if y = origin M then (1 : ℂ) else 0) = _
  have hx := (unique_empty L x).symm.trans (unique_empty L z)
  simp [columnsOf, hx]

theorem return_row {A : Matrix X (X × Y) ℂ} (ha : (returnWork L M).act 0 A) :
    ∃ y, A = selectRow X y := by
  rw [returnWork] at ha
  split at ha
  · rename_i h
    let : Occupied L := ⟨h⟩
    exact release_matrix L M ha
  rename_i h
  let : IsEmpty L.ports := not_nonempty_iff.mp h
  obtain ⟨T, ht, rfl⟩ := Program.route_act ha
  obtain ⟨y, rfl⟩ := unload_row M ht
  refine ⟨y, ?_⟩
  ext x ⟨z, u⟩
  change (if y = u then (1 : ℂ) else 0) = _
  have hx := (unique_empty L x).symm.trans (unique_empty L z)
  simp [selectRow, hx]

theorem return_channel [Fintype X] [Fintype Y] :
    (returnWork L M).channel.map = (KrausFamily.traceRight X Y).map :=
  trace_family (origin L) _ (returnWork L M).channel_tp fun i =>
    return_row L M ((returnWork L M).channel_act i)

end

section

attribute [local instance] prime17

local notation "Q₁" => ZMod 17
local notation "G₁₇" => polynomialAlphabet 17

/-!
## Universal approximation on the requested data register

The extra field digit is internal. Both its preparation and its
release are charged to the implementing program.
-/

section

variable [Fintype X] [DecidableEq X] (L : Layout (fieldPorts 17) X) [Occupied L]

include L in
omit [Fintype X] [DecidableEq X] in
theorem two_words : Nontrivial X := by
  obtain ⟨i⟩ := Occupied.site (L := L)
  refine ⟨L.unpack (fun _ => (0 : Q₁)), L.unpack (fun _ => (1 : Q₁)), fun h => ?_⟩
  exact (zero_ne_one : (0 : Q₁) ≠ 1) (congrFun (L.unpack.injective h) i)

theorem synthesize : Program.Synthesis G₁₇ L := by
  let := two_words L
  exact (extended_synthesis L).shrink (allocate L (cell 17)) (release L (cell 17))
    (basisInclusion_isIsometry (Function.Embedding.sectL X (origin (cell 17))))
    (allocate_channel L (cell 17)) (trace_channel L (cell 17)) (0 : Q₁)

theorem compile_unitary :
    ∃ w d : ℕ, 0 < w ∧ ∀ U : Matrix.unitaryGroup X ℂ,
      Program.Achieves G₁₇ L L w d (KrausFamily.single (U : Matrix X X ℂ)).map :=
  synthesize L

end

section

local notation "F₁" => fieldPorts 17

variable (L : Layout (fieldPorts 17) X) (M : Layout (fieldPorts 17) Y)

/-!
## Routing a prescribed physical dilation workspace

A single active allocation tick installs an arbitrary input and
blanks the output and work registers. The initial register can be
empty.
-/

section

abbrev rightOccupied (E : Layout F₁ Z) [Occupied E] : Occupied (L.pair E) :=
  ⟨(Occupied.site (L := E)).map Sum.inr⟩

variable (E : Layout (fieldPorts 17) Z) [Occupied E]

def interchange : Wiring (M.pair (L.pair E)) (L.pair (M.pair E)) :=
  (Wiring.assoc M L E).symm.trans
    (((Wiring.flip M L).pair (Wiring.refl E)).trans (Wiring.assoc L M E))

def enter : Program G₁₇ L (M.pair (L.pair E)) :=
  letI := rightOccupied M E
  (reserve L (M.pair E)).route (Wiring.refl L) (interchange L M E)

def inset : X ↪ Y × (X × Z) :=
  (Function.Embedding.sectL X (origin (M.pair E))).trans
    (interchange L M E).basis.symm.toEmbedding

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem enter_exact : (enter L M E).Exact (basisInclusion (inset L M E)) := by
  let := rightOccupied M E
  intro A ha
  unfold enter at ha
  rw [(reserve_exact L (M.pair E)).route _ _ _ ha]
  ext x y
  rw [Matrix.submatrix_apply, columnsOf, Matrix.of_apply, basisInclusion,
    Matrix.submatrix_apply, Matrix.one_apply]
  change (if (interchange L M E).basis x = (y, origin (M.pair E)) then (1 : ℂ) else 0) =
    if x = (interchange L M E).basis.symm (y, origin (M.pair E)) then 1 else 0
  simp only [Equiv.eq_symm_apply]

include L in
omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem environment_code (I : Type) :
    Nonempty (I ↪ X × (Option I → Q₁)) := by
  classical
  refine ⟨⟨fun i => (origin L, fun j => if j = some i then 1 else 0), ?_⟩⟩
  intro x y h
  have he := congrFun (Prod.mk.inj h).2 (some x)
  by_contra hn
  simp [hn] at he

end

/-!
## A polylogarithmic source compiler for any finite channel

The constants depend only on the two data layouts. There is no
gate-set assumption on the source channel, and no bound on the
number of Kraus operators in its presentation.
-/

section

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem compile_channel :
    ∃ w d : ℕ, 0 < w ∧ ∀ T : KrausFamily X Y, T.IsTP →
      Program.Achieves G₁₇ L M w d T.map := by
  let E := registers 17 (Option (Y × X))
  let hx : Nonempty X := ⟨origin L⟩
  let hm := rightOccupied L E
  let hn := rightOccupied M (L.pair E)
  let P := enter L M E
  let R := returnWork M (L.pair E)
  obtain ⟨w, d, hw, hh⟩ := (synthesize (M.pair (L.pair E))).dilate P R
  refine ⟨w, d, hw, fun K hk => ?_⟩
  obtain ⟨T, ht, he, ⟨i⟩⟩ := Program.bounded_environment K hk
  obtain ⟨j⟩ := environment_code L (Y × X)
  have ha : (basisInclusion (inset L M E))ᴴ * basisInclusion (inset L M E) = 1 :=
    basisInclusion_isIsometry _
  obtain ⟨U, hu⟩ := Program.realizes_environment P R ha
    ((enter_exact L M E).line.channel ha)
    (return_channel M (L.pair E)) T ht (i.trans j)
  rw [← he, ← hu]
  exact hh U

end

end

end

end

end FTQCLean.AharonovBenOr.PolynomialMachine

/-!
## Clocked replacement by actual field gates

A one-step hold is installed on every external wire during padding.
The work and duration estimates hold across the entire source alphabet.
-/

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

attribute [local instance] PolynomialMachine.prime17

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

theorem machine_complete : Script.Complete G₁ := by
  refine Script.complete_of_programs ?_ ?_
  · intro A ha
    let L := Script.bus Q₁ A
    let : Occupied L := ⟨ha⟩
    let : Nonempty (fieldPorts 17).Carrier := ⟨(0 : ZMod 17)⟩
    exact ⟨_, Script.pulse_of_line (hold L) (hold_time L) (hold_exact L).line⟩
  intro A B
  exact compile_channel (Script.bus Q₁ A) (Script.bus Q₁ B)

theorem machine_library {F : Alphabet (fieldPorts 17)} (h : F.Bounded b) :
    ∃ w d, 0 < w ∧ Script.Library F G₁ w d :=
  machine_complete.library h

end

end FTQCLean.AharonovBenOr.LevelReduction

/-!
## Universal source circuits on the field-17 machine

The size and space constants depend only on the source arity bound.
The two positive thresholds are independent of that bound. The same
translation handles every input, reported observable and noise realization.
-/

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

local instance cp13Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

theorem universal_source (b : ℕ) :
    0 < sourceRate ∧ 0 < sourceLimit ∧
    ∃ w d : ℕ, 0 < w ∧
      ∀ (K : Alphabet (fieldPorts 17)), K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (I : Ports) (v : Net G₁ I A B) (r : ℕ),
        Entrance.Simulation sourceBook sourceLoader sourceDecoder u v w d
          frame.machineTime synchronized.capacity r sourceRate sourceLimit ε := by
  obtain ⟨w, d, hw, h⟩ := machine_complete.libraries b
  refine ⟨sourceRate_pos, sourceLimit_pos, w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε hp
  have he : 0 < min ε 1 := lt_min hp zero_lt_one
  obtain ⟨I, v, hv⟩ := Entrance.translate (h K hk) u ht he
  obtain ⟨hc, _, hj⟩ := frame.full_stochastic positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min ε 1 / 2 / 2 by positivity)
  obtain ⟨_, _, _, hl⟩ := frame.full_coherent positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min ε 1 / 2 by positivity)
  exact ⟨I, v, _, Entrance.simulation sourceBook sourceLoader sourceDecoder hp hv
    (frame.boundary_pos positive radius Thirteen.single) frame.machineTime_pos
    synchronized.capacity_pos hc hj hl⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
